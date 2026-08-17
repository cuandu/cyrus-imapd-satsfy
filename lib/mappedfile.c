/* mappedfile - interface to a mmaped, lockable, writable file
 *
 * Copyright (c) 1994-2011 Carnegie Mellon University.  All rights reserved.
 *
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions
 * are met:
 *
 * 1. Redistributions of source code must retain the above copyright
 *    notice, this list of conditions and the following disclaimer.
 *
 * 2. Redistributions in binary form must reproduce the above copyright
 *    notice, this list of conditions and the following disclaimer in
 *    the documentation and/or other materials provided with the
 *    distribution.
 *
 * 3. The name "Carnegie Mellon University" must not be used to
 *    endorse or promote products derived from this software without
 *    prior written permission. For permission or any legal
 *    details, please contact
 *      Carnegie Mellon University
 *      Center for Technology Transfer and Enterprise Creation
 *      4615 Forbes Avenue
 *      Suite 302
 *      Pittsburgh, PA  15213
 *      (412) 268-7393, fax: (412) 268-7395
 *      innovation@andrew.cmu.edu
 *
 * 4. Redistributions of any form whatsoever must retain the following
 *    acknowledgment:
 *    "This product includes software developed by Computing Services
 *     at Carnegie Mellon University (http://www.cmu.edu/computing/)."
 *
 * CARNEGIE MELLON UNIVERSITY DISCLAIMS ALL WARRANTIES WITH REGARD TO
 * THIS SOFTWARE, INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY
 * AND FITNESS, IN NO EVENT SHALL CARNEGIE MELLON UNIVERSITY BE LIABLE
 * FOR ANY SPECIAL, INDIRECT OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES
 * WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN
 * AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING
 * OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
 */

/* Interface to an mmaped file, including locking.
 *
 * Many different modules within Cyrus, including most of the
 * database engines, wrap an mmaped file with locking semantics,
 * refreshing the map on re-locking, and writing to a location
 * within the file.
 *
 * This module provides handy wrapper interfaces to each of those
 * items.  NOTE - it doesn't provide a guarantee that the same file
 * isn't opened twice, stomping all over the locks in the process.
 * To get that, you need to protect in the caller.
 *
 */


#include "mappedfile.h"

#include <config.h>

#include <libgen.h>
#include <stdlib.h>
#include <string.h>
#include <limits.h>
#include <errno.h>
#include <syslog.h>
#include <sysexits.h>
#include <sys/types.h>
#include <sys/stat.h>
#include <fcntl.h>
#ifdef HAVE_UNISTD_H
#include <unistd.h>
#endif

#include "assert.h"
#include "cyr_lock.h"
#include "libcyr_cfg.h"
#include "map.h"
#include "retry.h"
#include "util.h"
#include "xmalloc.h"

/*
 * Read-write mappings cannot use mmap: on platforms whose buffer cache and
 * VM page cache are not unified (notably OpenBSD) a write() is not
 * guaranteed to be visible through a mapping of the same file.  The
 * previous approach was therefore to read() the entire file back after
 * every write, which makes a run of N appends cost O(N^2) I/O -- repacking
 * a cyrus.cache with 100k records re-reads a file growing towards 150MB
 * once per record and never completes.
 *
 * We sidestep both problems by never asking the kernel what we ourselves
 * just wrote.  The writer already holds those bytes, so it copies them
 * straight into the mapped buffer (_rw_map_patch).  A full re-read is then
 * needed only when the file may have changed without our knowledge, which
 * is exactly the update==0 case: open, lock acquisition and truncate.
 *
 * That is sound because a read-write mappedfile is only ever written by the
 * process holding the relevant exclusive lock -- for cyrus.cache that is
 * the mailbox index lock (cache_getfile() opens read-only unless the caller
 * holds it exclusively), and mappedfile_writelock() re-reads on acquisition
 * anyway.  The read path already relied on this: cache_parserecord() reads
 * straight out of mappedfile_buf() without refreshing.
 *
 * The buffer grows geometrically, so a long run of appends costs O(N)
 * copying in total rather than O(N^2).
 */

/* largest amount we will over-allocate the read-write map buffer by */
#define MAPPEDFILE_GROW_MAX (64 * 1024 * 1024)

/* Ensure the read-write map buffer can hold 'size' bytes plus a trailing
 * NUL, preserving whatever is already in it. */
static void _rw_map_reserve(struct mappedfile *mf, size_t size)
{
    struct buf *buf = &mf->map_buf;
    size_t need = size + 1;
    size_t alloc;

    if (buf->alloc >= need)
        return;

    /* Double while small so that a run of appends is amortised O(N), but
     * cap the increment so a large cyrus.cache does not round up to twice
     * its size in RSS. */
    alloc = buf->alloc ? buf->alloc : 1024;
    while (alloc < need) {
        size_t grow = alloc;
        if (grow > MAPPEDFILE_GROW_MAX)
            grow = MAPPEDFILE_GROW_MAX;
        alloc += grow;
    }

    if (buf->flags & BUF_MMAP) {
        /* came from map_refresh(); copy out before releasing the mapping */
        size_t len = buf->len;
        char *newbuf = xmalloc(alloc);
        if (len)
            memcpy(newbuf, buf->s, len);
        map_free((const char **)&buf->s, &buf->len);
        buf->s = newbuf;
        buf->len = len;
        buf->flags &= ~BUF_MMAP;
    }
    else {
        buf->s = xrealloc(buf->s, alloc);
    }

    buf->alloc = alloc;
}

/* Re-read the whole file into the read-write map buffer.  Only correct to
 * skip when we know exactly what changed - see the comment above. */
static void _rw_map_reread(struct mappedfile *mf, size_t size)
{
    struct buf *buf = &mf->map_buf;
    ssize_t n;

    _rw_map_reserve(mf, size);

    if (size) {
        if (lseek(mf->fd, 0, SEEK_SET) < 0) {
            xsyslog(LOG_ERR, "IOERROR: lseek failed",
                             "filename=<%s>", mf->fname);
            fatal("failed to seek mappedfile", EX_IOERR);
        }
        n = retry_read(mf->fd, buf->s, size);
        if (n < 0 || (size_t)n != size) {
            xsyslog(LOG_ERR, "IOERROR: read failed",
                             "filename=<%s> size=<" SIZE_T_FMT ">",
                             mf->fname, size);
            fatal("failed to read mappedfile", EX_IOERR);
        }
    }

    buf->len = size;
    buf->s[size] = '\0';
}

/* Copy bytes the caller has just written to the file at 'offset' into the
 * mapped buffer, keeping the map coherent without re-reading the file. */
static void _rw_map_patch(struct mappedfile *mf, size_t offset,
                          const void *base, size_t len)
{
    struct buf *buf = &mf->map_buf;

    if (!len)
        return;

    _rw_map_reserve(mf, offset + len);

    /* a write past the current end leaves a hole, which reads back as
     * zeroes from the file - match that */
    if (offset > buf->len)
        memset(buf->s + buf->len, 0, offset - buf->len);

    memcpy(buf->s + offset, base, len);

    if (offset + len > buf->len) {
        buf->len = offset + len;
        buf->s[buf->len] = '\0';
    }
}

static void _ensure_mapped(struct mappedfile *mf, size_t offset, int update)
{
    /* we may be rewriting inside a file, so don't shrink, only extend */
    if (update) {
        if (offset > mf->map_size)
            mf->was_resized = 1;
        else
            offset = mf->map_size;
    }

    if (!mf->is_rw) {
        /* Read-only files are safe for demand-paged mmap (onceonly=1)
         * because the fd is O_RDONLY -- no writes can ever occur through
         * it, so the mapped data is always stable on disk. */
        buf_refresh_mmap(&mf->map_buf, /*onceonly*/1, mf->fd,
                      mf->fname, offset, /*mboxname*/NULL);
    }
    else if (update) {
        /* our own write, already copied in by _rw_map_patch() */
        _rw_map_reserve(mf, offset);
        assert(mf->map_buf.len >= offset);
    }
    else {
        /* contents may have changed underneath us */
        _rw_map_reread(mf, offset);
    }

    mf->map_size = offset;
}

/* NOTE - we don't provide any guarantees that the file isn't open multiple
 * times.  So don't do that.  It will mess with your locking no end */
EXPORTED int mappedfile_open(struct mappedfile **mfp,
                             const char *fname, int flags)
{
    struct mappedfile *mf;
    struct stat sbuf;
    int openmode = (flags & MAPPEDFILE_RW) ? O_RDWR : O_RDONLY;
    int create = (flags & MAPPEDFILE_CREATE) ? 1 : 0;
    int r;

    assert(fname);
    assert(!*mfp);

    mf = xzmalloc(sizeof(struct mappedfile));
    mf->fname = xstrdup(fname);
    mf->is_rw = (flags & MAPPEDFILE_RW) ? 1 : 0;

    mf->fd = open(mf->fname, openmode, 0644);
    if (mf->fd < 0 && errno == ENOENT) {
        if (!create || !mf->is_rw) {
            r = -errno;
            goto err;
        }
        r = cyrus_mkdir(mf->fname, 0755);
        if (r < 0) {
            xsyslog(LOG_ERR, "IOERROR: cyrus_mkdir failed",
                             "filename=<%s>", mf->fname);
            goto err;
        }
        mf->fd = open(mf->fname, O_RDWR | O_CREAT, 0644);
    }

    if (mf->fd == -1) {
        xsyslog(LOG_ERR, "IOERROR: open failed",
                         "filename=<%s>", mf->fname);
        r = -errno;
        goto err;
    }

    /* it's zero, but set it anyway */
    mf->lock_status = MF_UNLOCKED;
    mf->dirty = 0;

    r = fstat(mf->fd, &sbuf);
    if (r < 0) {
        xsyslog(LOG_ERR, "IOERROR: fstat failed",
                         "filename=<%s>", mf->fname);
        goto err;
    }

    _ensure_mapped(mf, sbuf.st_size, /*update*/0);

    *mfp = mf;

    return 0;

err:
    mappedfile_close(&mf);
    return r;
}

EXPORTED int mappedfile_close(struct mappedfile **mfp)
{
    struct mappedfile *mf = *mfp;
    int r = 0;

    /* make this safe to call multiple times */
    if (!mf) return 0;

    assert(mf->lock_status == MF_UNLOCKED);
    assert(!mf->dirty);

    if (mf->fd >= 0)
        r = close(mf->fd);

    buf_free(&mf->map_buf);
    free(mf->fname);
    free(mf);

    *mfp = NULL;

    return r;
}

EXPORTED int mappedfile_readlock(struct mappedfile *mf)
{
    struct stat sbuf, sbuffile;
    int newfd = -1;

    assert(mf->lock_status == MF_UNLOCKED);
    assert(mf->fd != -1);
    assert(!mf->dirty);

    for (;;) {
        if (lock_shared(mf->fd, mf->fname) < 0) {
            xsyslog(LOG_ERR, "IOERROR: lock_shared failed",
                             "filename=<%s>", mf->fname);
            return -EIO;
        }

        if (fstat(mf->fd, &sbuf) == -1) {
            xsyslog(LOG_ERR, "IOERROR: fstat failed",
                             "filename=<%s>", mf->fname);
            lock_unlock(mf->fd, mf->fname);
            return -EIO;
        }

        if (stat(mf->fname, &sbuffile) == -1) {
            xsyslog(LOG_ERR, "IOERROR: stat failed",
                             "filename=<%s>", mf->fname);
            lock_unlock(mf->fd, mf->fname);
            return -EIO;
        }
        if (sbuf.st_ino == sbuffile.st_ino) break;
        buf_free(&mf->map_buf);

        newfd = open(mf->fname, O_RDWR, 0644);
        if (newfd == -1) {
            xsyslog(LOG_ERR, "IOERROR: open failed",
                             "filename=<%s>", mf->fname);
            lock_unlock(mf->fd, mf->fname);
            return -EIO;
        }

        dup2(newfd, mf->fd);
        close(newfd);
    }

    mf->lock_status = MF_READLOCKED;
    gettimeofday(&mf->starttime, 0);

    _ensure_mapped(mf, sbuf.st_size, /*update*/0);

    return 0;
}

EXPORTED int mappedfile_writelock(struct mappedfile *mf)
{
    int r;
    struct stat sbuf;
    const char *lockfailaction;
    int changed = 0;

    assert(mf->lock_status == MF_UNLOCKED);
    assert(mf->fd != -1);
    assert(mf->is_rw);
    assert(!mf->dirty);

    r = lock_reopen_ex(mf->fd, mf->fname, &sbuf, &lockfailaction, &changed);
    if (r < 0) {
        xsyslog(LOG_ERR, "IOERROR: lock_reopen_ex failed",
                            "action=<%s> filename=<%s>",
                            lockfailaction, mf->fname);
        return r;
    }
    mf->lock_status = MF_WRITELOCKED;
    gettimeofday(&mf->starttime, 0);

    if (changed) buf_free(&mf->map_buf);

    _ensure_mapped(mf, sbuf.st_size, /*update*/0);

    return 0;
}

EXPORTED int mappedfile_unlock(struct mappedfile *mf)
{
    struct timeval endtime;
    double timediff;

    int r;

    /* make this safe to call multiple times */
    if (!mf) return 0;
    if (mf->lock_status == MF_UNLOCKED) return 0;

    assert(mf->fd != -1);
    assert(!mf->dirty);

    r = lock_unlock(mf->fd, mf->fname);
    if (r < 0) {
        xsyslog(LOG_ERR, "IOERROR: lock_unlock failed",
                         "filename=<%s>", mf->fname);
        return r;
    }

    mf->lock_status = MF_UNLOCKED;
    gettimeofday(&endtime, 0);
    timediff = timesub(&mf->starttime, &endtime);
    if (timediff > 1.0) {
        syslog(LOG_NOTICE, "mappedfile: longlock %s for %0.1f seconds",
               mf->fname, timediff);
    }

    return 0;
}

EXPORTED int mappedfile_commit(struct mappedfile *mf)
{
    assert(mf->fd != -1);

    if (!mf->dirty)
        return 0; /* nice, nothing to do */

    assert(mf->is_rw);

    if (mf->was_resized) {
        if (fsync(mf->fd) < 0) {
            xsyslog(LOG_ERR, "IOERROR: fsync failed",
                             "filename=<%s>", mf->fname);
            return -EIO;
        }
    }
    else {
        if (fdatasync(mf->fd) < 0) {
            xsyslog(LOG_ERR, "IOERROR: fdatasync failed",
                             "filename=<%s>", mf->fname);
            return -EIO;
        }
    }

    mf->dirty = 0;
    mf->was_resized = 0;

    return 0;
}

EXPORTED ssize_t mappedfile_pwrite(struct mappedfile *mf,
                                   const void *base, size_t len,
                                   off_t offset)
{
    ssize_t written;
    off_t pos;

    assert(mf->is_rw);
    assert(mf->fd != -1);
    assert(base);

    if (!len) return 0; /* nothing to write! */

    /* XXX - memcmp and don't both writing if it matches? */

    mf->dirty++;

    /* locate the file handle */
    pos = lseek(mf->fd, offset, SEEK_SET);
    if (pos < 0) {
        xsyslog(LOG_ERR, "IOERROR: lseek failed",
                         "filename=<%s> offset=<" OFF_T_FMT ">",
                         mf->fname, offset);
        return -1;
    }

    /* write the buffer */
    written = retry_write(mf->fd, base, len);
    if (written < 0) {
        xsyslog(LOG_ERR, "IOERROR: retry_write failed",
                         "filename=<%s> len=<" SIZE_T_FMT ">"
                            " offset=<" OFF_T_FMT ">",
                         mf->fname, len, offset);
        return -1;
    }

    _rw_map_patch(mf, pos, base, written);
    _ensure_mapped(mf, pos+written, /*update*/1);

    return written;
}

EXPORTED ssize_t mappedfile_pwritebuf(struct mappedfile *mf,
                                      const struct buf *buf,
                                      off_t offset)
{
    return mappedfile_pwrite(mf, buf->s, buf->len, offset);
}

EXPORTED ssize_t mappedfile_pwritev(struct mappedfile *mf,
                                    const struct iovec *iov, int nio,
                                    off_t offset)
{
    ssize_t written;
    off_t pos;

    assert(mf->is_rw);
    assert(mf->fd != -1);
    assert(iov);

    if (!nio) return 0; /* nothing to write! */

    /* XXX - memcmp and don't both writing if it matches? */

    mf->dirty++;

    /* locate the file handle */
    pos = lseek(mf->fd, offset, SEEK_SET);
    if (pos < 0) {
        xsyslog(LOG_ERR, "IOERROR: lseek failed",
                         "filename=<%s> offset=<" OFF_T_FMT ">",
                         mf->fname, offset);
        return -1;
    }

    /* write the buffer */
    written = retry_writev(mf->fd, iov, nio);
    if (written < 0) {
        size_t len = 0;
        int i;
        for (i = 0; i < nio; i++) {
            len += iov[i].iov_len;
        }
        xsyslog(LOG_ERR, "IOERROR: retry_writev failed",
                         "filename=<%s> len=<" SIZE_T_FMT ">"
                            " offset=<" OFF_T_FMT ">",
                         mf->fname, len, offset);
        return -1;
    }

    /* copy the iovec into the map, honouring a possible short write */
    {
        size_t done = 0;
        off_t at = pos;
        int i;

        for (i = 0; i < nio && done < (size_t)written; i++) {
            size_t n = iov[i].iov_len;
            if (n > (size_t)written - done)
                n = (size_t)written - done;
            _rw_map_patch(mf, at, iov[i].iov_base, n);
            at += n;
            done += n;
        }
    }

    _ensure_mapped(mf, pos+written, /*update*/1);

    return written;
}

EXPORTED int mappedfile_truncate(struct mappedfile *mf, off_t offset)
{
    int r;

    assert(mf->is_rw);
    assert(mf->fd != -1);

    mf->dirty++;

    r = ftruncate(mf->fd, offset);
    if (r < 0) {
        xsyslog(LOG_ERR, "IOERROR: ftruncate failed",
                         "filename=<%s>", mf->fname);
        return r;
    }

    _ensure_mapped(mf, offset, /*update*/0);
    mf->was_resized = 1; /* force the fsync */

    return 0;
}

EXPORTED int mappedfile_rename(struct mappedfile *mf, const char *newname)
{
    char *copy = xstrdup(newname);
    const char *dir = dirname(copy);
    int r = 0;

#if defined(O_DIRECTORY)
    int dirfd = open(dir, O_RDONLY|O_DIRECTORY, 0600);
#else
    int dirfd = open(dir, O_RDONLY, 0600);
#endif
    if (dirfd < 0) {
        xsyslog(LOG_ERR, "IOERROR: open directory failed",
                         "filename=<%s> newname=<%s> directory=<%s>",
                         mf->fname, newname, dir);
        r = dirfd;
        goto done;
    }

    r = rename(mf->fname, newname);
    if (r < 0) {
        xsyslog(LOG_ERR, "IOERROR: rename failed",
                         "filename=<%s> newname=<%s>",
                         mf->fname, newname);
        goto done;
    }

    r = fsync(dirfd);
    if (r < 0) {
        xsyslog(LOG_ERR, "IOERROR: fsync directory failed",
                         "filename=<%s> newname=<%s> directory=<%s>",
                         mf->fname, newname, dir);
        goto done;
    }

    free(mf->fname);
    mf->fname = xstrdup(newname);

 done:
    if (dirfd >= 0) close(dirfd);
    free(copy);
    return r;
}
