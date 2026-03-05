/* map_nommap.c -- memory-mapping routines for OpenBSD.
 *
 * OpenBSD's buffer cache (write/read) and VM page cache (mmap) are not
 * synchronized.  A write() followed by mmap() on the same file may not
 * reflect the written data, even with a fresh mapping.  This is why
 * configure selects nommap.
 *
 * We use a hybrid strategy:
 *   onceonly=1, first mapping:  mmap(PROT_READ) for demand paging.
 *     These are one-shot reads of files the process doesn't write to
 *     (message files, cyrus.header, sieve bytecode, etc.).  Only pages
 *     actually accessed are faulted in from disk.
 *   onceonly=0 or refresh:  read() into an anonymous mmap buffer.
 *     These are database engines and persistent mappings that do
 *     write-then-read on the same fd.  read() always sees current data.
 *
 * Copyright (c) 1994-2008 Carnegie Mellon University.  All rights reserved.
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

#include <config.h>
#include <stdio.h>
#include <sys/types.h>
#include <sys/mman.h>
#include <unistd.h>
#include <sys/stat.h>
#include <sysexits.h>
#include <syslog.h>

#include "map.h"
#include "slowio.h"

#ifndef MAP_FAILED
#define MAP_FAILED ((void *)-1)
#endif

EXPORTED const char map_method_desc[] = "nommap";

/*
 * Create/refresh mapping of file
 */
void
EXPORTED map_refresh(int fd, int onceonly, const char **base,
                     size_t *len, size_t newlen, const char *name,
                     const char *mboxname)
{
    struct stat sbuf;
    int mmap_flags;
    char *p;
    size_t left;
    char buf[80];

    if (newlen == MAP_UNKNOWN_LEN) {
        if (fstat(fd, &sbuf) == -1) {
            syslog(LOG_ERR, "IOERROR: fstating %s file%s%s: %m", name,
                   mboxname ? " for " : "", mboxname ? mboxname : "");
            snprintf(buf, sizeof(buf), "failed to fstat %s file", name);
            fatal(buf, EX_IOERR);
        }
        newlen = sbuf.st_size;
    }

    if (newlen == 0) {
        if (*len) munmap((char *)*base, *len + 1);
        *base = 0;
        *len = 0;
        return;
    }

    /*
     * One-shot, first-time mapping: use file-backed mmap for demand
     * paging.  The caller reads the file once and frees, so we never
     * need to see writes through this mapping.  This is the fast path
     * for large message files and cyrus.cache reads.
     */
    if (onceonly && !*base) {
        mmap_flags = MAP_SHARED;
#ifdef MAP_FILE
        mmap_flags |= MAP_FILE;
#endif
        /* Map one extra byte -- the kernel zero-fills the partial page
         * past the file size, giving us a trailing NUL. */
        *base = (char *)mmap(NULL, newlen + 1, PROT_READ, mmap_flags,
                             fd, 0);
        if (*base == (char *)MAP_FAILED) {
            syslog(LOG_ERR, "IOERROR: mapping %s file%s%s: %m", name,
                   mboxname ? " for " : "", mboxname ? mboxname : "");
            snprintf(buf, sizeof(buf), "failed to mmap %s file", name);
            fatal(buf, EX_IOERR);
        }
        *len = newlen;
        slowio_maybe_delay_read(newlen);
        return;
    }

    /*
     * Persistent mapping or refresh: read() into an anonymous mmap
     * buffer.  read() always returns current data regardless of the
     * buffer cache / VM page cache split.  We use anonymous mmap
     * instead of malloc so that map_free can always use munmap.
     */
    if (*len < newlen + 1) {
        if (*len) munmap((char *)*base, *len + 1);
        *len = newlen;
        *base = (char *)mmap(NULL, newlen + 1, PROT_READ | PROT_WRITE,
                             MAP_ANON | MAP_PRIVATE, -1, 0);
        if (*base == (char *)MAP_FAILED) {
            syslog(LOG_ERR, "IOERROR: anon mmap for %s file%s%s: %m",
                   name,
                   mboxname ? " for " : "", mboxname ? mboxname : "");
            snprintf(buf, sizeof(buf), "failed to alloc %s file", name);
            fatal(buf, EX_IOERR);
        }
    }

    lseek(fd, 0, SEEK_SET);
    p = (char *)*base;
    left = newlen;
    while (left > 0) {
        ssize_t n = read(fd, p, left);
        if (n <= 0) {
            syslog(LOG_ERR, "IOERROR: %s %s file%s%s: %m",
                   n == 0 ? "short read" : "reading",
                   name,
                   mboxname ? " for " : "", mboxname ? mboxname : "");
            snprintf(buf, sizeof(buf), "failed to read %s file", name);
            fatal(buf, EX_IOERR);
        }
        p += n;
        left -= n;
        slowio_maybe_delay_read(n);
    }
    /* NUL-terminate -- the anon mmap is PROT_WRITE so this is safe.
     * For the mmap path above, the kernel provides the trailing NUL. */
    ((char *)*base)[newlen] = '\0';
}

/*
 * Destroy mapping of file
 */
void
EXPORTED map_free(const char **base, size_t *len)
{
    if (*len) munmap((char *)*base, *len + 1);
    *base = 0;
    *len = 0;
}
