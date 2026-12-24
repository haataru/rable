/* Freestanding test harness; no part of this harness enters Rable output. */
#include "linux-buffer.h"

enum { IO_ERROR = -10 };
long rable_buffer_read_stdin(unsigned long handle, unsigned long requested);
long rable_buffer_write_stdout(unsigned long handle, unsigned long start,
                               unsigned long requested);
#define CHECK(expr, code) do { if (!(expr)) return (code); } while (0)

/* CASE: 1 ordinary short read/EOF, 2 nonblocking short read/EAGAIN,
   3 read error, 4 write error, 5 nonblocking partial write. */
int test_buffer(void)
{
    CHECK(rable_buffer_read_stdin(0, 0) == RB_BAD_HANDLE, 1);
    CHECK(rable_buffer_write_stdout(~0UL, 0, 0) == RB_BAD_HANDLE, 2);
    long empty = rable_buffer_new(0);
    CHECK(empty > 0, 3);
    unsigned long e = (unsigned long)empty;
    CHECK(rable_buffer_read_stdin(e, 0) == 0, 4);
    CHECK(rable_buffer_write_stdout(e, 0, 0) == 0, 5);
    CHECK(rable_buffer_read_stdin(e, 1) == RB_FULL, 6);
    CHECK(rable_buffer_write_stdout(e, 1, 0) == RB_UNINITIALIZED, 7);
    CHECK(rable_buffer_release(e) == 0, 8);
    CHECK(rable_buffer_read_stdin(e, 0) == RB_BAD_HANDLE, 9);
    CHECK(rable_buffer_write_stdout(e, 0, 0) == RB_BAD_HANDLE, 10);

#if CASE == 5
    const unsigned long cap = 16384;
#else
    const unsigned long cap = 8;
#endif
    long owner = rable_buffer_new(cap);
    long peer = rable_buffer_new(1);
    CHECK(owner > empty && peer > owner, 11);
    unsigned long h = (unsigned long)owner, p = (unsigned long)peer;
    CHECK(rable_buffer_push(p, 77) == 0, 12);

#if CASE == 5
    /* One read-only range larger than an empty nonblocking pipe. The
       host configured its capacity to exactly 4096 bytes. */
    for (unsigned long i = 0; i < cap; ++i)
        CHECK(rable_buffer_push(h, i & 255) == 0, 13);
    CHECK(rable_buffer_read_stdin(h, 1) == RB_FULL, 14);
    CHECK(rable_buffer_write_stdout(h, 3, cap - 3) == 4096, 15);
    CHECK(rable_buffer_len(h) == (long)cap && rable_buffer_cap(h) == (long)cap, 16);
    for (unsigned long i = 0; i < cap; ++i)
        CHECK(rable_buffer_read(h, i) == (long)(i & 255), 17);
#else
    CHECK(rable_buffer_push(h, 90) == 0, 18);
    /* Bounds are checked before I/O, even when the descriptor is wrong
       or the requested transfer is zero. */
    CHECK(rable_buffer_read_stdin(h, ~0UL) == RB_FULL, 19);
    CHECK(rable_buffer_read_stdin(h, cap) == RB_FULL, 20);
    CHECK(rable_buffer_write_stdout(h, ~0UL, 0) == RB_UNINITIALIZED, 21);
    CHECK(rable_buffer_write_stdout(h, 1, ~0UL) == RB_UNINITIALIZED, 22);
    CHECK(rable_buffer_write_stdout(h, 1, 1) == RB_UNINITIALIZED, 23);
    CHECK(rable_buffer_write_stdout(h, 2, 0) == RB_UNINITIALIZED, 24);
    CHECK(rable_buffer_read_stdin(h, 0) == 0, 25);
    CHECK(rable_buffer_write_stdout(h, 1, 0) == 0, 26);

#if CASE == 1 || CASE == 2
    /* Host supplies only two bytes. Existing prefix must remain and
       only the exact actual read count becomes initialized. */
    CHECK(rable_buffer_read_stdin(h, 5) == 2, 27);
    CHECK(rable_buffer_len(h) == 3 && rable_buffer_cap(h) == 8, 28);
    CHECK(rable_buffer_read(h, 0) == 90, 29);
    CHECK(rable_buffer_read(h, 1) == 0 && rable_buffer_read(h, 2) == 255, 30);
    CHECK(rable_buffer_read(h, 3) == RB_UNINITIALIZED, 31);
#if CASE == 1
    CHECK(rable_buffer_read_stdin(h, 5) == 0, 32);
#else
    /* Writer remains open and pipe is nonblocking, so no remaining data
       is EAGAIN, not EOF. */
    CHECK(rable_buffer_read_stdin(h, 5) == IO_ERROR, 33);
#endif
    CHECK(rable_buffer_len(h) == 3 && rable_buffer_cap(h) == 8, 34);
    CHECK(rable_buffer_write_stdout(h, 3, 0) == 0, 35);
    CHECK(rable_buffer_write_stdout(h, 1, 2) == 2, 36);
    CHECK(rable_buffer_len(h) == 3 && rable_buffer_cap(h) == 8, 37);
    CHECK(rable_buffer_read(h, 0) == 90, 38);
    CHECK(rable_buffer_read(h, 1) == 0 && rable_buffer_read(h, 2) == 255, 39);
    CHECK(rable_buffer_read(h, 3) == RB_UNINITIALIZED, 40);
#elif CASE == 3
    CHECK(rable_buffer_read_stdin(h, 5) == IO_ERROR, 41);
    CHECK(rable_buffer_len(h) == 1 && rable_buffer_cap(h) == 8, 42);
    CHECK(rable_buffer_read(h, 0) == 90, 43);
    CHECK(rable_buffer_read(h, 1) == RB_UNINITIALIZED, 44);
#elif CASE == 4
    CHECK(rable_buffer_write_stdout(h, 0, 1) == IO_ERROR, 45);
    CHECK(rable_buffer_len(h) == 1 && rable_buffer_cap(h) == 8, 46);
    CHECK(rable_buffer_read(h, 0) == 90, 47);
    CHECK(rable_buffer_read(h, 1) == RB_UNINITIALIZED, 48);
#else
#error "invalid native test case"
#endif
#endif

    CHECK(rable_buffer_len(p) == 1 && rable_buffer_cap(p) == 1, 49);
    CHECK(rable_buffer_read(p, 0) == 77 && rable_buffer_read(p, 1) == RB_UNINITIALIZED, 50);
    CHECK(rable_buffer_release(p) == 0 && rable_buffer_release(h) == 0, 51);
    return 0;
}
