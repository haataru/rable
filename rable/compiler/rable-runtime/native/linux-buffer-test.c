#include "linux-buffer.h"

/* Standalone static executable. Each failure returns a distinct exit code. */
#define CHECK(expr, code) do { if (!(expr)) return (code); } while (0)

#ifndef TEST_ALLOCATION_DENIAL
static int test(void)
{
    CHECK(rable_buffer_new(~0UL) == RB_LIMIT, 1);
    CHECK(rable_buffer_new(RB_CAPACITY_MAX + 1UL) == RB_LIMIT, 2);
    long token = rable_buffer_new(0);
    CHECK(token > 0, 3);
    unsigned long a = (unsigned long)token;
    CHECK(rable_buffer_len(a) == 0 && rable_buffer_cap(a) == 0, 4);
    CHECK(rable_buffer_push(a, 0) == RB_FULL, 5);
    CHECK(rable_buffer_read(a, 0) == RB_UNINITIALIZED, 6);
    CHECK(rable_buffer_grow(a, 0) == 0, 7);
    CHECK(rable_buffer_grow(a, 3) == 0, 8);
    CHECK(rable_buffer_read(a, 0) == RB_UNINITIALIZED, 9);
    CHECK(rable_buffer_write(a, 0, 1) == RB_UNINITIALIZED, 10);
    CHECK(rable_buffer_push(a, 256) == RB_BYTE_RANGE, 11);
    CHECK(rable_buffer_push(a, 0) == 0, 12);
    CHECK(rable_buffer_push(a, 255) == 0, 13);
    CHECK(rable_buffer_push(a, 127) == 0, 14);
    CHECK(rable_buffer_push(a, 42) == RB_FULL, 15);
    CHECK(rable_buffer_grow(a, 2) == RB_SHRINK, 16);
    CHECK(rable_buffer_grow(a, ~0UL) == RB_LIMIT, 17);
    CHECK(rable_buffer_read(a, ~0UL) == RB_UNINITIALIZED, 18);
    CHECK(rable_buffer_write(a, 1, 256) == RB_BYTE_RANGE, 19);
    CHECK(rable_buffer_write(a, 2, 128) == 0, 20);
    CHECK(rable_buffer_grow(a, RB_CAPACITY_MAX) == 0, 21);
    CHECK(rable_buffer_len(a) == 3 && rable_buffer_cap(a) == RB_CAPACITY_MAX, 22);
    CHECK(rable_buffer_read(a, 0) == 0 && rable_buffer_read(a, 1) == 255, 23);
    CHECK(rable_buffer_read(a, 2) == 128 && rable_buffer_read(a, 3) == RB_UNINITIALIZED, 24);

    long handles[RB_LIVE_MAX - 1];
    for (unsigned long i = 0; i < RB_LIVE_MAX - 1; ++i) {
        handles[i] = rable_buffer_new(1);
        CHECK(handles[i] > 0 && handles[i] != token, 25);
        CHECK(rable_buffer_push((unsigned long)handles[i], i) == 0, 26);
    }
    CHECK(rable_buffer_new(0) == RB_LIMIT, 27);
    CHECK(rable_buffer_release(a) == 0, 28);
    CHECK(rable_buffer_release(a) == RB_BAD_HANDLE, 29);
    long replacement = rable_buffer_new(0);
    CHECK(replacement > token, 30);
    CHECK(rable_buffer_read(a, 0) == RB_BAD_HANDLE, 31);
    CHECK(rable_buffer_grow(a, 0) == RB_BAD_HANDLE, 32);
    CHECK(rable_buffer_write(a, 0, 1) == RB_BAD_HANDLE, 33);
    CHECK(rable_buffer_push(a, 1) == RB_BAD_HANDLE, 34);
    CHECK(rable_buffer_len(a) == RB_BAD_HANDLE && rable_buffer_cap(a) == RB_BAD_HANDLE, 35);
    CHECK(rable_buffer_release(0) == RB_BAD_HANDLE, 36);
    CHECK(rable_buffer_read(~0UL, 0) == RB_BAD_HANDLE, 37);
    for (unsigned long i = 0; i < RB_LIVE_MAX - 1; ++i) {
        CHECK(rable_buffer_read((unsigned long)handles[i], 0) == (long)i, 38);
        CHECK(rable_buffer_release((unsigned long)handles[i]) == 0, 39);
    }
    CHECK(rable_buffer_release((unsigned long)replacement) == 0, 40);
    return 0;
}
#else
/* Run with a reduced Linux RLIMIT_AS. Failure is from the actual kernel. */
static int test(void)
{
    long a = rable_buffer_new(1);
    CHECK(a > 0, 51);
    CHECK(rable_buffer_push((unsigned long)a, 91) == 0, 52);
    CHECK(rable_buffer_grow((unsigned long)a, RB_CAPACITY_MAX) == RB_ALLOCATION, 53);
    CHECK(rable_buffer_len((unsigned long)a) == 1, 54);
    CHECK(rable_buffer_cap((unsigned long)a) == 1, 55);
    CHECK(rable_buffer_read((unsigned long)a, 0) == 91, 56);
    CHECK(rable_buffer_new(RB_CAPACITY_MAX) == RB_ALLOCATION, 57);
    long b = rable_buffer_new(1);
    CHECK(b == a + 1, 58); /* failed allocation did not consume a token */
    CHECK(rable_buffer_release((unsigned long)a) == 0, 59);
    CHECK(rable_buffer_release((unsigned long)b) == 0, 60);
    return 0;
}
#endif

int test_buffer(void)
{
    return test();
}
