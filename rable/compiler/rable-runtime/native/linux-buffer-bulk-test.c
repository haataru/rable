/* Private ABI harness; the runtime itself is no_std Rust. */
#include "linux-buffer.h"
#define RB_ALIAS (-9)
long rable_buffer_reserve_additional(unsigned long handle, unsigned long additional);
long rable_buffer_append_from(unsigned long dst, unsigned long src,
                              unsigned long start, unsigned long count);

#define CHECK(expr, code) do { if (!(expr)) return (code); } while (0)

#ifndef TEST_ALLOCATION_DENIAL
int test_buffer(void)
{
    long src = rable_buffer_new(5), dst = rable_buffer_new(1);
    CHECK(src > 0 && dst > 0, 1);
    unsigned long s = (unsigned long)src, d = (unsigned long)dst;
    for (unsigned long i = 0; i < 5; ++i)
        CHECK(rable_buffer_push(s, 100 + i) == 0, 2);
    CHECK(rable_buffer_push(d, 90) == 0, 3);

    CHECK(rable_buffer_append_from(d, s, 5, 0) == 0, 4);
    CHECK(rable_buffer_len(d) == 1 && rable_buffer_cap(d) == 1, 5);
    CHECK(rable_buffer_append_from(d, s, 6, 0) == RB_UNINITIALIZED, 6);
    CHECK(rable_buffer_append_from(d, s, ~0UL, 1) == RB_UNINITIALIZED, 7);
    CHECK(rable_buffer_append_from(d, s, 4, ~0UL) == RB_UNINITIALIZED, 8);
    CHECK(rable_buffer_append_from(d, s, 5, 1) == RB_UNINITIALIZED, 9);
    CHECK(rable_buffer_append_from(d, d, 0, 0) == RB_ALIAS, 10);
    CHECK(rable_buffer_reserve_additional(d, ~0UL) == RB_LIMIT, 11);
    CHECK(rable_buffer_reserve_additional(d, RB_CAPACITY_MAX) == RB_LIMIT, 12);
    CHECK(rable_buffer_len(d) == 1 && rable_buffer_cap(d) == 1, 13);
    CHECK(rable_buffer_read(d, 0) == 90 && rable_buffer_read(d, 1) == RB_UNINITIALIZED, 14);

    CHECK(rable_buffer_append_from(d, s, 1, 3) == 0, 15);
    CHECK(rable_buffer_len(d) == 4 && rable_buffer_cap(d) == 4, 16);
    CHECK(rable_buffer_read(d, 0) == 90, 17);
    for (unsigned long i = 1; i < 4; ++i)
        CHECK(rable_buffer_read(d, i) == (long)(100 + i), 18);
    CHECK(rable_buffer_read(d, 4) == RB_UNINITIALIZED, 19);
    CHECK(rable_buffer_reserve_additional(d, 3) == 0, 20);
    CHECK(rable_buffer_len(d) == 4 && rable_buffer_cap(d) == 7, 21);
    CHECK(rable_buffer_reserve_additional(d, 1) == 0, 22);
    CHECK(rable_buffer_append_from(d, s, 0, 2) == 0, 23);
    CHECK(rable_buffer_len(d) == 6 && rable_buffer_cap(d) == 7, 24);
    CHECK(rable_buffer_read(d, 4) == 100 && rable_buffer_read(d, 5) == 101, 25);
    CHECK(rable_buffer_read(d, 6) == RB_UNINITIALIZED, 26);
    for (unsigned long i = 0; i < 5; ++i)
        CHECK(rable_buffer_read(s, i) == (long)(100 + i), 27);

    long empty = rable_buffer_new(0);
    CHECK(empty > 0, 28);
    CHECK(rable_buffer_append_from((unsigned long)empty, s, 0, 0) == 0, 29);
    CHECK(rable_buffer_len((unsigned long)empty) == 0 && rable_buffer_cap((unsigned long)empty) == 0, 30);
    CHECK(rable_buffer_append_from((unsigned long)empty, s, 0, 5) == 0, 31);
    CHECK(rable_buffer_len((unsigned long)empty) == 5 && rable_buffer_cap((unsigned long)empty) == 5, 32);
    CHECK(rable_buffer_read((unsigned long)empty, 4) == 104, 33);

    long large = rable_buffer_new(RB_CAPACITY_MAX);
    CHECK(large > 0, 34);
    for (unsigned long i = 0; i < RB_CAPACITY_MAX; ++i)
        CHECK(rable_buffer_push((unsigned long)large, i & 255) == 0, 35);
    CHECK(rable_buffer_append_from(d, (unsigned long)large, 0, RB_CAPACITY_MAX) == RB_LIMIT, 36);
    CHECK(rable_buffer_len(d) == 6 && rable_buffer_cap(d) == 7, 37);
    CHECK(rable_buffer_read(d, 5) == 101 && rable_buffer_read(d, 6) == RB_UNINITIALIZED, 38);
    CHECK(rable_buffer_len((unsigned long)large) == RB_CAPACITY_MAX, 39);
    CHECK(rable_buffer_read((unsigned long)large, RB_CAPACITY_MAX - 1) == 255, 40);
    CHECK(rable_buffer_release((unsigned long)large) == 0, 41);

    CHECK(rable_buffer_release(s) == 0, 42);
    long replacement = rable_buffer_new(1);
    CHECK(replacement > src, 43);
    CHECK(rable_buffer_append_from(d, s, 0, 0) == RB_BAD_HANDLE, 44);
    CHECK(rable_buffer_append_from(s, d, 0, 1) == RB_BAD_HANDLE, 45);
    CHECK(rable_buffer_reserve_additional(s, 0) == RB_BAD_HANDLE, 46);
    CHECK(rable_buffer_append_from(d, 0, 0, 0) == RB_BAD_HANDLE, 47);
    CHECK(rable_buffer_release((unsigned long)replacement) == 0, 48);
    CHECK(rable_buffer_release((unsigned long)empty) == 0, 49);
    CHECK(rable_buffer_release(d) == 0, 50);
    return 0;
}
#else
int test_buffer(void)
{
    /* Under RLIMIT_AS 512 KiB, these two allocations fit but copying
       the 200 KiB initialized source to a fresh destination does not. */
    const unsigned long count = 200UL * 1024;
    long src = rable_buffer_new(count), dst = rable_buffer_new(1);
    CHECK(src > 0 && dst > 0, 51);
    unsigned long s = (unsigned long)src, d = (unsigned long)dst;
    for (unsigned long i = 0; i < count; ++i)
        CHECK(rable_buffer_push(s, i & 255) == 0, 52);
    CHECK(rable_buffer_push(d, 91) == 0, 53);
    CHECK(rable_buffer_reserve_additional(d, RB_CAPACITY_MAX - 1) == RB_ALLOCATION, 54);
    CHECK(rable_buffer_len(d) == 1 && rable_buffer_cap(d) == 1, 55);
    CHECK(rable_buffer_append_from(d, s, 0, count) == RB_ALLOCATION, 56);
    CHECK(rable_buffer_len(d) == 1 && rable_buffer_cap(d) == 1, 57);
    CHECK(rable_buffer_read(d, 0) == 91 && rable_buffer_read(d, 1) == RB_UNINITIALIZED, 58);
    CHECK(rable_buffer_len(s) == (long)count && rable_buffer_cap(s) == (long)count, 59);
    for (unsigned long i = 0; i < count; ++i)
        CHECK(rable_buffer_read(s, i) == (long)(i & 255), 60);
    CHECK(rable_buffer_append_from(d, s, count - 2, 2) == 0, 61);
    CHECK(rable_buffer_len(d) == 3 && rable_buffer_cap(d) == 3, 62);
    CHECK(rable_buffer_read(d, 0) == 91 && rable_buffer_read(d, 1) == 254 && rable_buffer_read(d, 2) == 255, 63);
    CHECK(rable_buffer_release(s) == 0 && rable_buffer_release(d) == 0, 64);
    return 0;
}
#endif
