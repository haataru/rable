/* Independent strict UTF-8 corpus and pathname boundaries; test-only. */
#include "linux-buffer.h"
extern const unsigned char corpus_bytes[];
extern const unsigned long corpus_size;
long rable_file_path_valid(unsigned long handle);

#define CHECK(expr, code) do { if (!(expr)) return (code); } while (0)

static int boundary_test(void)
{
    CHECK(rable_file_path_valid(0) == -1, 1);
    CHECK(rable_file_path_valid(1UL << 63) == -1, 2);
    long empty = rable_buffer_new(0);
    CHECK(empty > 0, 3);
    CHECK(rable_file_path_valid((unsigned long)empty) == 0, 4);
    CHECK(rable_buffer_release((unsigned long)empty) == 0, 5);
    CHECK(rable_file_path_valid((unsigned long)empty) == -1, 6);

    long token = rable_buffer_new(4096);
    long peer = rable_buffer_new(1);
    CHECK(token > empty && peer > token, 7);
    unsigned long h = (unsigned long)token, p = (unsigned long)peer;
    CHECK(rable_buffer_push(p, 0) == 0, 8);
    CHECK(rable_file_path_valid(h) == 0, 9);
    for (unsigned long i = 0; i < 4095; ++i)
        CHECK(rable_buffer_push(h, 'a') == 0, 10);
    CHECK(rable_file_path_valid(h) == 1, 11);
    CHECK(rable_buffer_write(h, 4094, 0) == 0, 12);
    CHECK(rable_file_path_valid(h) == 0, 13);
    CHECK(rable_buffer_write(h, 4094, 'b') == 0, 14);
    CHECK(rable_buffer_len(h) == 4095 && rable_buffer_cap(h) == 4096, 15);
    CHECK(rable_buffer_read(h, 4095) == RB_UNINITIALIZED, 16);
    CHECK(rable_file_path_valid(h) == 1, 17);
    CHECK(rable_buffer_push(h, 'c') == 0, 18);
    CHECK(rable_file_path_valid(h) == 0, 19);
    CHECK(rable_buffer_grow(h, 8192) == 0, 20);
    CHECK(rable_file_path_valid(h) == 0, 21);
    CHECK(rable_buffer_len(h) == 4096 && rable_buffer_cap(h) == 8192, 22);
    CHECK(rable_buffer_read(h, 4094) == 'b' && rable_buffer_read(h, 4095) == 'c', 23);
    CHECK(rable_buffer_read(h, 4096) == RB_UNINITIALIZED, 24);
    CHECK(rable_file_path_valid(p) == 0 && rable_buffer_read(p, 0) == 0, 25);
    CHECK(rable_buffer_release(h) == 0 && rable_buffer_release(p) == 0, 26);
    CHECK(rable_file_path_valid(h) == -1 && rable_file_path_valid(p) == -1, 27);
    return 0;
}

int test_buffer(void)
{
    int boundary = boundary_test();
    if (boundary)
        return boundary;

    unsigned long cursor = 0, len = ~0UL, h = 0, cases = 0;
    while (cursor < corpus_size) {
        CHECK(corpus_size - cursor >= 2, 31);
        unsigned long next_len = corpus_bytes[cursor++];
        unsigned long utf8 = corpus_bytes[cursor++];
        CHECK(utf8 <= 1 && next_len <= corpus_size - cursor, 32);
        if (next_len != len) {
            if (h)
                CHECK(rable_buffer_release(h) == 0, 33);
            long token = rable_buffer_new(next_len + 17);
            CHECK(token > 0, 34);
            h = (unsigned long)token;
            len = next_len;
            for (unsigned long i = 0; i < len; ++i)
                CHECK(rable_buffer_push(h, corpus_bytes[cursor + i]) == 0, 35);
        } else {
            for (unsigned long i = 0; i < len; ++i)
                CHECK(rable_buffer_write(h, i, corpus_bytes[cursor + i]) == 0, 36);
        }
        /* Python supplied independently calculated Unicode validity. The
           path predicate additionally requires nonempty NUL-free bytes. */
        int expected = utf8 && len != 0;
        for (unsigned long i = 0; i < len; ++i)
            expected = expected && corpus_bytes[cursor + i] != 0;
        CHECK(rable_file_path_valid(h) == expected, 37);
        CHECK(rable_buffer_len(h) == (long)len, 38);
        CHECK(rable_buffer_cap(h) == (long)(len + 17), 39);
        CHECK(rable_buffer_read(h, len) == RB_UNINITIALIZED, 40);
        for (unsigned long i = 0; i < len; ++i)
            CHECK(rable_buffer_read(h, i) == corpus_bytes[cursor + i], 41);
        cursor += len;
        ++cases;
    }
    CHECK(cursor == corpus_size && cases > 1000000, 42);
    CHECK(rable_buffer_release(h) == 0, 43);
    return 0;
}
