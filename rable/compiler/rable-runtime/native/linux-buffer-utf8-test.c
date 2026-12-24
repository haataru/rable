/* Freestanding differential harness (not linked into Rable output). */
#include "linux-buffer.h"
extern const unsigned char corpus_bytes[];
extern const unsigned long corpus_size;
long rable_buffer_utf8_valid(unsigned long handle);

#define CHECK(expr, code) do { if (!(expr)) return (code); } while (0)

static int boundary_test(void)
{
    CHECK(rable_buffer_utf8_valid(0) == -1, 1);
    CHECK(rable_buffer_utf8_valid(~0UL) == -1, 2);
    long empty = rable_buffer_new(0);
    CHECK(empty > 0, 3);
    CHECK(rable_buffer_utf8_valid((unsigned long)empty) == 1, 4);
    CHECK(rable_buffer_release((unsigned long)empty) == 0, 5);
    CHECK(rable_buffer_utf8_valid((unsigned long)empty) == -1, 6);
    long token = rable_buffer_new(8);
    CHECK(token > empty, 7);
    unsigned long h = (unsigned long)token;
    CHECK(rable_buffer_utf8_valid(h) == 1, 8);
    const unsigned char sequence[] = {0xf0, 0x9f, 0x92, 0xa9};
    for (unsigned long i = 0; i < sizeof sequence; ++i) {
        CHECK(rable_buffer_push(h, sequence[i]) == 0, 9);
        CHECK(rable_buffer_utf8_valid(h) == (i == 3), 10);
        CHECK(rable_buffer_len(h) == (long)(i + 1), 11);
        if (i == 1) {
            CHECK(rable_buffer_grow(h, 32) == 0, 25);
            CHECK(rable_buffer_utf8_valid(h) == 0, 26);
            CHECK(rable_buffer_len(h) == 2, 27);
        }
        CHECK(rable_buffer_cap(h) == (i == 0 ? 8 : 32), 12);
    }
    CHECK(rable_buffer_grow(h, 4097) == 0, 13);
    CHECK(rable_buffer_utf8_valid(h) == 1, 14);
    CHECK(rable_buffer_len(h) == 4 && rable_buffer_cap(h) == 4097, 15);
    for (unsigned long i = 0; i < sizeof sequence; ++i)
        CHECK(rable_buffer_read(h, i) == sequence[i], 16);
    CHECK(rable_buffer_read(h, 4) == RB_UNINITIALIZED, 17);
    CHECK(rable_buffer_push(h, 0x80) == 0, 18);
    CHECK(rable_buffer_utf8_valid(h) == 0, 19);
    CHECK(rable_buffer_release(h) == 0, 20);
    long replacement = rable_buffer_new(17);
    CHECK(replacement > token, 21);
    CHECK(rable_buffer_utf8_valid(h) == -1, 22);
    CHECK(rable_buffer_utf8_valid((unsigned long)replacement) == 1, 23);
    CHECK(rable_buffer_release((unsigned long)replacement) == 0, 24);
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
        unsigned long expected = corpus_bytes[cursor++];
        CHECK(expected <= 1 && next_len <= corpus_size - cursor, 32);

        if (next_len != len) {
            if (h)
                CHECK(rable_buffer_release(h) == 0, 33);
            /* Extra logical capacity intentionally exists in every corpus
               case. Validation must observe only the initialized prefix. */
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

        CHECK(rable_buffer_utf8_valid(h) == (long)expected, 37);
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
