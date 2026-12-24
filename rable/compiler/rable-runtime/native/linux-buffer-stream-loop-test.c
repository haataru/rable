/* Private native fixture for repeated bounded bulk reads.
 * No compiler source-language admission is implied. */
#include "linux-buffer.h"
long rable_buffer_read_stdin(unsigned long handle, unsigned long requested);
long rable_buffer_write_stdout(unsigned long handle, unsigned long start,
                               unsigned long requested);
long rable_io_write_byte(unsigned long value);

enum {
    CAPACITY = 32,
    CHUNK = 8,
    HOST_ERROR = -10,
    ACK_FULL = 254,
    ACK_ERROR = 255
};
#define CHECK(expr, code) do { if (!(expr)) return (code); } while (0)

static unsigned long byte_at(unsigned long i)
{
    return (i * 197 + 255) & 255;
}

static int frame(unsigned long owner, unsigned long peer, unsigned long len)
{
    if (rable_buffer_cap(owner) != CAPACITY || rable_buffer_len(owner) != (long)len)
        return 0;
    for (unsigned long i = 0; i < len; ++i)
        if (rable_buffer_read(owner, i) != (long)byte_at(i))
            return 0;
    if (rable_buffer_read(owner, len) != RB_UNINITIALIZED)
        return 0;
    return rable_buffer_cap(peer) == 1
        && rable_buffer_len(peer) == 1
        && rable_buffer_read(peer, 0) == 77
        && rable_buffer_read(peer, 1) == RB_UNINITIALIZED;
}

int test_buffer(void)
{
    long owner = rable_buffer_new(CAPACITY);
    long peer = rable_buffer_new(1);
    CHECK(owner > 0 && peer > owner, 101);
    unsigned long h = (unsigned long)owner, p = (unsigned long)peer;
    CHECK(rable_buffer_push(p, 77) == 0, 102);

    unsigned long len = 0, attempts = 0;
    unsigned long terminal = ACK_FULL;
    CHECK(frame(h, p, len), 103);

    /* Allocation happened before entry. The loop never grows, reserves
       or pushes into the destination; the runtime publishes exactly
       the successful read count into its already reserved suffix. */
    while (len < CAPACITY) {
        unsigned long remaining = CAPACITY - len;
#if CHUNKED
        unsigned long request = remaining < CHUNK ? remaining : CHUNK;
#else
        unsigned long request = remaining; /* canonical pilot */
#endif
        CHECK(request > 0 && request <= remaining, 104);
        long actual = rable_buffer_read_stdin(h, request);
        ++attempts;
        CHECK(attempts <= CAPACITY, 105);
        if (actual == 0) {
            terminal = 0;
            CHECK(frame(h, p, len), 106);
            break;
        }
        if (actual == HOST_ERROR) {
            terminal = ACK_ERROR;
            CHECK(frame(h, p, len), 107);
            break;
        }
        CHECK(actual > 0 && (unsigned long)actual <= request, 108);
        len += (unsigned long)actual;
        CHECK(frame(h, p, len), 109);
        /* Test-only acknowledgement synchronizes input chunks from the
           independent host. This output is not part of the future pilot. */
        CHECK(rable_io_write_byte((unsigned long)actual) == 0, 110);
    }

    CHECK(frame(h, p, len), 111);
    CHECK(rable_io_write_byte(terminal) == 0, 112);
    /* Return the actual initialized payload, not a reconstruction, as
       independent external evidence. Under this test's small blocking
       output conditions, require complete transfer. */
    CHECK(rable_buffer_write_stdout(h, 0, len) == (long)len, 113);
    CHECK(frame(h, p, len), 114);
    CHECK(rable_buffer_release(h) == 0 && rable_buffer_release(p) == 0, 115);
    return (int)len;
}
