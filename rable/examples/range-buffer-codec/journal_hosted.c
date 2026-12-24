/* The journal's private owned state is not exposed as a C memory layout. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { uint64_t status; uint64_t value; } ScalarResult;
_Static_assert(sizeof(ScalarResult) == 16, "two transported words");
extern ScalarResult rable_entry_scalar(uint64_t reading, uint64_t flags);

static void expect(uint64_t v, uint64_t flags, uint64_t status, uint64_t expected) {
    ScalarResult out = rable_entry_scalar(v,flags);
    if (out.status != status || out.value != expected) {
        fprintf(stderr, "input=%" PRIu64 " flags=%" PRIu64 " expected (%" PRIu64 ",%016" PRIx64 ") got (%" PRIu64 ",%016" PRIx64 ")\n",
            v, flags, status, expected, out.status, out.value);
        exit(1);
    }
}
int main(void) {
    const uint64_t readings[] = {0, 1, 42, 255, 256, 4660, 32768, 65534, 65535};
    for (unsigned i = 0; i < sizeof(readings) / sizeof(readings[0]); ++i)
        for (uint64_t flags = 0; flags <= 7; ++flags)
            expect(readings[i], flags, 0, readings[i]*256 + flags);
    expect(42,8,0,UINT64_MAX);
    expect(65535,255,0,UINT64_MAX);
    expect(65536,0,1,0);
    expect(0,256,1,0);
    expect(UINT64_MAX,0,1,0);
    expect(4660,5,0,4660*256+5);
    return 0;
}
