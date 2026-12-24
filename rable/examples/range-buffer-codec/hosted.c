/* Independent observation of exact bytes through the checked scalar ABI. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { uint64_t status; uint64_t value; } ScalarResult;
_Static_assert(sizeof(ScalarResult) == 16, "two transported words");
extern ScalarResult rable_entry_scalar(uint64_t reading, uint64_t flags);

static uint64_t expected_record(uint64_t v, uint64_t flags) {
    if (flags > 7) return UINT64_MAX;
    uint64_t bytes[7] = {1, 3, v / 256, v % 256, flags, 0, 0};
    uint64_t sum = 0;
    for (unsigned i = 0; i < 5; ++i) sum += bytes[i];
    bytes[5] = sum % 256;
    bytes[6] = sum / 256;
    uint64_t packed = 0;
    for (unsigned i = 0; i < 7; ++i) packed |= bytes[i] << (8 * i);
    return packed;
}
static void expect(uint64_t v, uint64_t flags, uint64_t status, uint64_t bits) {
    ScalarResult out = rable_entry_scalar(v, flags);
    if (out.status != status || out.value != bits) {
        fprintf(stderr, "input=%" PRIu64 " flags=%" PRIu64 " expected (%" PRIu64 ",%016" PRIx64 ") got (%" PRIu64 ",%016" PRIx64 ")\n",
            v, flags, status, bits, out.status, out.value);
        exit(1);
    }
}
int main(void) {
    const uint64_t readings[] = {0, 1, 42, 255, 256, 4660, 32768, 65534, 65535};
    for (unsigned i = 0; i < sizeof(readings) / sizeof(readings[0]); ++i)
        for (uint64_t flags = 0; flags <= 7; ++flags)
            expect(readings[i], flags, 0, expected_record(readings[i], flags));
    expect(42,8,0,UINT64_MAX);
    expect(65535,255,0,UINT64_MAX);
    expect(65536,0,1,0);
    expect(0,256,1,0);
    expect(UINT64_MAX,0,1,0);
    expect(4660,5,0,expected_record(4660,5));
    return 0;
}
