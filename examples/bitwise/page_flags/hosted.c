/* Independent native observation of every canonical u8 input word. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    uint64_t status;
    uint64_t value;
} ScalarResult;

_Static_assert(sizeof(ScalarResult) == 16, "two transported words");
extern ScalarResult rable_entry_scalar(uint64_t word);

static void expect(uint64_t word, uint64_t status, uint64_t value) {
    ScalarResult actual = rable_entry_scalar(word);
    if (actual.status != status || actual.value != value) {
        fprintf(stderr,
                "word=%" PRIu64 " expected (%" PRIu64 ",%" PRIu64
                ") got (%" PRIu64 ",%" PRIu64 ")\n",
                word, status, value, actual.status, actual.value);
        exit(1);
    }
}

int main(void) {
    for (uint64_t word = 0; word <= UINT8_MAX; ++word) {
        uint64_t expected = (word ^ UINT64_C(64)) & UINT64_C(223);
        expect(word, 0, expected);
    }
    expect(256, 1, 0);
    expect(511, 1, 0);
    expect(UINT64_MAX, 1, 0);
    expect(170, 0, 202);
    return 0;
}
