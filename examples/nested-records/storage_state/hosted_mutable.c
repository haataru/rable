/* The native caller sees only the documented two-word scalar transport. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    uint64_t status;
    uint64_t value;
} ScalarResult;

_Static_assert(sizeof(ScalarResult) == 16, "two transported words");
extern ScalarResult rable_entry_scalar(uint64_t count);

static void expect(uint64_t count, uint64_t status, uint64_t value) {
    ScalarResult actual = rable_entry_scalar(count);
    if (actual.status != status || actual.value != value) {
        fprintf(stderr,
                "count=%" PRIu64 " expected (%" PRIu64 ",%" PRIu64
                ") got (%" PRIu64 ",%" PRIu64 ")\n",
                count, status, value, actual.status, actual.value);
        exit(1);
    }
}

int main(void) {
    expect(0, 0, 41);
    expect(1, 0, 42);
    expect(4, 0, 45);
    expect(5, 0, 0);
    expect(UINT32_MAX, 0, 0);
    expect(UINT64_C(0x100000000), 1, 0);
    expect(UINT64_MAX, 1, 0);
    expect(1, 0, 42);
    return 0;
}
