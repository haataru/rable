/* Slot table and handles remain private Rable values. Only the exact scalar
 * exercise input and result use the checked external transport. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    uint64_t status;
    uint64_t value;
} ScalarResult;

_Static_assert(sizeof(ScalarResult) == 16, "two transported words");
extern ScalarResult rable_entry_scalar(uint64_t first);

static void expect(uint64_t first, uint64_t status, uint64_t value) {
    ScalarResult actual = rable_entry_scalar(first);
    if (actual.status != status || actual.value != value) {
        fprintf(stderr,
                "first=%" PRIu64 " expected (%" PRIu64 ",%" PRIu64
                ") got (%" PRIu64 ",%" PRIu64 ")\n",
                first, status, value, actual.status, actual.value);
        exit(1);
    }
}

int main(void) {
    expect(0, 0, 41);
    expect(1, 0, 42);
    expect(100, 0, 141);
    expect(UINT16_MAX, 0, 65576);
    expect(UINT64_C(65536), 1, 0);
    expect(UINT64_MAX, 1, 0);
    expect(1, 0, 42);
    return 0;
}
