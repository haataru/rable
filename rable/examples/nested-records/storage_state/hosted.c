/* Independent consumer of the checked scalar entry. The nested record
 * layouts remain private to Rable and are never declared or shared in C. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    uint64_t status;
    uint64_t value;
} ScalarResult;

_Static_assert(sizeof(ScalarResult) == 16, "two transported result words");

extern ScalarResult rable_entry_scalar(uint64_t used);

static void expect(uint64_t input, uint64_t status, uint64_t value) {
    ScalarResult actual = rable_entry_scalar(input);
    if (actual.status != status || actual.value != value) {
        fprintf(stderr,
                "input=%" PRIu64 " expected (%" PRIu64 ",%" PRIu64
                ") got (%" PRIu64 ",%" PRIu64 ")\n",
                input, status, value, actual.status, actual.value);
        exit(1);
    }
}

int main(void) {
    expect(0, 0, 1);
    expect(41, 0, 42);
    expect(4096, 0, 4097);
    expect(4097, 0, 0); /* logical rejection inside the ordinary API */
    expect(UINT32_MAX, 0, 0);
    expect(UINT64_C(0x100000000), 1, 0); /* noncanonical u32 transport */
    expect(UINT64_MAX, 1, 0);
    expect(41, 0, 42); /* repeated after invalid transport */
    return 0;
}
