#include <stdint.h>
#include <stdio.h>

typedef struct { uint64_t status, value; } ScalarResult;
extern ScalarResult rable_entry_scalar(uint64_t lo, uint64_t hi);

int main(void) {
    for (int lo = INT8_MIN; lo <= INT8_MAX; ++lo) {
        for (int hi = INT8_MIN; hi <= INT8_MAX; ++hi) {
            ScalarResult got = rable_entry_scalar((uint64_t)(int64_t)lo,
                                                  (uint64_t)(int64_t)hi);
            uint64_t expected = (uint64_t)(hi > lo ? hi - lo : 0);
            if (got.status != 0 || got.value != expected) {
                fprintf(stderr, "range %d..%d failed\n", lo, hi);
                return 1;
            }
        }
    }
    puts("All 65,536 signed byte endpoint pairs agree with the native range oracle");
    return 0;
}
