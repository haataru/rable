#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

// Public transport uses words rather than C narrow integer types.
typedef struct {
    uint64_t status;
    uint64_t value;
} Result;
_Static_assert(sizeof(Result) == 16, "two 64-bit return words");

static void check(Result actual, uint64_t status, uint64_t value) {
    if (actual.status != status || actual.value != value) {
        fprintf(stderr, "entry returned (%llu,%llu), expected (%llu,%llu)\n",
                (unsigned long long)actual.status, (unsigned long long)actual.value,
                (unsigned long long)status, (unsigned long long)value);
        exit(1);
    }
}

#if ABI_CASE == 10
extern Result rable_entry_scalar(uint64_t, uint64_t, uint64_t, uint64_t,
                                 uint64_t, uint64_t, uint64_t, uint64_t);

int main(void) {
    // Words 7 and 8 cross the SysV register/stack argument boundary.
    const uint64_t a = UINT64_C(18446744073709551488);
    const uint64_t c = UINT64_C(18446744073709518848);
    const uint64_t e = UINT64_C(18446744071562067968);
    check(rable_entry_scalar(a, 255, c, 65535, e, 4294967295, 1, UINT64_MAX),
          0, UINT64_MAX);
    check(rable_entry_scalar(a, 255, c, 65535, e, 4294967295, 2, UINT64_MAX),
          1, 0);
    check(rable_entry_scalar(a, 255, c, 65535, e, 4294967295, 1, 42), 0, 42);
}
#elif ABI_CASE == 12
extern Result rable_entry_scalar(void);

int main(void) {
    check(rable_entry_scalar(), 0, UINT64_C(9223372036854775808));
}
#else
extern Result rable_entry_scalar(uint64_t);

int main(void) {
    check(rable_entry_scalar(0), 0, 0);
#if ABI_CASE == 1
    check(rable_entry_scalar(127), 0, 127);
    check(rable_entry_scalar(UINT64_C(18446744073709551488)), 0, UINT64_C(18446744073709551488));
    check(rable_entry_scalar(255), 1, 0);
    check(rable_entry_scalar(128), 1, 0);
    check(rable_entry_scalar(UINT64_MAX), 0, UINT64_MAX);
#elif ABI_CASE == 2
    check(rable_entry_scalar(32767), 0, 32767);
    check(rable_entry_scalar(UINT64_C(18446744073709518848)), 0, UINT64_C(18446744073709518848));
    check(rable_entry_scalar(65535), 1, 0);
    check(rable_entry_scalar(UINT64_MAX), 0, UINT64_MAX);
#elif ABI_CASE == 3
    check(rable_entry_scalar(2147483647), 0, 2147483647);
    check(rable_entry_scalar(UINT64_C(18446744071562067968)), 0, UINT64_C(18446744071562067968));
    check(rable_entry_scalar(UINT64_C(4294967295)), 1, 0);
    check(rable_entry_scalar(UINT64_MAX), 0, UINT64_MAX);
#elif ABI_CASE == 4
    check(rable_entry_scalar(UINT64_C(9223372036854775807)), 0, UINT64_C(9223372036854775807));
    check(rable_entry_scalar(UINT64_C(9223372036854775808)), 0, UINT64_C(9223372036854775808));
    check(rable_entry_scalar(UINT64_MAX), 0, UINT64_MAX);
#elif ABI_CASE == 5
    check(rable_entry_scalar(255), 0, 255);
    check(rable_entry_scalar(256), 1, 0);
    check(rable_entry_scalar(UINT64_MAX), 1, 0);
#elif ABI_CASE == 6
    check(rable_entry_scalar(65535), 0, 65535);
    check(rable_entry_scalar(65536), 1, 0);
    check(rable_entry_scalar(UINT64_MAX), 1, 0);
#elif ABI_CASE == 7
    check(rable_entry_scalar(UINT64_C(4294967295)), 0, UINT64_C(4294967295));
    check(rable_entry_scalar(UINT64_C(4294967296)), 1, 0);
    check(rable_entry_scalar(UINT64_MAX), 1, 0);
#elif ABI_CASE == 8
    check(rable_entry_scalar(UINT64_MAX), 0, UINT64_MAX);
    check(rable_entry_scalar(UINT64_C(9223372036854775808)), 0, UINT64_C(9223372036854775808));
#elif ABI_CASE == 9
    check(rable_entry_scalar(1), 0, 1);
    check(rable_entry_scalar(2), 1, 0);
    check(rable_entry_scalar(UINT64_MAX), 1, 0);
#elif ABI_CASE == 11
    check(rable_entry_scalar(1), 0, 0);
    check(rable_entry_scalar(2), 1, 0);
#else
#error "unsupported scalar ABI test case"
#endif
    // Exercise a valid invocation after an invalid one, not a sticky status.
    check(rable_entry_scalar(0), 0, 0);
}
#endif
