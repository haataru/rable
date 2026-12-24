#include <stdint.h>

typedef struct {
    uint64_t status;
    uint64_t value;
} Result;
_Static_assert(sizeof(Result) == 16, "two 64-bit return words");

extern Result rable_entry_scalar(void);

int main(void) {
    Result observed = rable_entry_scalar();
    return observed.status == 0 && observed.value == 110 ? 0 : 1;
}
