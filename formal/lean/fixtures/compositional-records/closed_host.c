#include <stdint.h>

// The existing closed-entry ABI has no source aggregate parameters.
extern uint64_t rable_entry(void);

int main(void) {
    return rable_entry() == 53 ? 0 : 1;
}
