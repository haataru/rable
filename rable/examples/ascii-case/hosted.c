#include <ctype.h>
#include <stdint.h>
#include <stdio.h>

typedef struct { uint64_t status, value; } ScalarResult;
extern ScalarResult rable_entry_scalar(uint64_t byte);
int main(void) {
    for (unsigned byte=0; byte<=UINT8_MAX; ++byte) {
        ScalarResult got = rable_entry_scalar(byte);
        uint64_t want = (uint64_t)toupper((int)byte); /* C locale */
        if (got.status != 0 || got.value != want) {
            fprintf(stderr,"ASCII uppercase mismatch at byte %u\n",byte);
            return 1;
        }
    }
    puts("All 256 canonical byte inputs agree with the C-locale oracle");
    return 0;
}
