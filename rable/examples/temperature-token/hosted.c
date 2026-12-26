#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { uint64_t status, value; } ScalarResult;
extern ScalarResult rable_entry_scalar(uint64_t,uint64_t,uint64_t,uint64_t,
                                      uint64_t,uint64_t,uint64_t);
static size_t observations;

static int64_t expected(const unsigned char bytes[6], uint64_t n) {
    if (n == 0 || n > 6) return 40001;
    uint64_t first = bytes[0] == '+' || bytes[0] == '-';
    if (n == first || n-first > 5) return 40001;
    char token[7];
    for (uint64_t i = 0; i < n; ++i) {
        if (i >= first && (bytes[i] < '0' || bytes[i] > '9')) return 40001;
        token[i] = (char)bytes[i];
    }
    token[n] = '\0';
    long numeric = strtol(token, NULL, 10);
    if (numeric < INT16_MIN || numeric > INT16_MAX) return 40002;
    return numeric;
}

static void check(const unsigned char bytes[6], uint64_t n) {
    const int64_t want = expected(bytes, n);
    ScalarResult got = rable_entry_scalar(bytes[0],bytes[1],bytes[2],
                                         bytes[3],bytes[4],bytes[5],n);
    if (got.status != 0 || got.value != (uint64_t)want) {
        fprintf(stderr, "token mismatch at case %zu, length %llu\n",
                observations, (unsigned long long)n);
        exit(1);
    }
    ++observations;
}

int main(void) {
    unsigned limit = 10;
    for (unsigned len = 1; len <= 5; ++len, limit *= 10) {
        for (unsigned value = 0; value < limit; ++value) {
            for (unsigned sign = 0; sign < 3; ++sign) {
                unsigned char bytes[6] = {255,255,255,255,255,255};
                unsigned first = sign != 0;
                if (sign) bytes[0] = sign == 1 ? '+' : '-';
                unsigned remaining = value;
                for (unsigned j = len; j > 0; --j) {
                    bytes[first+j-1] = '0' + remaining % 10;
                    remaining /= 10;
                }
                check(bytes, first+len);
            }
        }
        // Every possible byte at every active position of each token shape.
        for (unsigned sign = 0; sign < 3; ++sign) {
            unsigned first = sign != 0;
            for (unsigned position = 0; position < first+len; ++position) {
                for (unsigned b = 0; b < 256; ++b) {
                    unsigned char bytes[6] = {255,255,255,255,255,255};
                    for (unsigned j = 0; j < len; ++j) bytes[first+j] = '0';
                    if (sign) bytes[0] = sign == 1 ? '+' : '-';
                    bytes[position] = (unsigned char)b;
                    check(bytes, first+len);
                }
            }
        }
    }
    unsigned char bytes[6] = {'0','0','0','0','0','0'};
    check(bytes, 0);
    check(bytes, 6);
    check(bytes, 7);
    check(bytes, UINT64_MAX);
    bytes[0] = '-';
    check(bytes, 1);
    printf("%zu independent ASCII token observations passed\n", observations);
    return 0;
}
