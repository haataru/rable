/* Compile one case per generated object; every Rable object has the same
 * exported symbol and an arity selected by its explicit source entry. The
 * C declarations are the public transport ABI, not the narrow source types. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    uint64_t status;
    uint64_t value;
} ScalarResult;

_Static_assert(sizeof(ScalarResult) == 16, "two 64-bit result words");

static void check(ScalarResult actual, uint64_t status, uint64_t value, int line) {
    if (actual.status != status || actual.value != value) {
        fprintf(stderr,
                "line %d: expected status=%" PRIu64 " value=0x%016" PRIx64
                ", got status=%" PRIu64 " value=0x%016" PRIx64 "\n",
                line, status, value, actual.status, actual.value);
        exit(1);
    }
}

#define EXPECT(call, status, value) check((call), (status), (value), __LINE__)
#define SIGNED_BITS(n) ((uint64_t)(int64_t)(n))

#if defined(EIGHT)
extern ScalarResult rable_entry_scalar(uint64_t, uint64_t, uint64_t, uint64_t,
                                      uint64_t, uint64_t, uint64_t, uint64_t);
#define EIGHT_CALL(a, b, c, d, e, f, g, h) \
    rable_entry_scalar((a), (b), (c), (d), (e), (f), (g), (h))

int main(void) {
    uint64_t a = SIGNED_BITS(INT8_MIN), b = UINT8_MAX;
    uint64_t c = SIGNED_BITS(INT16_MIN), d = UINT16_MAX;
    uint64_t e = SIGNED_BITS(INT32_MIN), f = UINT32_MAX;
    uint64_t g = SIGNED_BITS(-7), h = 1;

    const uint64_t expected = UINT64_C(2147516521);
    EXPECT(EIGHT_CALL(a,b,c,d,e,f,g,h), 0, expected);
    EXPECT(EIGHT_CALL(a,b,c,d,e,f,0,h), 0, expected + 21); /* first stack argument */
    EXPECT(EIGHT_CALL(a,b,c,d,e,f,g,0), 0, expected - 1); /* second stack argument */
    EXPECT(EIGHT_CALL(128,b,c,d,e,f,g,h), 1, 0);
    EXPECT(EIGHT_CALL(a,256,c,d,e,f,g,h), 1, 0);
    EXPECT(EIGHT_CALL(a,b,32768,d,e,f,g,h), 1, 0);
    EXPECT(EIGHT_CALL(a,b,c,65536,e,f,g,h), 1, 0);
    EXPECT(EIGHT_CALL(a,b,c,d,UINT64_C(2147483648),f,g,h), 1, 0);
    EXPECT(EIGHT_CALL(a,b,c,d,e,UINT64_C(4294967296),g,h), 1, 0);
    EXPECT(EIGHT_CALL(a,b,c,d,e,f,32768,h), 1, 0);
    EXPECT(EIGHT_CALL(a,b,c,d,e,f,g,2), 1, 0);
    EXPECT(EIGHT_CALL(a,b,c,d,e,f,g,h), 0, expected);
    return 0;
}
#elif defined(CONSTANT)
extern ScalarResult rable_entry_scalar(void);
int main(void) {
    EXPECT(rable_entry_scalar(), 0, UINT64_MAX);
    EXPECT(rable_entry_scalar(), 0, UINT64_MAX);
    return 0;
}
#else
extern ScalarResult rable_entry_scalar(uint64_t);

int main(void) {
#if defined(SIGNED8)
    EXPECT(rable_entry_scalar(SIGNED_BITS(INT8_MIN)), 0, SIGNED_BITS(INT8_MIN));
    EXPECT(rable_entry_scalar(INT8_MAX), 0, INT8_MAX);
    EXPECT(rable_entry_scalar(SIGNED_BITS(-1)), 0, UINT64_MAX);
    EXPECT(rable_entry_scalar(128), 1, 0);
    EXPECT(rable_entry_scalar(256), 1, 0);
    EXPECT(rable_entry_scalar(UINT64_C(0xffffffffffffff7f)), 1, 0);
#elif defined(SIGNED16)
    EXPECT(rable_entry_scalar(SIGNED_BITS(INT16_MIN)), 0, SIGNED_BITS(INT16_MIN));
    EXPECT(rable_entry_scalar(INT16_MAX), 0, INT16_MAX);
    EXPECT(rable_entry_scalar(UINT64_MAX), 0, UINT64_MAX);
    EXPECT(rable_entry_scalar(UINT64_C(0x8000)), 1, 0);
    EXPECT(rable_entry_scalar(UINT64_C(0x10000)), 1, 0);
#elif defined(SIGNED32)
    EXPECT(rable_entry_scalar(SIGNED_BITS(INT32_MIN)), 0, SIGNED_BITS(INT32_MIN));
    EXPECT(rable_entry_scalar(INT32_MAX), 0, INT32_MAX);
    EXPECT(rable_entry_scalar(UINT64_MAX), 0, UINT64_MAX);
    EXPECT(rable_entry_scalar(UINT64_C(0x80000000)), 1, 0);
    EXPECT(rable_entry_scalar(UINT64_C(0x100000000)), 1, 0);
#elif defined(SIGNED64)
    EXPECT(rable_entry_scalar(SIGNED_BITS(INT64_MIN)), 0, SIGNED_BITS(INT64_MIN));
    EXPECT(rable_entry_scalar(INT64_MAX), 0, INT64_MAX);
    EXPECT(rable_entry_scalar(UINT64_MAX), 0, UINT64_MAX);
    EXPECT(rable_entry_scalar(0), 0, 0);
#elif defined(UNSIGNED8)
    EXPECT(rable_entry_scalar(UINT8_MAX), 0, UINT8_MAX);
    EXPECT(rable_entry_scalar(0), 0, 0);
    EXPECT(rable_entry_scalar(256), 1, 0);
    EXPECT(rable_entry_scalar(UINT64_MAX), 1, 0);
#elif defined(UNSIGNED16)
    EXPECT(rable_entry_scalar(UINT16_MAX), 0, UINT16_MAX);
    EXPECT(rable_entry_scalar(0), 0, 0);
    EXPECT(rable_entry_scalar(UINT64_C(0x10000)), 1, 0);
    EXPECT(rable_entry_scalar(UINT64_MAX), 1, 0);
#elif defined(UNSIGNED32)
    EXPECT(rable_entry_scalar(UINT32_MAX), 0, UINT32_MAX);
    EXPECT(rable_entry_scalar(0), 0, 0);
    EXPECT(rable_entry_scalar(UINT64_C(0x100000000)), 1, 0);
    EXPECT(rable_entry_scalar(UINT64_MAX), 1, 0);
#elif defined(UNSIGNED64)
    EXPECT(rable_entry_scalar(UINT64_MAX), 0, UINT64_MAX);
    EXPECT(rable_entry_scalar(UINT64_C(1) << 63), 0, UINT64_C(1) << 63);
    EXPECT(rable_entry_scalar(0), 0, 0);
#elif defined(INVERT)
    EXPECT(rable_entry_scalar(0), 0, 1);
    EXPECT(rable_entry_scalar(1), 0, 0);
    EXPECT(rable_entry_scalar(2), 1, 0);
    EXPECT(rable_entry_scalar(UINT64_MAX), 1, 0);
#elif defined(EMPTY_RESULT)
    EXPECT(rable_entry_scalar(0), 0, 0);
    EXPECT(rable_entry_scalar(1), 0, 0);
    EXPECT(rable_entry_scalar(2), 1, 0);
#elif defined(INCREMENT)
    EXPECT(rable_entry_scalar(0), 0, 1);
    EXPECT(rable_entry_scalar(41), 0, 42);
    EXPECT(rable_entry_scalar(UINT64_MAX - 1), 0, UINT64_MAX);
    EXPECT(rable_entry_scalar(UINT64_MAX), 0, UINT64_MAX);
#else
#error "define an explicit scalar fixture case"
#endif
    return 0;
}
#endif
