#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint64_t status, value; } ScalarResult;
extern ScalarResult rable_entry_scalar(uint64_t lo, uint64_t hi, uint64_t used, uint64_t field);

struct Expected { int error; size_t count; int16_t readings[4]; };
static size_t cases, fields;

static bool ws(unsigned char c) {
    return c == 32 || c == 9 || c == 11 || c == 12 || c == 13;
}

/* Independent framing, grammar and strtol oracle; no Rable implementation. */
static struct Expected oracle(const unsigned char bytes[16], uint64_t used) {
    struct Expected result = {0,0,{0,0,0,0}};
    if (used > 16) { result.error = 4; return result; }
    size_t i = 0;
    while (i < used) {
        while (i < used && ws(bytes[i])) ++i;
        if (i == used) break;
        size_t start = i;
        while (i < used && !ws(bytes[i])) ++i;
        size_t n = i-start;
        size_t sign = bytes[start] == '-' || bytes[start] == '+';
        if (n == sign || n-sign > 5) { result.error = 1; return result; }
        char token[7];
        for (size_t j = 0; j < n; ++j) {
            unsigned char b = bytes[start+j];
            if (j >= sign && (b < '0' || b > '9')) {
                result.error = 1;
                return result;
            }
            token[j] = (char)b;
        }
        token[n] = '\0';
        long numeric = strtol(token, NULL, 10);
        if (numeric < INT16_MIN || numeric > INT16_MAX) {
            result.error = 2;
            return result;
        }
        if (result.count < 4) result.readings[result.count] = (int16_t)numeric;
        ++result.count;
    }
    if (result.count > 4) result.error = 3;
    return result;
}
static uint64_t pack(const unsigned char bytes[8]) {
    uint64_t word = 0;
    for (unsigned i = 0; i < 8; ++i) word |= (uint64_t)bytes[i] << (8*i);
    return word;
}
static int alarm(const struct Expected *e) {
    for (size_t i = 0; i+1 < e->count; ++i) {
        if (e->readings[i] < 20 && e->readings[i+1] < 20) return (int)(2*i+1);
        if (e->readings[i] > 80 && e->readings[i+1] > 80) return (int)(2*i+2);
    }
    return 0;
}
static void check(const unsigned char bytes[16], uint64_t used) {
    struct Expected e = oracle(bytes,used);
    uint64_t lo=pack(bytes), hi=pack(bytes+8);
    for (unsigned f=0; f<6; ++f) {
        int64_t want;
        if (e.error) want = 40000 + e.error;
        else if (f == 0) want = (int64_t)e.count;
        else if (f <= 4) want = e.readings[f-1];
        else want = alarm(&e);
        ScalarResult got = rable_entry_scalar(lo,hi,used,f);
        if (got.status != 0 || got.value != (uint64_t)want) {
            fprintf(stderr,"case %zu field %u failed (length %llu, expected %lld)\n",
                    cases,f,(unsigned long long)used,(long long)want);
            exit(1);
        }
        ++fields;
    }
    ++cases;
}
static void line(const char *text) {
    unsigned char bytes[16];
    memset(bytes,255,sizeof(bytes));
    size_t n = strlen(text);
    memcpy(bytes,text,n<16?n:16);
    check(bytes,n);
}
int main(void) {
    const char *edge[] = {
        "", " ", " \t\r\v\f", "-22 91 92 70", "32767 -32768", "32768", "-32769",
        "+", "-", "-0 00000", "+00000", "000000", "12x", "1\n2", "1\t2\r3\v4",
        "0 1 2 3 4", "0 1 2 3 4 x", "0 1 2 3 4 -32769", "0 1 2 3 4 5 6 7",
        " 0 1 2 3 4 5 6 7", "12345678901234567", "  91\t92 "
    };
    for (size_t i=0;i<sizeof(edge)/sizeof(edge[0]);++i) line(edge[i]);
    // Cross-product of short chronological measurement tokens and separators.
    const char *tokens[] = {"-1","0","20","80","91"};
    for (unsigned n=1; n<=4; ++n) {
        unsigned combinations=1;
        for (unsigned k=0;k<n;++k) combinations*=5;
        for (unsigned q=0;q<combinations;++q) {
            char text[32] = "";
            unsigned v=q;
            for (unsigned j=0;j<n;++j) {
                if (j) strcat(text,j%2 ? "\t" : " ");
                strcat(text,tokens[v%5]);
                v/=5;
            }
            line(text);
        }
    }
    // Every byte substitution in a representative valid line, including NUL.
    const unsigned char known[16] = {' ','-','2','2',' ','9','1','\t','9','2',' ','7','0',' ',' ',' '};
    for (unsigned pos=0;pos<16;++pos) {
        for (unsigned b=0;b<256;++b) {
            unsigned char bytes[16];
            memcpy(bytes,known,sizeof(bytes));
            bytes[pos]=(unsigned char)b;
            check(bytes,16);
        }
    }
    for (uint64_t n=0;n<=17;++n) check(known,n);
    check(known,UINT64_MAX);
    printf("%zu independent line cases; %zu native observations\n",cases,fields);
    return 0;
}
