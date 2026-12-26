/* Framing and presentation only. Every numeric token and alarm is Rable's. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct { uint64_t status, value; } ScalarResult;
extern ScalarResult rable_entry_scalar(uint64_t lo, uint64_t hi, uint64_t used);

enum { CAPACITY = 16 };

static uint64_t pack(const unsigned char bytes[8]) {
    uint64_t word = 0;
    for (unsigned i = 0; i < 8; ++i) word |= (uint64_t)bytes[i] << (8*i);
    return word;
}

/* Return 0 for successful record, 2 for its data error, 1 for I/O/ABI error. */
static int batch(const unsigned char line[CAPACITY], size_t used) {
    ScalarResult report = rable_entry_scalar(pack(line),pack(line+8),used);
    if (report.status != 0) {
        fputs("unexpected scalar transport rejection\n", stderr);
        return 1;
    }
    int disposition = 0;
    int printed;
    switch (report.value) {
        case 0:
            printed = puts("{\"status\":\"clear\"}");
            break;
        case 1: case 2: case 3: case 4: case 5: case 6:
            printed = printf("{\"status\":\"alarm\",\"direction\":\"%s\",\"first_index\":%u}\n",
                report.value % 2 ? "below" : "above", (unsigned)((report.value-1)/2));
            break;
        case 40001:
            printed = puts("{\"error\":\"malformed\"}");
            disposition = 2;
            break;
        case 40002:
            printed = puts("{\"error\":\"out_of_range\"}");
            disposition = 2;
            break;
        case 40003:
            printed = puts("{\"error\":\"invalid_count\"}");
            disposition = 2;
            break;
        case 40004:
            printed = puts("{\"error\":\"line_too_long\"}");
            disposition = 2;
            break;
        default:
            fputs("unexpected Rable line result\n", stderr);
            return 1;
    }
    if (printed < 0 || fflush(stdout) == EOF) { perror("stdout"); return 1; }
    return disposition;
}

int main(int argc, char **argv) {
    if (argc != 1) {
        fprintf(stderr,"usage: %s < measurement-lines (calibration 20..80)\n",argv[0]);
        return 2;
    }
    unsigned char line[CAPACITY] = {0};
    size_t used = 0;
    int exit_status = 0;
    for (;;) {
        int c = getchar();
        if (c == EOF && ferror(stdin)) { perror("stdin"); return 1; }
        if (c != EOF && c != '\n') {
            if (used < CAPACITY) line[used++] = (unsigned char)c;
            else used = CAPACITY+1;  /* Rable classifies the overlong line. */
            continue;
        }
        if (c == EOF && used == 0) break;
        int rc = batch(line,used);
        if (rc == 1) return 1;
        if (rc == 2) exit_status = 2;
        if (c == EOF) break;
        used = 0;
        memset(line,0,sizeof(line));
    }
    return exit_status;
}
