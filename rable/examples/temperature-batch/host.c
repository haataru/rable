/* Hosted I/O for a verified Rable object. No temperature decisions live here. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct { uint64_t status, value; } ScalarResult;
extern ScalarResult rable_entry_scalar(uint64_t, uint64_t, uint64_t, uint64_t,
                                      uint64_t, uint64_t, uint64_t);

enum { MAX_LINE = 256, SAMPLES = 4 };

static bool separator(unsigned char c) {
    return c == ' ' || c == '\t' || c == '\r' || c == '\v' || c == '\f';
}

/* Exact token grammar: [+-]?[0-9]{1,5}, in signed 16-bit range. */
static bool reading(const unsigned char *p, size_t n, int16_t *out) {
    bool negative = n && *p == '-';
    if (n && (*p == '+' || negative)) { ++p; --n; }
    if (!n || n > 5) return false;
    int32_t value = 0;
    for (size_t i = 0; i < n; ++i) {
        if (p[i] < '0' || p[i] > '9') return false;
        value = value * 10 + (p[i] - '0');
    }
    if (negative) value = -value;
    if (value < INT16_MIN || value > INT16_MAX) return false;
    *out = (int16_t)value;
    return true;
}

static uint64_t word(int16_t value) { return (uint64_t)(int64_t)value; }

/* 0: processed, 1: infrastructure error, 2: invalid record. */
static int batch(const unsigned char *line, size_t n, int16_t low, int16_t high) {
    int16_t samples[SAMPLES] = {0};
    size_t i = 0, used = 0;
    while (i < n) {
        if (separator(line[i])) { ++i; continue; }
        size_t start = i;
        while (i < n && !separator(line[i])) ++i;
        int16_t v;
        if (!reading(line + start, i - start, &v)) {
            puts("{\"error\":\"invalid_reading\"}");
            return 2;
        }
        if (used < SAMPLES) samples[used] = v;
        ++used;
    }
    ScalarResult report = rable_entry_scalar(word(samples[0]), word(samples[1]),
        word(samples[2]), word(samples[3]), used, word(low), word(high));
    if (report.status != 0 || report.value > 8) {
        fputs("unexpected Rable scalar ABI result\n", stderr);
        return 1;
    }
    unsigned code = (unsigned)report.value;
    if (code == 0) puts("{\"status\":\"clear\"}");
    else if (code >= 7) {
        puts(code == 7 ? "{\"error\":\"invalid_count\"}" : "{\"error\":\"inverted_band\"}");
        return 2;
    } else {
        printf("{\"status\":\"alarm\",\"direction\":\"%s\",\"first_index\":%u}\n",
               code % 2 ? "below" : "above", (code - 1) / 2);
    }
    return 0;
}

int main(int argc, char **argv) {
    int16_t low = 20, high = 80;
    if (argc != 1 && (argc != 3 ||
        !reading((const unsigned char *)argv[1], strlen(argv[1]), &low) ||
        !reading((const unsigned char *)argv[2], strlen(argv[2]), &high))) {
        fputs("usage: temperature-batch [LOW HIGH]\n", stderr);
        return 2;
    }
    unsigned char line[MAX_LINE];
    size_t n = 0;
    bool too_long = false;
    int result = 0;
    for (;;) {
        int c = getchar();
        if (c == EOF && ferror(stdin)) { perror("stdin"); return 1; }
        if (c != EOF && c != '\n') {
            if (n < sizeof(line)) line[n++] = (unsigned char)c;
            else too_long = true;
            continue;
        }
        if (c == EOF && !n) break;
        if (too_long) { puts("{\"error\":\"line_too_long\"}"); result = 2; }
        else {
            int rc = batch(line, n, low, high);
            if (rc == 1) return 1;
            if (rc == 2) result = 2;
        }
        if (fflush(stdout) == EOF) { perror("stdout"); return 1; }
        if (c == EOF) break;
        n = 0;
        too_long = false;
    }
    return result;
}
