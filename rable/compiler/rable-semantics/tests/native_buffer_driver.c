/* Test-only driver: logical places are related to opaque ABI tokens. */
#include "linux-buffer.h"
#include <stdio.h>

enum kind { NEW, GROW, PUSH, READ, WRITE, DROP, MOVE, CAP, LEN };
struct action {
    enum kind op;
    unsigned place;
    unsigned long a, b;
    long expected;
};
static const struct action actions[] = {
#include "actions.inc"
};

int main(void)
{
    unsigned long handles[RB_LIVE_MAX] = {0};
    unsigned long last = 0;
    for (unsigned long i = 0; i < sizeof actions / sizeof *actions; ++i) {
        struct action t = actions[i];
        unsigned long *h = &handles[t.place];
        long actual;
        switch (t.op) {
        case NEW:
            actual = rable_buffer_new(t.a);
            if (actual > 0) {
                if (*h || (unsigned long)actual <= last) {
                    fprintf(stderr, "action %lu: allocation identity mismatch\n", i);
                    return 1;
                }
                last = *h = (unsigned long)actual;
                actual = 1;
            }
            break;
        case GROW: actual = rable_buffer_grow(*h, t.a); break;
        case PUSH: actual = rable_buffer_push(*h, t.a); break;
        case READ: actual = rable_buffer_read(*h, t.a); break;
        case WRITE: actual = rable_buffer_write(*h, t.a, t.b); break;
        case DROP:
            actual = rable_buffer_release(*h);
            if (!actual) *h = 0;
            break;
        case MOVE:
            if (!*h || handles[t.a]) return 2;
            handles[t.a] = *h;
            *h = 0;
            actual = 0;
            break;
        case CAP: actual = rable_buffer_cap(*h); break;
        case LEN: actual = rable_buffer_len(*h); break;
        default: return 3;
        }
        if (actual != t.expected) {
            fprintf(stderr, "action %lu op %d place %u: actual %ld expected %ld\n",
                    i, t.op, t.place, actual, t.expected);
            return 4;
        }
    }
    for (unsigned i = 0; i < RB_LIVE_MAX; ++i) {
        if (handles[i]) return 5;
    }
    return 0;
}
