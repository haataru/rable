/* Freestanding test-only harness for private read-only file capabilities. */
#include "linux-buffer.h"
#if CASE == 3
#include <stddef.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <linux/prctl.h>
#endif

unsigned long rable_file_open_readonly(unsigned long path_buffer);
long rable_file_read_into(unsigned long file, unsigned long buffer, unsigned long requested);
long rable_file_close(unsigned long file);

#define FILE_BIT (1UL << 63)
enum { OPEN_HOST_ERROR = 1, OPEN_BAD_BUFFER = 2, OPEN_BAD_PATH = 3,
       OPEN_LIMIT = 4, IO_ERROR = -10, BAD_READ_BUFFER = -12 };
#define CHECK(expr, code) do { if (!(expr)) return (code); } while (0)

static unsigned long path_bytes(const unsigned char *bytes, unsigned long len)
{
    long token = rable_buffer_new(len + 4);
    if (token <= 0)
        return 0;
    for (unsigned long i = 0; i < len; ++i)
        if (rable_buffer_push((unsigned long)token, bytes[i]) != 0) {
            (void)rable_buffer_release((unsigned long)token);
            return 0;
        }
    return (unsigned long)token;
}

static unsigned long path(const char *text)
{
    unsigned long len = 0;
    while (text[len])
        ++len;
    return path_bytes((const unsigned char *)text, len);
}

#if CASE == 1
static int same_path(unsigned long token, const char *text)
{
    unsigned long len = 0;
    while (text[len]) {
        if (rable_buffer_read(token, len) != (unsigned char)text[len])
            return 0;
        ++len;
    }
    return rable_buffer_len(token) == (long)len
        && rable_buffer_cap(token) == (long)(len + 4)
        && rable_buffer_read(token, len) == RB_UNINITIALIZED;
}

int test_buffer(void)
{
    CHECK(rable_file_open_readonly(0) == OPEN_BAD_BUFFER, 1);
    CHECK(rable_file_read_into(0, 0, 0) == RB_BAD_HANDLE, 2);
    CHECK(rable_file_close(0) == RB_BAD_HANDLE, 3);

    unsigned long empty = path("");
    unsigned long nul = path_bytes((const unsigned char *)"good-a\0suffix", 13);
    unsigned long huge = (unsigned long)rable_buffer_new(4096);
    CHECK(empty && nul && huge, 4);
    for (unsigned long i = 0; i < 4096; ++i)
        CHECK(rable_buffer_push(huge, 'a') == 0, 5);
    CHECK(rable_file_open_readonly(empty) == OPEN_BAD_PATH, 6);
    CHECK(rable_file_open_readonly(nul) == OPEN_BAD_PATH, 7);
    CHECK(rable_file_open_readonly(huge) == OPEN_BAD_PATH, 8);
    CHECK(rable_buffer_release(empty) == 0 && rable_buffer_release(nul) == 0
          && rable_buffer_release(huge) == 0, 9);
    CHECK(rable_file_open_readonly(empty) == OPEN_BAD_BUFFER, 10);

    const char *bad_paths[] = {"missing", "directory", "fifo", "symlink", "unreadable"};
    for (unsigned long i = 0; i < sizeof bad_paths / sizeof bad_paths[0]; ++i) {
        unsigned long invalid = path(bad_paths[i]);
        CHECK(invalid, 11);
        CHECK(rable_file_open_readonly(invalid) == OPEN_HOST_ERROR, 12);
        CHECK(same_path(invalid, bad_paths[i]), 13);
        CHECK(rable_buffer_release(invalid) == 0, 14);
    }

    unsigned long a = path("good-a"), b = path("good-b");
    CHECK(a && b, 15);
    unsigned long first = rable_file_open_readonly(a);
    unsigned long independent = rable_file_open_readonly(a);
    unsigned long other = rable_file_open_readonly(b);
    CHECK(first == (FILE_BIT | 1) && independent == (FILE_BIT | 2)
          && other == (FILE_BIT | 3), 16);
    CHECK(same_path(a, "good-a") && same_path(b, "good-b"), 17);
    /* File and buffer token domains are disjoint. */
    CHECK(rable_buffer_len(first) == RB_BAD_HANDLE, 18);
    CHECK(rable_file_close(a) == RB_BAD_HANDLE, 19);
    CHECK(rable_file_read_into(first, other, 0) == BAD_READ_BUFFER, 20);

    long target = rable_buffer_new(10), peer = rable_buffer_new(5);
    CHECK(target > 0 && peer > 0, 21);
    unsigned long t = (unsigned long)target, p = (unsigned long)peer;
    CHECK(rable_buffer_push(t, 90) == 0 && rable_buffer_push(p, 77) == 0, 22);
    CHECK(rable_file_read_into(first, t, ~0UL) == RB_FULL, 23);
    CHECK(rable_file_read_into(first, t, 10) == RB_FULL, 24);
    CHECK(rable_file_read_into(first, t, 0) == 0, 25);
    CHECK(rable_file_read_into(first, t, 2) == 2, 26);
    CHECK(rable_buffer_len(t) == 3 && rable_buffer_cap(t) == 10, 27);
    CHECK(rable_buffer_read(t, 0) == 90 && rable_buffer_read(t, 1) == 0
          && rable_buffer_read(t, 2) == 255, 28);
    /* Independent open of the same regular file starts at offset zero. */
    CHECK(rable_file_read_into(independent, p, 1) == 1, 29);
    CHECK(rable_buffer_read(p, 0) == 77 && rable_buffer_read(p, 1) == 0, 30);
    CHECK(rable_file_read_into(first, t, 7) == 5, 31);
    CHECK(rable_buffer_len(t) == 8 && rable_buffer_cap(t) == 10, 32);
    const unsigned char expected[] = {90, 0, 255, 42, 128, 65, 66, 67};
    for (unsigned long i = 0; i < sizeof expected; ++i)
        CHECK(rable_buffer_read(t, i) == expected[i], 33);
    CHECK(rable_file_read_into(first, t, 2) == 0, 34);
    CHECK(rable_buffer_len(t) == 8 && rable_buffer_read(t, 8) == RB_UNINITIALIZED, 35);
    CHECK(rable_file_read_into(other, p, 3) == 3, 36);
    CHECK(rable_buffer_len(p) == 5 && rable_buffer_cap(p) == 5, 37);
    CHECK(rable_buffer_read(p, 2) == 9 && rable_buffer_read(p, 3) == 8
          && rable_buffer_read(p, 4) == 7, 38);
    CHECK(rable_file_read_into(other, p, 1) == RB_FULL, 39);
    CHECK(rable_file_read_into(other, p, 0) == 0, 40);
    CHECK(same_path(a, "good-a") && same_path(b, "good-b"), 41);

    CHECK(rable_file_close(first) == 0, 42);
    CHECK(rable_file_close(first) == RB_BAD_HANDLE, 43);
    CHECK(rable_file_read_into(first, t, 0) == RB_BAD_HANDLE, 44);
    CHECK(rable_file_close(independent) == 0 && rable_file_close(other) == 0, 45);

    unsigned long handles[16];
    for (unsigned long i = 0; i < 16; ++i) {
        handles[i] = rable_file_open_readonly(a);
        CHECK(handles[i] == (FILE_BIT | (4 + i)), 46);
    }
    CHECK(rable_file_open_readonly(a) == OPEN_LIMIT, 47);
    CHECK(rable_file_close(handles[5]) == 0, 48);
    unsigned long replacement = rable_file_open_readonly(a);
    CHECK(replacement == (FILE_BIT | 20), 49);
    CHECK(rable_file_read_into(handles[5], t, 0) == RB_BAD_HANDLE, 50);
    CHECK(rable_file_close(replacement) == 0, 51);
    for (unsigned long i = 0; i < 16; ++i)
        if (i != 5)
            CHECK(rable_file_close(handles[i]) == 0, 52);
    /* Repeated open/close under a low descriptor limit catches leaked
       O_PATH probes, procfs directories or readable descriptors. */
    for (unsigned long i = 0; i < 100; ++i) {
        unsigned long f = rable_file_open_readonly(a);
        CHECK(f == (FILE_BIT | (21 + i)), 53);
        CHECK(rable_file_close(f) == 0, 54);
    }
    CHECK(rable_buffer_release(a) == 0 && rable_buffer_release(b) == 0, 55);
    CHECK(rable_buffer_release(t) == 0 && rable_buffer_release(p) == 0, 56);
    /* Raw Linux open does not impose the independent application UTF-8
       predicate. This is a local temporary regular file with a non-UTF8
       pathname; it does not select or inspect any actual user path. */
    const unsigned char raw_path[] = {'r', 'a', 'w', '-', 0xff};
    unsigned long raw = path_bytes(raw_path, sizeof raw_path);
    CHECK(raw, 57);
    unsigned long raw_file = rable_file_open_readonly(raw);
    CHECK(raw_file & FILE_BIT, 58);
    long raw_target = rable_buffer_new(2);
    CHECK(raw_target > 0, 59);
    CHECK(rable_file_read_into(raw_file, (unsigned long)raw_target, 2) == 1, 60);
    CHECK(rable_buffer_read((unsigned long)raw_target, 0) == 17, 83);
    CHECK(rable_file_close(raw_file) == 0 && rable_buffer_release(raw) == 0
          && rable_buffer_release((unsigned long)raw_target) == 0, 84);
    return 0;
}
#elif CASE == 2
/* Test-only descriptor-table observation, not exported by the runtime. */
static long fd_flags(long fd)
{
    long result;
    __asm__ volatile ("syscall" : "=a"(result) : "0"(72L), "D"(fd), "S"(1L), "d"(0L)
                      : "rcx", "r11", "memory", "cc");
    return result;
}

int test_buffer(void)
{
    unsigned long a = path("good-a");
    CHECK(a, 61);
    /* With RLIMIT_NOFILE=5 openat(O_PATH) and the procfs directory fit,
       but reopening a third private descriptor fails. All temporary FDs
       must be closed before reporting that host failure. */
    CHECK(fd_flags(3) == -9 && fd_flags(4) == -9, 62);
    for (unsigned long i = 0; i < 10; ++i) {
        CHECK(rable_file_open_readonly(a) == OPEN_HOST_ERROR, 63);
        CHECK(fd_flags(3) == -9 && fd_flags(4) == -9, 64);
    }
    CHECK(rable_buffer_release(a) == 0, 65);
    return 0;
}
#elif CASE == 3
/* Local fault injection: permit all syscalls except read, which the
   kernel returns as EIO. No outside process or descriptor is accessed. */
static int deny_read(void)
{
    long result;
    register long arg4 __asm__("r10") = 0;
    register long arg5 __asm__("r8") = 0;
    __asm__ volatile ("syscall" : "=a"(result)
                      : "0"(157L), "D"((long)PR_SET_NO_NEW_PRIVS), "S"(1L), "d"(0L),
                        "r"(arg4), "r"(arg5)
                      : "rcx", "r11", "memory", "cc");
    if (result != 0)
        return 0;
    struct sock_filter filter[] = {
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, nr)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, 0, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | 5),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
    };
    struct sock_fprog program = { .len = sizeof filter / sizeof filter[0], .filter = filter };
    __asm__ volatile ("syscall" : "=a"(result)
                      : "0"(317L), "D"((long)SECCOMP_SET_MODE_FILTER), "S"(0L), "d"(&program)
                      : "rcx", "r11", "memory", "cc");
    return result == 0;
}

int test_buffer(void)
{
    unsigned long a = path("good-a");
    long target = rable_buffer_new(8);
    long peer = rable_buffer_new(1);
    CHECK(a && target > 0 && peer > 0, 71);
    unsigned long t = (unsigned long)target, p = (unsigned long)peer;
    unsigned long f = rable_file_open_readonly(a);
    CHECK(f & FILE_BIT, 72);
    CHECK(rable_buffer_push(t, 91) == 0 && rable_buffer_push(p, 17) == 0, 73);
    CHECK(deny_read(), 74);
    CHECK(rable_file_read_into(f, t, 3) == IO_ERROR, 75);
    CHECK(rable_buffer_len(t) == 1 && rable_buffer_cap(t) == 8, 76);
    CHECK(rable_buffer_read(t, 0) == 91 && rable_buffer_read(t, 1) == RB_UNINITIALIZED, 77);
    CHECK(rable_buffer_read(p, 0) == 17 && rable_buffer_len(p) == 1, 78);
    CHECK(rable_file_read_into(f, t, 0) == 0, 79);
    CHECK(rable_file_close(f) == 0, 80);
    CHECK(rable_file_read_into(f, t, 0) == RB_BAD_HANDLE, 81);
    CHECK(rable_buffer_release(a) == 0 && rable_buffer_release(t) == 0 && rable_buffer_release(p) == 0, 82);
    return 0;
}
#else
#error "invalid file capability test case"
#endif
