# Experimental native read-only file capability

The private `--cfg rable_buffer_file` option adds exactly three symbols
to the existing no_std Linux x86-64 byte-buffer object. It is not
available to Rable source and does not change ordinary runtime linkage.
The file table is separate from the byte-buffer table, permits at most
sixteen simultaneous live file capabilities, and never reuses a token.
File tokens have the high bit set, whereas native buffer tokens are
positive values at most i64::MAX. No raw fd, pointer or kernel object
identifier is provided to a caller.

## Regular local file open

`rable_file_open_readonly(path_buffer: u64) -> u64` consumes no owner.
It requires a live native buffer token whose exact initialized prefix
contains 1..4095 pathname bytes without interior NUL. The pathname need
not be UTF-8 at this ABI; a future source profile may impose additional
type restrictions. Reserved-but-uninitialized slack is ignored, the
source owner and all bytes remain unchanged, and the runtime adds a
single NUL terminator in private stack storage.

Result is a tagged word:

| Value | Meaning |
| --- | --- |
| high bit set | Fresh file capability, private offset initially zero |
| 1 | Ordinary host open error or unsupported file/filesystem |
| 2 | Invalid path-buffer token (including zero/stale/file token) |
| 3 | Invalid pathname: empty, over 4095 bytes, or contains NUL |
| 4 | File slot or nonreused token exhaustion |

Every failed open produces no capability and consumes neither token
nor file slot. The runtime first uses Linux `openat` with
`O_PATH | O_NOFOLLOW | O_CLOEXEC` to pin the object without activating
its ordinary read-open operation; this also pins a final symlink itself,
which is rejected by the subsequent regular-file type check. The
metadata query uses `statx` on the pinned descriptor with
`AT_EMPTY_PATH` and verifies that the type/inode fields were returned.
The preliminary filesystem check accepts only ext-family, tmpfs, XFS,
Btrfs or overlayfs. Directory, symlink, FIFO, device, special and
unsupported/pseudo filesystem objects are rejected before the ordinary
read-open. A pinned internal `/proc/self/fd` directory must report
procfs; the runtime constructs only the decimal name of its own still
live probe descriptor and reopens that object in read-only mode with
close-on-exec and nonblocking flags. Type, device/inode identity and
filesystem support are rechecked on the readable descriptor. All
temporary descriptors are released on every ordinary failure path and
before successful capability publication. See the Linux man-pages
descriptions of [O_PATH and openat](https://man7.org/linux/man-pages/man2/open.2.html),
[statx](https://man7.org/linux/man-pages/man2/statx.2.html),
[proc descriptor links](https://man7.org/linux/man-pages/man5/proc_pid_fd.5.html)
and [fstatfs](https://man7.org/linux/man-pages/man2/statfs.2.html).

This profile assumes a trusted Linux kernel, standard procfs descriptor
directory for the active process, existing process credentials and
exclusive, non-reentrant access to the private runtime descriptor table.
It is not a filesystem sandbox or path confinement guarantee: relative
paths use the process working directory, intermediate symlinks may be
resolved, and the host determines permissions and external file state.
The first profile rejects filesystems outside its explicit list rather
than attempting unrestricted descriptor reads. The file is not reopened
by the original pathname, so a rename of that path cannot silently
redirect subsequent reads. Device/inode checks are additional defense,
not a promise against adversarial mount namespaces or external fd-table
manipulation. Files may be modified by other actors even after opening;
the capability does not represent an immutable snapshot. The runtime
does not create, truncate, write, rename or delete files; ordinary
filesystem access-time updates remain possible.

## Read and close

`rable_file_read_into(file, buffer, requested) -> i64` requires a live file
token, a live distinct buffer-domain token, and
`requested <= capacity - initialized_len`. The output owner must have
already reserved spare capacity; no allocation or retries occur. A
nonnegative result is the actual count in 0..requested. For positive
request, 0 means EOF; for zero request the runtime returns zero without
a syscall after validating both tokens and capacity. A positive actual
count initializes exactly that many spare bytes and advances the logical
prefix; all existing initialized bytes, other owners, capacity and tokens
are unchanged. Actual short reads are ordinary success. A successful
read advances the kernel file offset by its actual count; on an error
the offset is unspecified by the host. See [read(2)](https://man7.org/linux/man-pages/man2/read.2.html).

Negative read results:

- -2 invalid file token.
- -12 invalid destination buffer token.
- -4 insufficient spare capacity.
- -10 ordinary host read error, leaving the logical initialized prefix
  unchanged. Physical spare bytes are unobservable and not claimed
  unchanged. No retry.
- -11 contradicts the trusted Linux count/errno contract or reports EBADF
  for the exclusively owned live file; admitted lowering
  must abort on this invariant error rather than interpreting it as an
  ordinary host result.

`rable_file_close(file) -> i64` consumes an ordinary live capability
exactly once (token becomes stale). It returns 0 success, -10 ordinary
close error **after consuming the capability**, -2 invalid token. A raw
positive result, EBADF on the exclusively owned live fd, or a negative
result outside Linux's errno range is -11 (protocol violation), not an
ordinary host error. The slot is retired and admitted lowering traps.
Linux releases a valid descriptor on close even when reporting an
ordinary delayed error; retrying risks closing a reused descriptor.
See [close(2)](https://man7.org/linux/man-pages/man2/close.2.html).
No promise of totality, wall time, external file stability or signal
survival is made. A lost process or abnormal kernel contract violation
is outside ordinary modeled returns.

## Optional application pathname predicate

The independent `--cfg rable_buffer_path_valid` option adds the single
`rable_file_path_valid(buffer: u64) -> i64` symbol. It returns 1 for a
nonempty, NUL-free, strict UTF-8 initialized prefix of at most 4095 bytes,
0 for any other live buffer, and -1 for an invalid native token (including
zero or stale tokens). It never resolves a path, accesses a file, allocates,
or modifies an owner. The compiler source empty sentinel is handled before
calling this native helper. The predicate does **not** constrain the raw
file-open primitive, which accepts non-UTF-8 Linux pathnames. Neither result
confers authorization to access a path or proves its existence.

The existing native UTF-8 corpus check now independently validates the
path-only object against the same Python strict Unicode decoder and
NUL/length condition, including both 4095 and 4096 bytes, grown capacity,
uninitialized slack, stale tokens and unchanged peer storage. Exact symbol
sets are checked separately for the original base and UTF-8 objects, the
path-only object and combined UTF-8/path object. Ordinary file-only exports
remain unchanged.
## Native test

```sh
RUSTUP_TOOLCHAIN=1.100.1 bash rable/compiler/rable-runtime/native/check-linux-file-capability.sh
```

The check requires x86-64 Linux, standard procfs, a supported temporary
filesystem, pinned Rust, GNU as/ld/binutils, C compiler for the test
harness, Python 3 and util-linux prlimit, and an unprivileged user.
The harness checks the baseline eight exports, file-only eleven, and
all optional sixteen exports with no unresolved symbols. Actual static
ELFs use only isolated temporary local fixtures: regular files, empty
and malformed paths, a missing path, unreadable file, final symlink,
directory and FIFO. They verify independent offsets on two capabilities
to the same file, partial reads/EOF, exact initialized bytes and
unchanged source/peer owners, capacity bounds, disjoint/stale tokens,
slot exhaustion and reuse of slots with fresh tokens. The host checks
file contents and modes unchanged. A tight descriptor limit forces
failure during reopen, and repeated attempts check both temporary
descriptors have been released. A separate local harness installs a
test-only seccomp filter that returns EIO for read syscalls, verifying
ordinary host read-error preservation of the initialized prefix,
without interfering with the runtime's close operations. A separate pure
Rust unit test enumerates the entire Linux errno range and representative
impossible positive/negative results, checking that a live-file EBADF and
out-of-contract replies cannot be ordinary read/close outcomes. No such test
code is part of the capability object.

These concrete native checks do not prove Linux kernel behavior or
admit source-level file effects. File token typestate, Result handling,
and independent modeled observations remain a separate proof boundary.
