# Linux single-byte I/O experiment

The separate no_std Rust runtime object defines exactly two compiler-private
System V x86-64 ABI functions. It needs no external symbols and has no
dynamic-loader dependency. These operations are not general file APIs.

| Operation | Ordinary result |
| --- | --- |
| `rable_io_read_byte() -> u64` | 0..255 successful byte, 256 EOF (kernel read returned 0), 257 any other result |
| `rable_io_write_byte(u64) -> i64` | 0 one byte written, -1 otherwise |

The implementation performs Linux read on fd 0 or write on fd 1, each with
count exactly one and a private live stack byte. No input pointer, descriptor,
path, syscall selector, or length is accepted. An out-of-range write byte
returns an error before a syscall. No syscall retries are performed.

The caller must explicitly admit I/O effects. Reads or writes may block,
return errors including EINTR and nonblocking EAGAIN/EWOULDBLOCK, or be
interrupted by process termination. For example, writing a broken pipe can
terminate the process with SIGPIPE under the default signal disposition.
These are not total operations; the statuses describe ordinary returns only.
The kernel's successful count and memory-access contract are trusted.
Device and file state, concurrent processes, signal behavior, and whether
data reaches physical storage are outside the verified contract.

## Native tests

Use pinned Rust 1.100.1 with the x86-64-unknown-linux-gnu target, Linux,
Bash, GNU assembler/linker/binutils, and the usual Linux command utilities.

```sh
RUSTUP_TOOLCHAIN=1.100.1 bash rable/compiler/rable-runtime/native/check-linux-byte-io.sh
cd rable
RUSTUP_TOOLCHAIN=1.100.1 cargo +1.100.1 test --locked -p rable-codegen --lib io_link::
```

The standalone Rust harness constructs a static ELF and checks the exact
runtime exports and absence of undefined symbols. It verifies byte-exact
file and pipe redirection, NUL and 0xff, EOF, closed input/output fds,
an error writing /dev/full, and that rejected wide values produce no output.
No C glue or standard library is linked.

The separate Cranelift fixture uses the ordinary static executable linker
with only the I/O support object appended (no buffer runtime). It verifies
exact caller imports, runtime exports, actual kernel I/O and ordinary exit
status. It is not proof of machine-code refinement and does not by itself
admit any source-language effects. Ordinary pure and existing freestanding object emission do not load this
runtime. The separate closed CFG emitter requires VerifiedByteBuffer and
selects either or both validated runtime objects according to the actual
reachable operations. Status conversion in the caller is explicit: a data
read initializes the caller byte and status zero, EOF or error initializes
the byte to zero and status one or two. An unexpected ABI result traps
rather than inventing an allowed ordinary return. Typed scalar equality
compares canonical ABI words. Native admitted fixtures check both echo and
mixed heap-to-stdout behavior, including closed stdin/stdout and EOF.
