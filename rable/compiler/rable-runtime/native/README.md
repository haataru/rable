# Linux byte-buffer ABI experiment

This freestanding Rust implementation produces a relocatable x86-64 Linux
object with no unresolved symbols. It can be statically linked by GNU ld,
with the System V integer calling convention used by Cranelift. It is linked
only by the distinct closed byte-buffer CFG admission path. The C header describes the test ABI only;
neither the symbols nor the integer handles are available to Rable source.

The first profile permits at most sixteen live byte buffers and at most
1 MiB logical capacity per buffer (including zero). These are explicit
resource limits, not language limits. There is one runtime instance per
process, and calls must be serialized: no threads or signal handlers may
enter concurrently or reentrantly. The runtime has exclusive control of
its private anonymous read/write Linux mappings. It has no I/O operations.

## ABI and state

All arguments are unsigned 64-bit scalar words. Results are signed 64-bit
words. Each live slot holds a logical token, a private address, the logical
capacity and initialized length. The token is opaque: a client must not
construct or compare tokens arithmetically or treat them as addresses. Only
admitted compiler operations may carry the token of the owning Rable place.
A native token alone is not a proof of ownership or the absence of loans.

| Function (after `rable_buffer_`) | Success result and transition |
| --- | --- |
| `new(capacity)` | Fresh positive token, len = 0 |
| `grow(token, capacity)` | 0; nondecreasing capacity, unchanged token and initialized values |
| `push(token, byte)` | 0; extends initialized prefix by one without allocating |
| `read(token, index)` | Byte in 0..255; requires index < len |
| `write(token, index, byte)` | 0; replaces an initialized byte |
| `len(token)`, `cap(token)` | Current length or logical capacity |
| `release(token)` | 0; consumes token and frees storage |

Errors are negative: `-1` resource limit, `-2` invalid token,
`-3` decreasing capacity, `-4` full buffer, `-5` index outside initialized
prefix, `-6` byte out of range, `-7` allocation denied, `-8` mapping release
failed. Token validity is checked before any buffer-specific operation;
for writes and pushes the byte range is checked before the index or capacity.
Failed allocation, growth, push or write leaves the logical state unchanged.
Same-capacity growth is a no-op. Failed allocation does not consume a token
or a slot. Identifiers start at one and increase (never wrap or reuse);
eventual identifier exhaustion produces a limit error. Empty capacity
uses no address and needs no syscall.

The runtime uses only `mmap` and `munmap`. A successful growth copies
exactly the initialized prefix into a fresh anonymous mapping and releases
the old mapping; additional capacity does not imply initialized bytes.
No address escapes the runtime and no uninitialized byte may be read.
Mapping failure is explicit; Linux overcommit, resource accounting,
hardware faults, process termination are outside the contract. The runtime
relies on Linux accepting release of its own complete, valid private
mapping. An unexpected release error leaves the logical slot intact and
attempts rollback of a newly allocated replacement mapping, but if the OS
also denies rollback the process may retain that mapping until exit. No
claim is made about recovery from an external mutation of private mappings.
Logical quotas do not bound temporary physical allocations during growth.

This code's unsafe boundary is part of the future trusted computing base:
the LP64 syscall ABI, Rust-to-native code emission, pointer provenance of
successful mappings, private nonoverlapping mappings, and exclusive
runtime entry are assumptions. Tests exercise behavior, not a proof of
those assumptions. Before compiler admission the ownership and borrow
checker, proof obligations, independent model and native linker must agree
on these preconditions and all result transitions, including failure.

## Run

From the repository root on x86-64 Linux with the pinned Rust toolchain,
GNU assembler/linker/binutils, and a C compiler for the test harness:

```sh
bash rable/compiler/rable-runtime/native/check-linux-buffer.sh
```

The check compiles the no_std Rust runtime object and requires that it
have no unresolved symbols. An isolated freestanding test harness then
links a static ELF (no dynamic interpreter) and checks zero capacity,
allocation, growth, bytes, bounds, slot exhaustion, release and independent
allocations. A second static ELF runs under a 512 KiB Linux address-space
limit (using util-linux prlimit before exec, without constraining a running
shell), inducing actual kernel allocation denial even though the logical
capacity request is allowed. It checks unchanged state and subsequent
small allocations. The C harness is not part of the runtime object or any
Rable output.

## Cranelift link-path check

The Linux x86-64 code generator's internal test module additionally compiles
the bundled Rust source into an object, checks its exact eight global text
exports and lack of imports, checks a fixed Cranelift caller's imports and
entry, and uses the ordinary static startup/linker with that object appended.
The fixed caller is one host-side code generator test. The normal
source-to-MIR linker supplies no runtime object, and the
freestanding artifact's unresolved-symbol policy has not changed.

Run with Rust 1.100.1 installed (including its x86-64 Linux target) and on
x86-64 Linux with GNU as, ld, and Bash:

```sh
cd rable
RUSTUP_TOOLCHAIN=1.100.1 cargo +1.100.1 test --locked -p rable-codegen buffer_link
```

The check generates native caller code with the System V integer ABI and
runs normal and actual kernel-denied growth with the same observations:
push 203, grow (or receive allocation failure), retain length and byte,
reject an uninitialized read, write and read 255, release and reject the
released token. Each assertion has its own exit code. This is linkage
and behavioral evidence for fixed internal fixtures, not a proof of
arbitrary generated code, heap admission, or a supported public ABI.

The separate closed CFG emitter takes a VerifiedByteBuffer admission token
only. A single owner is carried in internal SSA as a private token; zero
represents an empty owner without allocation. Reserve requests not exceeding
the current capacity are no-ops; the first positive reserve allocates a
mapping, and subsequent successful growth retains the token. Denied growth
retains the owner; full push returns false; empty length is zero. Native
unexpected status or invalid byte reads trap instead of manufacturing an
ordinary result. Drop releases a positive token, or consumes the sentinel.
The emitted caller's imported symbols are exactly the operations needed.
A closed CFG needing no runtime imports links without compiling the runtime.
The emitter returns the full canonical scalar word to the ordinary startup;
a Linux process exit status observes only its low eight bits.

```sh
cd rable
RUSTUP_TOOLCHAIN=1.100.1 cargo +1.100.1 test --locked -p rable-codegen byte_buffer::tests
```

These tests admit the typed CFG with independently checked bounds and allowed
returns before executing the static ELF. This does not constitute a theorem
of arbitrary Cranelift/native refinement. Source syntax and CLI integration
are separate from this emitter.
