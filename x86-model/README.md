# x86-model

A bounded interpreter for the x86-64 Linux executables emitted by Rable. Give it
the bytes of a static ELF and an instruction budget. It decodes the reached
instructions with `iced-x86` and steps its own machine state; it does not run
the binary on the host or consult Rable MIR, Cranelift or the proof checker.

## What it observes

The modeled Linux `exit` syscall yields the full 64-bit argument in RDI, the
low eight bits visible to a waiting parent, and the number of instructions
stepped. This distinction matters: returning 42 and returning 298 produce the
same process status, but different full results. Rable compares the observation
with its MIR interpreter during `rable validate`. The conversion from typed
Rable values to ABI words belongs to the compiler, not to this model.

The model runs one representative initial state, with a bounded stack and
file-backed read-only bytes. It handles the scalar instructions exercised by
the compiler (including direct calls, branches, integer arithmetic and
register/stack operations), not the full x86 instruction set. Unsupported
instructions, syscalls, memory accesses, or an exhausted instruction budget
return an error rather than a successful observation. Agreement on one run is
not a proof of compiler correctness. This is not a general-purpose Linux
loader or a sandbox for untrusted binaries.

## Build and use

Run these commands from this directory. The model tests construct their own ELF
fixtures and need no system assembler, linker or solver.

```sh
cargo test --locked
cargo run --locked --example observe -- path/to/rable.elf 100000
```

As a library, call `rable_x86_model::model_linux_elf(&bytes, fuel)`. The
`observe` example prints the observation only after a modeled exit:

```text
exit=42 exit_arg=298 instructions=9
```

The example accepts trusted fixtures up to 16 MiB; the caller sets the
instruction budget. Its process status reports inspection success or failure,
not the modeled program's exit code.

## Experimental byte-buffer runtime profile

The existing `model_linux_elf` API retains its scalar/static profile. A
separate opt-in `model_linux_byte_buffer_elf(bytes, fuel, allow_mmap_at_most)`
models the bounded native byte-buffer fixture. It accepts a static ELF of at
most 16 MiB and fuel of at most 5 million instructions; the aggregate writable
static segments are limited to 64 KiB, initialized from file bytes with a
zero-filled memory tail. A deterministic reserved address arena is kept
separate from all ELF load segments and the stack. It is not host memory.

Only the exact Linux x86-64 anonymous private read/write mmap argument tuple
used by the runtime, whole-mapping munmap with the original requested length,
and exit are modeled. Mapping lengths are restricted to 1 MiB. Requests
larger than `allow_mmap_at_most` (0..=1 MiB) return a modeled ENOMEM. Up to 17
maps may be live (16 runtime slots and one replacement during growth); mapping
attempts are limited to 512 per observation. Exceeding these model bounds is
inconclusive, not simulated allocation denial. Fresh page-aligned model
addresses are never reused; only the requested bytes are accessible, not
Linux's page-rounded tail. Release discards the associated region. Other
syscalls, mapping flags, partial releases, arbitrary execution state,
concurrency, signals, and host hardware events are unsupported.

The opt-in instruction increment is intentionally small: integer INC, SBB,
SETS; self-XORPS to obtain a known zero XMM register; 16-byte MOVUPS store
from a known XMM register into modeled writable memory; and ENDBR64 in the
no-CET/direct-branch profile. It is not general SIMD or CET emulation.
Unspecified data, unsupported instructions and unsupported memory operations
still reject. Linux syscall clobbers are treated conservatively (RCX set to
the next instruction, R11 and arithmetic flags unspecified).

The explicit integration test uses the repository's own trusted freestanding
Rust runtime and C fixture, compiles static ELF binaries locally, and compares
modeled and actual Linux exit with both ordinary allocation and constrained
allocation-denial cases. It requires the pinned Rust compiler, a C compiler,
and binutils. The machine model itself never executes the input binary.

```sh
cargo test --locked --test byte_runtime -- --ignored --nocapture
```

This test is not a source-to-machine proof or general Linux loader. The
ordinary `rable validate` path is not widened by this component. New compiler
emission patterns must be checked explicitly before claiming model support.

The profile additionally supports Cranelift's static runtime import sequence:
64-bit register-indirect CALL requires a fully specified target in the
file-backed executable bytes, and the return address is pushed onto the
modeled stack. It does not support memory-indirect CALL or indirect JMP.
Register-to-register MOV preserves per-bit knowledge, including unknown high
bits following SETcc, rather than inventing a full register value. The
ordinary scalar path remains unchanged.

To inspect the actual compiler-generated `owned-byte-buffer/main.rb` fixture,
build it using the documented command in `rable/examples/owned-byte-buffer/`.
Then, from `x86-model/`, independently observe each modeled allocation policy:

```sh
cargo run --locked --example observe_byte_buffer -- /tmp/rable-byte-example 100000 1048576
cargo run --locked --example observe_byte_buffer -- /tmp/rable-byte-example 100000 0
```

The expected full exit arguments for this fixture are 42 and 0, respectively.
The example performs no host execution. A successful result is a concrete
observation of this profile, not a proof of all Cranelift emissions.

## Experimental one-byte standard I/O profile

`model_linux_stdio_elf(bytes, fuel, StdioPolicy { stdin, stdout,
allow_mmap_at_most })` selects one deterministic environment. `stdin` is
`Stdin::Byte(u8)`, `Stdin::Eof` or `Stdin::Error`. `stdout` is
`Stdout::Success` or `Stdout::Error`. `allow_mmap_at_most` is `None` for
an I/O-only image, rejecting mapping syscalls, or `Some(limit)` to opt in to
the bounded anonymous memory arena above. The scalar and byte-buffer APIs
still reject stdio syscalls.

The supported syscall requests are precisely read(0, scratch, 1) and
write(1, scratch, 1) with a known initialized stack byte at RSP-1 (the
pinned native runtime's red-zone scratch byte). No other file descriptors,
addresses, counts, or repeated read/write operations are accepted. The
modeled successful read replaces that byte and returns one; EOF returns
zero and leaves it unchanged; error returns a representative negative EBADF
and leaves it unchanged. The write reads that initialized byte, returns one
on success or EBADF on error. No bytes leave the model's abstract state.
The model does not read host stdin, write host stdout, or open host files.

An `ElfStdioObservation` records the full `ElfObservation`, optional attempted
read outcome and optional attempted write (byte and response). `stdout_byte()`
projects the output only for a successful write. An unsupported instruction,
request or exhausted budget is an error, never a successful exit observation.
The bounded model says nothing about blocking, signals, partial multi-byte
operations, unrelated OS behavior or the correctness of arbitrary emitted
code. This component does not widen `rable validate` automatically.

For the repository's actual generated one-byte echo example, build the trusted
fixture as described in `rable/examples/stdio-byte/README.md` and run:

```sh
cargo run --locked --example check_stdio_echo -- /tmp/rable-echo-byte
```

This explicit oracle checks all 516 combinations of 258 input choices and two
write policies, including when a write is never attempted, with exact full
exit arguments and output bytes. It does not execute the ELF. On the pinned
Linux x86-64 build the separate native fixture observations agreed for all
516 representative byte/EOF/closed-descriptor policies. That is finite
comparison evidence, not an end-to-end equivalence theorem.

## Experimental bounded stream schedule profile

`model_linux_stream_elf(bytes, fuel, StreamPolicy { reads, max_reads,
allow_mmap_at_most })` observes a deterministic finite sequence of stdin
responses with the existing byte-buffer allocation policy. The borrowed
`reads` sequence consists of `Stdin::Byte`, `Stdin::Eof` or `Stdin::Error`.
A completed read consumes exactly one response and records it in
`ElfStreamObservation.reads`. The response is independently modeled by the
same single-byte syscall semantics as above: actual fd0/count1 and known
initialized stack scratch at RSP-1 are required. No stdout operation or
other I/O request is supported by this stream profile. It never consults a
host descriptor or executes input machine code on the host.

`max_reads` must be at most 64; reaching it before another requested read or
exhausting a shorter supplied schedule is inconclusive, never implicit EOF
or a successful exit. Unused responses after actual exit are not consumed.
The ordinary ELF observation retains the full 64-bit exit argument and
instruction count. Existing one-byte stdio, byte-buffer and scalar APIs are
unchanged. This is a bounded concrete observation policy, not a proof of
arbitrary stream processing or of conditional termination under real I/O.

For the actual compiler-generated canonical bounded stream fixture, build
`rable/examples/bounded-stream/main.rb` using an admitted stream-loop compiler
as described in that example's README. From `x86-model/`, independently check
its decoded response traces with:

```sh
cargo run --locked --example check_bounded_stream -- /tmp/rable-bounded-stream 64
```

This runs allocation denial, every possible first byte, every input length
from zero through the explicit bound with EOF/error, unused later responses,
and a missing-schedule rejection. The argument N must match the admitted
literal bound of the trusted fixture. The checker compares the full ordinary
exit argument and the exact ordered sequence of completed read responses with
an independent concrete stream oracle. It does not execute the ELF on the
host, infer the bound from an arbitrary image, observe its internal buffer
prefix, or prove that native code preserves that prefix for all possible
inputs. The compiler's separate symbolic proof and controlled native tests
remain distinct evidence.

## Experimental bounded bulk stream profile

`model_linux_bulk_stream_elf(bytes, fuel, BulkStreamPolicy { reads, max_bytes,
allow_mmap_at_most })` observes a separate deterministic variable-length
read policy, with the canonical byte/request bound at most 4096. Each
`BulkStdin::Data(&[u8])` contains a positive number of transferred bytes,
no greater than the actual remaining request; EOF and Error transfer zero.
No implicit EOF is supplied when the schedule is exhausted.

Only fd0 reads of exactly `max_bytes - total` (positive) are modeled. The
complete requested extent must be the exact remaining suffix of the same
live N-byte mapping; stack, static segments, address reuse and mismatched
size/offset are rejected. Only the transferred Data bytes are written.
Untransferred suffix, EOF and error leave bytes untouched. Allocation
policy remains separate; no stdout or arbitrary host descriptors are
supported. The model never reads a real fd or executes input binaries.

`ElfBulkStreamObservation` reports the full ordinary ELF exit observation,
exact ordered completed `BulkReadObservation`s (requested, actual, status,
response kind and transferred bytes), and transferred total. Unknown schedule,
malformed data, unsupported memory/syscall, request-bound exhaustion or
fuel exhaustion is an error, never a successful observation. Existing scalar,
byte-buffer, one-byte I/O and counted-read interfaces are unchanged. This
profile checks concrete mapped writes, counts and traces under supplied
responses; it is not an end-to-end equivalence theorem or a general Linux
read/mapping implementation.

The dedicated typed pure byte stdio build additionally observes the
actual decoded call into the compiler-linked `rable_entry_scalar`
function. Its model resolves that exact fixed symbol from the candidate
ELF's bounded symbol metadata, requires one call on each data response
after the read and before the write, compares the full scalar argument
to the observed input byte, and requires zero calls on EOF/error. This
does not extend instruction semantics, host I/O, allocation, or the
stack/instruction budgets. It neither executes a binary on the host nor
trusts an externally supplied entry address.

## Experimental bounded line call observation

`model_linux_pure_line_stdio_elf(bytes, fuel, reads)` is a read-only
concrete observation of the compiler's fixed one-line scalar continuation
fixture. It uses the existing stream instruction and one-byte read model,
with at most 17 completed replies, no mapping and no stdout. The caller
does not supply a helper address, symbol name or machine-state callback.
The model resolves the linked `rable_entry_scalar` symbol itself and
observes its two actual calls after a terminal response, inspection first
and continuation second. Both must return to the modeled caller, and the
full scalar ABI words are recorded (including the status and value of
each return). Additional reads, incomplete response schedules and failed
inspection do not produce successful observations. All existing model
entrypoints retain their previous policies.

This observation does not infer a proof from the ELF or grant executable
admission. The caller must independently compare the exact read sequence,
raw packed words, terminal kind, physical prefix length and returned
result with the source-level bounded-line reference. The parser's overflow
sentinel is not a raw transport length. No host stdin or other host I/O is
performed, and no correctness or liveness claim is made for arbitrary
machine code or OS behavior.

## Experimental bounded line report observation

`model_linux_pure_line_report_elf(bytes, fuel, reads, replies)` is a separate
model-only profile for the compiler's fixed six-word packed report ABI. It
observes selector 0 through 3 in exact order, with inspection followed by
value for each selector. All eight actual calls must return successfully
through the fixed linked scalar definition after the same completed input
line. The model captures all six argument words and both return words on
each call. It rejects reads after the first terminal input response,
additional calls, unsuccessful inspection and a report extent over 16 or
status over 255. No arbitrary helper address or symbol is accepted.

Only after all fields return may the modeled image offer bytes for output;
the next write must offer the exact next active byte of the two returned
packed words. It uses the existing one-byte standard output request and
private scratch convention. There are at most 17 completed reads and 16
completed writes. The output reply schedule specifies `Success`,
`ZeroProgress` or `Error`; the model records each attempted byte and reply,
and positive replies accept exactly one byte. Zero/error stop the report
with its already accepted prefix; further writes are rejected. No output
padding is sent, and a completed empty report requires no writes. Missing
responses and premature successful exits are inconclusive errors. The model
retains exact completed read/write traces, unused schedule counts and the
full decoded exit argument; the original returned compact status remains
separate from that process argument. No status is invented for output
failure.

The caller must independently compare the actual read tuple, all returned
fields, accepted prefix, completion category, and full exit observation
against checked source/pure write reference semantics. The model validates
concrete completed response schedules only: it performs no host writes,
reads, executable generation or admission, and supplies no host progress
or machine-refinement theorem. No new instructions, syscall forms or
allocation capability are introduced; the existing read-only stream and
line profiles remain read-only.
