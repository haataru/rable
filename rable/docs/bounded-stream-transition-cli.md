# Bounded stream transition and report build

The `verify-stream-transition` command checks a pure initializer and a pure
step over a bounded Copy record. The original source is resolved through the
ordinary local module loader. The verified compiler-owned projection checks
initial-state closure, the step over its entire admitted input domain, the
post-state invariant and output extent. The verification and interpretation
commands remain proof/reference-only; the separate [bounded executable
build](#bounded-stream-report-executable) requires the additional private ABI
and artifact validation.

A source module declares `stream_init()` and `stream_step(state, lo, hi,
used, kind)`, both explicitly `#[verified] #[total]`. State contains 1–8 flat
scalar Copy fields. The step returns a record with `next` (the same nominal
state type), `report` (an exact record of `lo:u64, hi:u64, used:u64`),
`status:u8`, and `stop:bool`, in that order. The step's state-only requires
clauses form an invariant that initialization must establish and every next
state must preserve. The line domain is checked independently; the caller
cannot provide a different initial state, graph, entry point or abstract
transition result. Status is ordinary u8 application data, including 255.

```sh
rable verify-stream-transition FILE.rb
rable interpret-stream-transition FILE.rb 410a42:eof p1,p1
```

The second command supplies abstract completed read and write replies, not
actual stdin/stdout, and accepts additional read/write schedule pairs in a
single invocation. Every case starts with the actual checked initializer.
The interpreter invokes the checked step for each completed non-empty-EOF
line, then the independent finite reference commits its proposed next state
only after the whole proposed output has been delivered. A write failure or
exhausted schedule preserves the previous committed state; a delivered prefix
remains observable. Empty EOF does not invoke the application transition.
The reference stops after at most 32 line attempts, including terminal error
or incomplete input, with at most 544 completed input responses and 512
completed output responses. Nothing is said about real host progress.

## Supplied schedules

Read syntax remains `HEX:eof|error|none`: exactly paired hexadecimal byte
digits, then the final response (EOF, read error, or none). Bare `:none`
contains no replies. LF is hex byte `0a`; `none` is an exhausted supplied
schedule, never implicit EOF. Each supplied read sequence has at most 2048
data bytes plus the optional terminal response, allowing unused suffixes.

Write syntax is `none` for no replies or a comma-separated sequence of:

- `pN`: a completed progress response of N bytes, with canonical decimal
  N in 0..65535. `p0` and progress beyond the requested suffix are intentionally
  preserved as malformed model observations rather than accepted writes.
- `zero`: a completed zero-progress response, accepting no bytes.
- `error`: a completed write-error response, accepting no bytes.

Each supplied write sequence has at most 2048 replies, and the command accepts
at most 256 schedule pairs. Every grammar error is rejected before the proof or
any modeled observation. Numeric and size bounds limit the observation corpus,
not the verifier's proof obligations. Suffixes are never supplied to source code.

## Diagnostic JSON and exit status

The top-level profile is `bounded-stream-transition-reference-only`, with
`proof_verified:true`, `admitted:false`, `execution_supported:false` and
`transport_verified:false`. The `observations` array has an entry per supplied
schedule pair. Each entry contains the exact typed scalar committed `state`,
`stop` (snake-case terminal reason), `stop_detail` (`null` or the explicit
invalid extent / malformed request and reply sizes), and `status` (`observed`
or `inconclusive`). All completed read/write attempt counts, consumed input
bytes, delivered prefix bytes as lowercase `delivered_hex`, and exact unused
suffixes are present. `unused_reads` contains `bXX` (lowercase hexadecimal),
`eof` and `error`; `unused_writes` contains `pN`, `zero` and `error`.

Each `lines` trace contains `read` (kind or null for incomplete input, lo, hi,
used, attempts, consumed), `proposed` (next state, status, stop, lo, hi, used,
or null), `write` (completion, detail, delivered_hex, exact completed events
with offset/requested_hex/reply/accepted_hex, or null), and `committed`. Only
active output is delivered, and diagnostic/proposed state is not committed
state. All integers are emitted as exact decimal JSON numbers; bools remain
JSON booleans. Consumers should use a lossless parser for full-width u64.

A successfully observed terminal response (including a modeled read error,
zero progress or write error) uses *CLI* exit 0. Exhausted input/output,
malformed write replies or an invalid extent give a full diagnostic JSON
observation marked `inconclusive` and CLI exit 1 if any case is inconclusive.
An actual source/proof/adapter/evaluator failure rejects the invocation with
exit 1 and no partial JSON output. These are command statuses, never the
application's host-process exit code. The only stdout operation is the tool's
diagnostic JSON: no source program reads actual stdin or writes a host stream.

## Bounded stream report executable

`build-stream-report` is the Linux x86-64-only build command for an exact
proved stream initializer and step. It consumes their sealed pure proof
and checked private by-value ABI; source cannot name the private adapter,
substitute an entry function, supply initial state words, or request arbitrary
I/O. No ordinary `build` or freestanding command falls back to this profile.

The linked compiler-owned loop reads one LF-framed line at a time from
fixed stdin (fd 0), storing at most 16 bytes and making at most 17 completed
read attempts per line. It invokes the actual checked step for a completed
non-empty-EOF event, writes at most 16 bytes of the proposed packed report
to fixed stdout (fd 1), and commits the proposed state only after the whole
report is delivered. A failed write does not commit state; already delivered
bytes remain observable. Empty EOF does not invoke the step. The process
stops after at most 32 line attempts (544 completed reads and 512 completed
writes). The bounded count is not a host-progress or wall-clock guarantee.
An application-defined `stop` may terminate earlier. Partial EOF, overflow
and read error can produce one final diagnostic according to the source step.

The process exit codes describe the actual loop stop cause:

| Code | Stop |
| --- | --- |
| 0 | Empty EOF (including EOF after earlier committed lines) |
| 1 | Partial EOF |
| 2 | Overflow |
| 3 | Read error |
| 4 | Application stop |
| 5 | Line attempt limit |
| 6 | Completed failed write |

Source `status` remains ordinary internal application u8 data, including
255, and is **not** returned as a process exit code. The source chooses report
bytes and whether to stop, and source status is checked in the exact model
comparison. This differs from the one-line `build-line-report` status
convention. It does not expose a source pointer, mutable foreign state, file
handle, arbitrary descriptor, or network/other operating-system effect.

The build checks the proof-derived descriptor and compiler-owned linked
image, validates the exact bytes with the independent decoded model and
actual checked source reference over bounded supplied schedules, and then
runs a bounded selection of controlled native observations. Non-reproducible
host interruption prefixes, model incompleteness and unsampled completed
model cases are not claimed as actual host execution. Counts depend on the
source and are reported separately for decoded completions, modeled failures
and incomplete schedules, controlled native completions and initial
read/write failures, and completed model-only cases. A mismatch or incomplete
proof rejects the artifact without publication. Only the exact validated
candidate is published atomically without replacing an existing destination.
The resulting process does not use a C/Python application adapter or require
the compiler/solver at runtime. These are finite correspondence checks and
source-contract proofs, not a universal machine-code theorem, host liveness
guarantee, or security audit.

```sh
rable build-stream-report library/temperature_stream_profile_example.rb -o /tmp/temperature-stream
printf '91\n92\n' | /tmp/temperature-stream
# The actual source reports the cross-line alarm and then stops at EOF.
# stdout: no new alarm LF, open above 0 LF; process stop 0.
```

This builds once and reuses the same binary for different inputs. The pure
`verify-stream-transition` and `interpret-stream-transition` commands retain
their original proof-only semantics, JSON statuses and exact supplied
schedule behavior; they never execute the linked program.
