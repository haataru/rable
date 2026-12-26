# Proof-only bounded stream transition

The `verify-stream-transition` command checks a pure initializer and a pure
step over a bounded Copy record. The original source is resolved through the
ordinary local module loader. The verified compiler-owned projection checks
initial-state closure, the step over its entire admitted input domain, the
post-state invariant and output extent. No native build command, effectful
interpreter or executable admission is provided by this profile.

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
