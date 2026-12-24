# Proposed byte-vector executable profile

The [ByteVec reference](../compiler/rable-semantics/src/byte_vec.rs) wraps
the independent logical memory machine in a smaller, IR-neutral surface
operation evaluator. It does not change parsing, MIR admission, verification,
or native code generation.

The first profile has exactly one owner declaration per evaluator and
at most one live owner. The declaration may be reinitialized after a successful
drop. The byte capacity is bounded by 1 MiB. No copy, move to another slot,
loan escape, arbitrary pointers, aggregate payload, concurrency, or I/O is
provided by this layer.

## Empty sentinel and native resource profile

The native ABI supports at most sixteen live tokens, even if their capacity
is zero. Calling `rable_buffer_new(0)` for the infallible language-level
empty operation would therefore be wrong: its token table can be full or
its token supply exhausted. The proposed representation is a compiler-owned
empty sentinel with no native token. It is not a source integer, and it
cannot be made from an arbitrary byte or numeric operand.

The empty sentinel nevertheless owns a fresh logical allocation identity
in the reference. Its capacity and length are zero. A native adapter must
bypass the ABI for a sentinel's length, lower/equal reserve, full push and
drop. A sentinel read cannot produce a byte. A first successful positive
reserve materializes a token by `new(target)`; a failed `new` leaves the
sentinel and its logical identity unchanged. This means token exhaustion
and slot exhaustion are possible explicit false outcomes of reservation,
not failures of empty creation. Existing positive-capacity buffers use
`grow(token,target)`. No new token is created on growth. The logical ID
and native token are related by a representation invariant, not equality.

This is a proposed adapter contract, not yet an implementation of it.
The ABI never grants proof or access by itself. A future adapter must reject
unexpected ABI results rather than conflate them with valid false results.

## Operation observations

| Operation | Normal observation and state change |
| --- | --- |
| Empty | Fresh logical owner; no native slot required. |
| ReserveTo(n) where n <= capacity | True; no host call and no state change. |
| ReserveTo(n) above capacity limit | False; no host call and no state change. |
| ReserveTo(n) otherwise, host available | True; preserve identity and initialized values, increase capacity to n. |
| ReserveTo(n) otherwise, host denied | False; exact unchanged state. |
| Push(byte) when len < capacity | True; append one byte. |
| Push(byte) when len == capacity | False; exact unchanged state, no allocation. |
| Len | Current initialized length. |
| At(i), i < len | The initialized byte at i. |
| At(i), i >= len | Fault, not a byte. Static admission must prove this cannot occur. |
| Drop when capacity = 0 | Consume the sentinel; no host call. |
| Drop with positive capacity | Consume owner on success; no normal successor on unexpected release failure. |

The raw ABI grow would return an error for decreasing capacity. The wrapper's
reserve-to operation instead guarantees an absolute **minimum** capacity, so
a lower/equal target succeeds without calling raw grow. Neither false outcome
for reserve/push weakens a contract nor replaces proof admission.
Unexpected mapping release failure (during growth or drop) is a fault,
not a recoverable false result. The modeled state at a fault is only the
logical state observed before the aborted operation; the model says nothing
about machine behavior after abort.

Host responses are supplied to this evaluator: available, denied, failed
release, or unknown. Unknown for a required reservation/release stops with
an explicit inconclusive result, never invents success or a false response.
No-op or statically over-limit reserve does not need a host response.
Identity budget exhaustion and execution fuel exhaustion also yield
inconclusive. A trace stops at the first fault or inconclusive result; exact
cleanup is required at normal return.

## Tests

`cargo test --locked -p rable-semantics --test byte_vec_reference`

The tests cover all response choices at lower/equal and over-limit reserves,
denial then retry, success retaining identity and prefix, known full push,
initializedness, wrong or absent owner, duplicate creation, cleanup and
host release outcomes, budget exhaustion and termination. A small exhaustive
walk compares all reachable normal prefixes up to five operations against
an independent scalar one-cell oracle; faults are checked but never treated
as continuing executions. These are isolated reference-evaluation tests.
Existing native ABI correspondence tests still apply to the lower-level
memory store; the sentinel/adapter and source-to-native pipeline need
separate integration checks.
