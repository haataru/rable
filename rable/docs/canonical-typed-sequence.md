# Canonical typed sequence composition (private structural boundary)

The first typed owner projection uses the same source declaration IDs and
ordinary scalar MIR identity as the canonical byte-resource work. It retains
one parsed source snapshot. Function declaration effects select either a real
`SequenceFunction` or ordinary pure MIR; neither profile is tried as fallback.
An ordinary target is represented in the sequence catalog only by its exact
`u8`/`u64`/`bool` Copy signature, not a synthetic resource frame, fake
postcondition or guessed allocation effect.

This shares the existing typed shape table and structural flow checker:
nominal Copy records/arrays, owner Take and return-origin packets, whole-owner
shared/exclusive loan roles, initialized Copy values, UTF-8 conversion with
exclusive result arms, and explicit cleanup all retain their existing resource
rules. Direct ordinary calls can consume initialized scalar copies and write a
scalar destination; they cannot transfer, lend, suspend or mint an owner. The
ordinary body must come from the same source's pure projection, and every
stored call records the global caller/callee, block and operation identity.
Pure calls cannot target effectful functions. Pure declarations have no
sequence-body or sequence-work entries.

The first fixtures exercise `Vec<Sample<i16,const 2>>` transfer, independent
peer, whole-owner loans over distinct nominal but same-layout records, and
`String` transfer through the existing immediate UTF-8 `Result<String,Vec<u8>>`
conversion. The retained ordinary helpers include actual computation rather
than an opaque result assumption. A false but structurally valid ordinary
contract does not become proved by reconstruction.

This is source and structural admission only, not a checked mixed execution
history. Separate ordinary logical proof, metered execution at actual scalar
arguments, independent typed state/byte replay and exact machine observation
are still necessary. No CLI, native builder or legacy `SequenceModule`
conversion is provided. Arbitrary nested owning aggregates, generic function
bodies, escaping references, callbacks, dynamic IO and general total mixed
cost remain unsupported. The resource-side work/peak/depth data exclude the
ordinary helper bodies.

## Finite semantic composition candidate

The private typed proof seam applies the actual ordinary whole-program
verifier to the canonical pure MIR. The existing typed proof branching engine
then executes every admitted closed-entry resource path. At an ordinary edge,
it reads its own initialized scalar slots, runs the exact verified ordinary
MIR with bounded metered fuel, and binds only the Copy destination. The
separate typed reference interpreter obtains operands from its own source
state and evaluates the retained ordinary MIR independently; neither accepts
an externally supplied callback or resource summary.

Complete growth histories and each strict prefix are compared, including the
proof-relevant resource events (owner calls and returns, loans, growth,
conversion), exact ordinary call sites and scalar values, activation, result
destination, consumed helper fuel, complete typed live descriptor snapshots
at each ordinary boundary, and the next missing reserve owner, success slot,
target and live backing identities. This compares the existing proof event
projection, not all low-level reference operations or native byte layouts.
The complete binary choice tree is bounded to eight replies and 511
histories, with the original typed proof work budget and a separate aggregate
reference fuel cap. Missing/excess replies, failed ordinary verification,
contract violations, unsupported operations, and disagreement produce no
sealed mixed token. Text append is admitted only through the existing typed replay and exact
source-bound independent reference. The missing boundary distinguishes both
text operands and records the full live frame at the checked sum of their
initialized lengths. Completed appends (including denial, no-growth, and
capacity-limit refusal) compare exact pre/post frames and operation success,
retaining source and peer identities, active loans and initialized bytes.
Immediate UTF-8 conversion and String owner transfer remain in scope.

This checkpoint is private logical/model source; it supplies no generated
machine-code admission, generic arbitrary resource theorem, CLI route, or
host execution. The ordinary verifier and typed resource proof are separately
accounted for; agreement of the two typed executions is finite closed-entry
translation evidence, not a universal proof of the compiler.
