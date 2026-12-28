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
