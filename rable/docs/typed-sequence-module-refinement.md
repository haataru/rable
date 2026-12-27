# Typed sequence module refinement (design)

This design concerns the next private mathematical refinement rung. It does
not admit multi-function typed sequence machine code, execute host processes,
change the existing one-frame native profile, or add source-language loans.

## Source witnesses

The proof-only fixtures in `compiler/rable-logic/tests/fixtures` use the
same flat record `Sample { valid:bool, reading:i16, code:u8 }`. A successful
main allocation stores the literal value `{true,-32768,173}`, whose expected
packed bytes are `[1,0,128,173]` in declaration order. The `expand` helper
takes the owning descriptor and returns precisely that owner, with unchanged
initialized prefix and either the old capacity (denied growth) or capacity 2.
The caller subsequently reads and retires it. The second fixture first obtains
a fresh empty owner from a factory while another owner remains in the caller.

There are two potentially growing reserve operations. The four complete
binary response histories include two with an unused suffix after the first
denial. Expected source exits are 17 on first denial and 173 otherwise.
Successful-first/second-denied and successful-first/second-available have
the same exit but different returned capacities and actual growth events.
A correct result is not established by matching exits alone.

## Proposed exact preparation interface

Preserve the existing sealed `VerifiedSequenceModule` and independently
checked global `ShapeId` catalog. Share the canonical serialization/layout
helper with the prior one-frame preparation, but do not convert the token to
a byte-owner resource proof or reinterpret unrelated proof observations.

A future internal prepared module borrows the exact verified module and
carries one immutable byte-graph frame per original reachable function ID,
with the structurally dead operations also checked. Each frame has its
exact local roles, declaration-order shapes, original entry, original block
indices and operation indices; each source-local Copy cell stores its exact
shape and canonical complete packed value. Owner roles retain shape and a
logical identity. Call and return descriptors must be derived from the exact
source signature and return relation, not from caller-provided metadata.

- A call packet initially supports only a `Take` of one owner, or a zero-arg
  fresh factory. The original source slot is vacant before entering the
  callee. The callee formal has the exact nominal shape; a same-width distinct
  nominal is not interchangeable. The suspended caller is untouched except
  for the taken role. The return destination is a checked vacant role.
- A return packet initially carries one owner. `Fresh` means its identity was
  minted after the callee entered; `TransferParam` means the exact identity
  from that formal's immutable entry snapshot. Every other callee owner is
  retired explicitly. Accepting a result moves one descriptor into the exact
  caller destination; the specification's old snapshot is not a second owner.
- The first fixture uses one fixed returned local per owner-returning function.
  Different return sites with different source locals would require exact
  per-site metadata or verified canonical staging, not selection by width or
  observed handle.
- Scalar Copy parameters/results and unit results can follow once their exact
  typed signatures, packing and independent observations are established.
  Aggregate Copy call ABI, recursion, dynamic indices, pop/replace, retained
  loans and external effects are outside the first rung.

A private pure execution should expose a complete observation or an explicit
failure/incomplete outcome; it should not convert failed observations into
ordinary reserve denials. Correlate source call, enter, operation, return and
resume events by `(function, activation, block, operation)`. Compare all live
roles across both active and suspended frames, including identity, exact
shape, scaled capacity, packed initialized prefix, and owner retirement.
A reserve preserves the initialized prefix when moving storage; denial leaves
the full source state unchanged. Push/read must refer to one complete
canonical element, not allow partial element state to become observable at
a source boundary.

## Validation progression

1. Source proof plus independent ordinary reference on every finite response
   history. Compare the exact proof observation set both ways. A wrong origin,
   shape, incomplete schedule, out-of-bounds read, stale moved-from owner,
   outstanding owner or refuted return must fail.
2. Preparation and independent multi-frame packed-byte evaluator. Compare
   every typed source event with the corresponding packed event and entire
   active/suspended owner snapshot, including consumed/unused responses.
   Exact expected literal bytes are independent of the prepared encoder.
   Retain logical element cap, physical byte cap 64 per owner, four live
   owners, depth at most eight, at most 64 functions, at most three positive
   growth responses and bounded frame/trace work. Use checked expansion:
   sequence costs add, alternatives take maxima, nested calls contribute
   the whole expanded callee including acceptance, markers, and per-byte
   primitive observations. Limit normalized trace work conservatively to
   the existing 4096-event machine observation bound.
3. Only a separate, reviewed private machine-model extension. Reuse actual
   compiled numeric function IDs, exact direct call symbol/site and frame
   geometry, and the generic resource observer's owner uniqueness and
   in-flight ownership accounting. Reuse the typed source-bound markers,
   canonical shape catalog and per-byte group checks. There is no need for a
   new runtime primitive; owner handles remain opaque. One-frame typed and
   existing byte-resource observers retain their existing contract.
4. Only after these independent model gates pass should a separate native
   decision be made. A complete finite decoded observation is not physical
   heap trace equivalence or an independent security audit.

## Borrowing is separate

The current typed sequence source IR has `Copy` and `Take` call arguments;
`LocalKind` distinguishes Copy values and owners. Its immediate Vec builtin
borrows do not create retained cross-function loan roles. The byte-resource
graph's existing shared/exclusive role evidence cannot substitute for a
typed nominal loan proof. A later typed loan design must explicitly bind
shape and owner identity and establish scope, exclusive-vs-shared access,
suspended-owner restrictions, no escaping or returning a loan, and release
at call return. Initially no reborrow/subslice or borrowed aggregate
representation is assumed. The first owner-transfer rung makes no such
claim.
