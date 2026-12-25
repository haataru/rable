# Independent copy-only helper frame mathematics

[CopyHelperFrame.lean](CopyHelperFrame.lean) isolates the abstract
composition boundary described in the
[proof-only helper design](../../docs/owned-sequence-copy-helpers-design.md).
It does not import the source compiler or a proof implementation.

The model is parameterized by exact shape labels and a dependent family of
ordinary copy values. A copy slot contains its declared shape and an optional
value at that very shape; absence is distinct from any initialized value.
An argument is either a complete typed literal or a reference to a caller
copy slot. Ordered capture is separate from the result write. The call-entry
relation requires exact parameter-shape matching, then initializes the
callee's ordered parameter slots from the complete captured values and
starts its remaining typed locals vacant. Source local-number and producer
validation belong to the separate typed checker.

A frame carries a unique activation, copies, immutable captured arguments,
a list of locally owned typed initialized sequences, and an optional
continuation. Each owner has a separate logical identity, exact element
shape, initialized values at that shape, and a capacity with a mathematical
proof of its extent invariant. The pure [generic sequence model](GenericOwnedSequence.lean)
describes the specific initialized operations; the active-owner update here
preserves the same identity and shape and assumes a valid resulting extent.
It is an abstract composition boundary, not a second implementation of
pop, replace or reserve.

The theorems establish these relationships:

- **Capture and typed results.** Missing or uninitialized actuals do not
  produce a copy value. Capture has the exact argument order, count and
  shape list; wrong shapes reject. Literal and sole captured-parameter
  result alternatives determine the exact complete value. Unit and copy
  results cannot exchange missing and present payloads. A permitted result
  and a matching destination can produce the typed write.
- **Call and return.** The callee starts with no owners. Call entry
  retains the entire caller stack unchanged. Return requires an empty
  callee owner list, the saved caller activation and an allowed result.
  An ordinary unit return restores the entire caller unchanged; a copy
  return writes exactly the designated slot, preserves the other slots
  and length, and retains caller owners, captured arguments, activation,
  continuation and all deeper frames. The original captured value is
  independent of a later overwrite of the same caller destination.
- **Nested work and immutability.** An exact suspended stack suffix,
  including all typed copy and owner values, stays unchanged through any
  finite legal trace that remains above that suffix. Captured values and
  continuation metadata at a live activation remain precisely the ones
  held earlier at that activation even when its local copies or resources
  change. A permitted captured-parameter return therefore agrees with
  the original capture across such work.
- **Logical generation.** The activation and owner generation markers
  never decrease. A live identity is unique in its domain and below the
  corresponding first-unused marker; every legal transition preserves
  this invariant. Creation issues exactly the marker, and retirement or
  return cannot issue it again. A removed older identity cannot reappear
  in any later finite legal trace. The first appearance of any initially
  absent live identity has a creation witness at the prior marker.
  Activation and owner IDs are distinct logical domains.

This is a relational model of finite, permitted copy-only calls. Its value
family is assumed to denote ordinary closed copy values, not resources.
It does not model nominal shape catalog construction, scalar computation,
source binding mutability, exact argument-site indices, complete typed
procedure proof obligations, global peak/depth/work budgets, or termination.
Those remain separate obligations; a theorem about this abstract relation
is not evidence that a source program was admitted.

Run from repository root:

```sh
bash rable/formal/lean/check-copy-helper-frame.sh
```

The check requires pinned Lean 4.19.0, warning-as-error, and 51 exact unique
theorem reports using only the ordinary foundational Lean axioms.
