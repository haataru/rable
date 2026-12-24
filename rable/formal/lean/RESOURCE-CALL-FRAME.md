# Abstract resource-call frame model

[ResourceCallFrame.lean](ResourceCallFrame.lean) complements the independent
[byte API relations](COMPOSITIONAL-BYTE-API.md) and
[compositional heap proof design](../../docs/compositional-heap-proof-design.md).
It isolates the identity and authority conditions at an abstract call boundary.

The state is a mathematical partial map from logical identities to payloads
(initialized byte sequence and capacity) and a caller/taken/shared/exclusive
authority tag, with a monotonically increasing first-unused identity. Every
live payload satisfies the bounded proof profile (length ≤ capacity ≤ 64);
every live identity is below the generation marker. Caller visibility is a
projection of the tag, not a second copy of the resource.

The independent Lean theorems establish:

- **Transfer and consumption:** taking preserves the resource entry while
  hiding caller access. The legal take-update-return sequence restores caller
  visibility at precisely the original identity with its final payload,
  leaving every distinct peer and the generation marker unchanged. A
  consuming sequence removes the entry. No subsequent finite legal trace
  can restore a removed identity below the generation marker.
- **Borrowed state:** the legal exclusive-borrow-update-release sequence
  exposes the final payload at the original identity, preserving every
  distinct peer and the generation marker. An unchanged payload produces
  an exact entire-map frame; shared borrow/release restores the entire map.
  Shared authority cannot simultaneously be exclusive authority for the
  same map key.
- **Generation:** mint places an empty resource only at the first-unused
  identity, advances the marker, and preserves every lower entry. Every
  finite legal trace preserves the well-formedness invariant and has a
  monotone generation marker. The first appearance of any initially vacant
  identity in a finite permitted trace must have a creation witness at
  the prior marker. In particular a visible fresh result at or above the
  call-entry marker has such a witness. An old transferred identity cannot
  satisfy the fresh-result inequality; a newly minted returned empty
  resource preserves the existing peers.

The step relation requires the corresponding live authority and a valid
updated payload. The specific reserve, push and read changes are established
in the separate byte API model; arbitrary valid payload replacement here is
not an implementation of those operations. This is intentionally a one-call
abstract map: source binding slots and exact result destinations, alias-set
multiplicity, nested call scheduling, argument checking, owner peak limits,
resource consumption on every terminating source path, and the typed
compiler-to-model correspondence remain obligations of the separate
ResourceProgram checker/proof. The trace theorem is a relation on finite
permitted abstract steps, not a termination theorem.

Run from repository root:

```sh
bash rable/formal/lean/check-resource-call-frame.sh
```

The check requires Lean 4.19.0, warning-as-error, and exactly 33 unique
theorem reports using only the ordinary Lean axioms (no `sorryAx`).
