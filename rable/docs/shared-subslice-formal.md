# Independent shared subslice composition model

[SharedSubsliceModel.lean](../formal/lean/SharedSubsliceModel.lean)
defines an immutable bounded view over an initialized finite sequence
`Fin n → α`. The element type is polymorphic; the model has no machine
pointer, heap allocation, mutable borrow or host operation. A parent
has a natural absolute start, length, backing extent and logical
length cap 64. The child receives only a relative start and length,
plus the same mathematical backing. Its absolute start is the parent
start plus relative start; no new identity or writable reference is
introduced.

The model is deliberately independent of the Rust compiler. A
`Frame` bundles the parent descriptor, initialized backing and an
unrelated peer. Observations return the same frame unchanged by
definition of the shared-only call relation. The no-writeback theorem
is about that relation, not evidence that native code or a general
reference runtime necessarily implements it. Likewise the interval
proofs do not establish C/Rust or machine pointer validity,
compiler correctness, lifetime escape prevention or host memory
safety. Those require the separately checked typed source/MIR,
contract, interpreter, native and decoded ELF stages from the
[shared subslice proposal](shared-subslice-reborrow-design.md).

The standalone checker verifies 36 named original theorems under
Lean 4.19.0 with warnings as errors and checks each printed axiom
dependency against the permitted Lean core axioms. In particular:

- The subtraction-safe relative test
  `start ≤ parent.len ∧ count ≤ parent.len-start` is exactly equivalent
  to the mathematical relative bound `start+count ≤ parent.len`.
  Ordered, bounded half-open endpoints normalize to that test with
  `count=hi-lo`. Reversed or out-of-parent ranges are rejected; the
  whole backing allocation does not authorize an out-of-parent child.
- A successful child is contained in the same parent's extent and
  inherits its length cap, including exact full child, zero-length
  interval at any valid endpoint, and empty parent rejecting any
  nonzero child. Nested child composition equals a single direct
  projection at the sum of relative offsets.
- Every active child index corresponds to exactly the parent element
  at the relative start plus that index. Nested reads preserve this
  denotation. An out-of-child relative index is rejected even when
  the corresponding physical backing cell exists. Same-parent
  overlapping shared children agree on a common active coordinate.
- For the specified logical limits, the relative natural byte offset
  is at most 512, and an active cell remains within its parent's byte
  extent. With backing at most 256 conceptual 8-byte cells the active
  absolute logical byte index is below 2048. These are arithmetic
  statements about natural offsets, not machine address addition.
- Ordinary observation of a child, including a rejected extent,
  retains parent descriptor, initialized backing and unrelated peer
  exactly. Concrete nonzero nested offsets, relative-vs-physical
  rejection, true one-past empty and maximum-64 cases are checked.

Run the standalone theorem check with the pinned tools. It has no
Cargo build or host fixture dependency:

~~~sh
cd rable
LEAN=/path/to/lean bash formal/lean/check-shared-subslice.sh
~~~

There are no imported project proof modules and no assumed
subslice-specific axioms. Compiler fixtures and independent native
checks should be exercised separately once the narrow shared subslice
profile is admitted; finite fixture agreement is not a theorem about
every compiled program.
