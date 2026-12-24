# Exclusive subslice frame and capture audit

Status: independent design review for the proposed first call-only exclusive
subslice. No mutable subslice feature is admitted by this document or its
data-level theorem. The existing immutable shared subslice and whole-owner
exclusive slice profiles are distinct.

## Geometry and capability are different

The first mutable child should derive from a live exact exclusive dynamic
slice parameter, e.g. a direct actual `helper(&mut (*r)[lo..hi])`. Keep one
exclusive origin for the **whole parent**, not an independent origin for the
child. After evaluating the two range endpoints and checking their relative
extent, the parent is inaccessible from child acquisition through evaluation
of the remaining actuals and the child call. It becomes usable again on
ordinary return. An empty child still reserves this origin; even a
mathematically disjoint same-parent sibling is rejected in this milestone.

Write the parent's logical view as backing B, start a, length L. Capture
s = lo and k = hi-lo as immutable u64 values; check in mathematical integers
that 0 <= s <= L and 0 <= k <= L-s, with the established bound L <= 64.
The child is the same B with start a+s and length k. The correctness of its
relative index does not follow from the physical backing extent.

Endpoint expressions are evaluated left-to-right **before** the new child
reservation. They can call already-admitted helpers, including operations on
the parent if no earlier argument has reserved it. Thus the child's initial
contents must be the current parent after both captures, not the contents
before the first endpoint or the function-entry `old(*r)`. The first
captured coordinate must not be re-evaluated if the second changes some
scalar or element. The parent's descriptor remains immutable.

Once the child has been acquired, no subsequent argument can read, forward,
write or derive another actual through the same suspended parent. This is
whole-origin conservative separation, independent of actual subrange size.
Distinct preexisting exclusive formal origins remain separated by existing
caller checks; no proof of disjoint native address ranges is invented here.
This capability rule, not the data-splice theorem, grants permission.

## Exact frame on ordinary return

Let P be the current active parent sequence at acquisition, k the captured
child length, and Q' an ordinary child post-state of exact same element type
and length k. In the concrete reference, the only parent update is

```text
P' = P[0..s] ++ Q' ++ P[s+k..L]
```

Preserve the parent's original extent L, type and live resource identity.
Check the returned child's type/length, parent mode and the captured interval
against the actual parent before applying the splice. No deferred range
expression or child's modified descriptor is a writeback destination.

Earlier `Frame::apply_writeback` has an `OwnerSlice` case that splices into an
owned array, and a `Forwarded` case that replaces an entire parameter view.
Neither is the new effect: the first requires an owned backing, the second
would replace the parent by a child sequence. A narrow new parent-subrange
writeback record can capture the same checked start and length as the child
argument, then update just that segment of the existing
`Data::SliceReference`. The output snapshot keeps independent old values.
Unlike the existing immutable child, this case returns a writeback plan.

The current logic engine's `havoc_slice` produces a new backing with fresh
values **only inside the given view**, leaving its start and len unchanged.
For an exclusive child this view has geometry (a+s,k), not (a,L). At the
call-effect boundary it is essential to reconstruct the parent's
`Repr::Slice` using the child's updated backing and **the original parent's
start and length**. Installing the whole fresh child term into the parent
slot happens to pass a type equality check but silently loses the parent's
prefix, suffix and logical length. This is an especially important negative
test. Conversely, freshening the entire parent backing erases a true
outside-child frame. Only the child's inside cells may be constrained by
its verified postconditions; an unspecified inside cell remains unknown.

The proof's prior parent term and the child's old entry view are immutable
snapshots. The postcondition sees the new child current term, and callers see
the reconstructed parent current term. Relative indexes, extent checks,
extent equality and the writeback record all refer to the same captured
coordinates. Loop analysis must mark the parent origin among possible
writes. Existing whole-parent havoc can conservatively lose information
across a loop; recovering the outside-child frame there may need an explicit
loop invariant rather than an implicit new theorem.

Only an ordinary successful callee return yields the reference writeback.
A trap or incomplete execution does not constitute a normal parent
post-state, nor does the pure reference copy model imply rollback of
partially performed native effects. No changes to abnormal behavior are
claimed.

## Pure data-level laws and independent tests

A nested data splice must satisfy:

1. Replacement of same-length child data preserves the parent's and backing's
   mathematical lengths, and reading the parent at s+i yields Q'[i] for
   0 <= i < k.
2. Every parent index outside [s,s+k) has exactly its prior value. Empty
   child writeback is identity at every cell, including the end endpoint.
3. Applying a child splice to a parent sequence, then writing the parent
   back into the backing, equals one direct splice into B at a+s. Reading
   that resulting backing through the original parent gives exactly P'.
4. Parent and child old snapshots stay independent of the current values.
   No theorem about data states establishes alias permission or lifetime
   validity by itself.

`rable/formal/lean/ExclusiveSubsliceFrame.lean` checks the generic finite
sequence laws in 1--3, including exact nested writeback composition. The
nine theorems were checked with Lean 4.19.0, warnings as errors, and only
the standard reported axioms propext, Classical.choice and Quot.sound.
Reproduce from the Cargo workspace with the pinned Lean:

~~~sh
lean -DwarningAsError=true formal/lean/ExclusiveSubsliceFrame.lean
~~~

These are mathematical data statements, not parser, solver, lifetime,
compiler or machine correctness proofs.

For the first eventual implementation, independently check these boundaries:

- A parent starting at a nonzero backing offset a, a child with nonzero
  relative start s, and both untouched parent prefix/suffix and backing
  cells outside parent. Test all scalar widths and bool, not only i64.
- Forward a complete parent *after* child return to a length-reading helper.
  It must still report L, recover index 0 and index L-1, and observe only
  the changed segment. A child length equal to k is not enough.
- Nested exclusive calls: a child acquires its own child and returns a
  same-length child post-state. Composition must equal the direct absolute
  splice; source frame checks should distinguish parent relative lengths.
- Endpoint expressions with an admissible earlier/later mutation, checking
  that the child old values reflect the state immediately at acquisition.
  In a separate negative, a later actual attempts access to the already
  suspended parent; this must reject.
- Zero-length parent/child, empty at end, exact cap, reversed interval,
  bad relative interval that still fits physical backing, overflow-sized
  coordinates, invalid parent kind and malformed/dead raw MIR.
- A deliberately weak callee contract should not allow a caller to infer
  unchanged *inside* cells without proof. A false outside-frame claim
  should refute, while the actual outside frame remains exact.

Disjoint sibling reborrows are intentionally separate future work. Their
proof requires interval separation and simultaneous frame composition.
Sequentially installing two child full backings, each generated from the
same old parent, can overwrite the first child's updates with stale cells
from the second. A future union-of-deltas rule must address that before
admitting siblings, even when their intervals are proved disjoint.

No host, filesystem, native execution or implementation changes are part
of this audit.
