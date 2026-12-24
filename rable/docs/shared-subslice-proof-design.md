# Proof of call-only shared dynamic subslice reborrows

Design only; no new MIR or source admitted by this document. Extends the
existing [shared slice parameter model](shared-slice-parameters-design.md)
without changing the fixed backing cap, ABI length cap or solver budgets.
This phase is a shared, immutable, call-lifetime view of an existing
shared dynamic slice parameter, not general reference-valued expressions,
mutable reborrows, new lifetime inference or external pointer access.

## Capture and exact projection

For a valid parent slice reference, the symbolic representation is
`Slice(B,s,L)`: fixed typed backing array B of n cells, mathematical start
s and dynamically initialized logical length L. Existing representation
conditions include

```
0 <= s
0 <= L <= MAX_SHARED_SLICE_LEN
s + L <= n <= MAX_CELLS
```

Source reborrowing a proper interval of that parent must evaluate the two
endpoints exactly once in order, capture both values before subsequent
argument effects, prove `0 <= lo <= hi <= L` and compute the checked
u64 length `l = hi-lo`. A malformed raw MIR reference cannot acquire the
parent from a temporary, moved value, old snapshot, uninitialized slot,
mutable slice parameter, or forged scalar/reference annotation.

The typed expression exists only directly in a call actual. If the
representation carries captured start and length (a,l), its independent
definedness proof must check the *current* captured values, not trust
an earlier check ID or merely an in-bounds backing coordinate:

```
0 <= a, 0 <= l
a + l <= L
l <= MAX_SHARED_SLICE_LEN
0 <= s + a <= n
s + a + l <= n
```

All additions are mathematical, with fit established separately by the
finite backing bound. Even the empty endpoint `a=L,l=0` is legal; it
produces a valid view of zero length and no legal element access. Any
nonempty child access must additionally prove its own `0 <= i < l`.
For such an i, the child element is exactly B[s+a+i], equal to the
parent's logical element at a+i. The backing coordinate can be valid
when the relative coordinate is not; the latter can never be omitted.

The new term is `Slice(B,s+a,l)`, with the *same* B, not a fresh backing,
a new length unrelated to the captures, a whole-array view of n elements,
or an independent opaque call result. Repeated forwarding/reborrowing
composes these mathematical offsets, never wraps or treats a child
offset as an absolute array index. Current and old parent terms remain
unchanged. A fresh abstract parent parameter can have an inactive
backing tail (up to the current proof cap); neither parent bounds nor
child bounds expose those inactive cells.

The callee is independently proved for an arbitrary logical shared
slice, which is enough here because allowed references expose only
logical length and active relative element values. Substituting a
caller view with a nonzero backing offset preserves exactly those
observations. Entry and exit contract instances receive the exact same
projected child term for `r` and `old(r)`/old dereference, not independent
fresh array values. Quantified contracts, if otherwise admitted, must
use the same child extent and coordinate rule.

## Lifetime and ownership

The initial source has only an immutable shared slice **parameter** as
parent, not an exclusive parameter or a new general reference local.
The child is a transient shared reservation of the same original
origin. The existing origin/alias checks must classify it as
`(parent LocalId, shared)`, never as a new independent owner. Other
shared borrows or forwarding of the parent may coexist. No write,
exclusive reservation, parent move or conflicting nested argument
effect may overlap that reservation. This deliberately does not infer
disjoint mutable access just because child ranges are disjoint.

The source lowering emits left-to-right endpoint captures into typed
immutable temporaries at the moment the source argument is evaluated.
Reserve the shared origin while later arguments are evaluated. The
child then lasts exactly through the emitted call, including any
nonescaping nested forwarding; on ordinary return its transient
reservation ends and the parent remains live, with identical backing,
offset and length. No pointer is stored into or returned from a scalar,
aggregate, ordinary reference-valued local or proof expression.
Existing checks of all MIR blocks, not just reachable ones, must keep
forged reference nodes outside this direct call position inadmissible.

The proof engine should independently check parent declaration, type,
mutability, parameter membership and coordinate shape. Even if malformed
raw MIR changes a scalar coordinate after an earlier bounds check, its
current meaning at the call is proved afresh. Do not equate an
immutable source capture annotation with proof of initialized values or
an automatically discharged bounds check. The existing proof engine
can read the current captured local terms and enforce the complete
relative and physical interval guards on the new expression.

The call contract effect machinery already havocs only exclusive
origins. A child of a shared parent must never enter exclusive
writeback/havoc. Other disjoint exclusive effects cannot change its
parent's logical contents; their disjointness is enforced at the
caller boundary and preserved by the same-origin rule. Shared parent
cells may be physically aliased with other shared parameters, and
proofs must not depend on a fiction that shared aliases are disjoint.

## Required independent examples

- Read a dynamic subview of a received slice, where parent itself is a
  nonzero window into a fixed owner; verify child length and exact
  projected elements. Compose another shared subview through a helper.
- Empty child at the parent end, including an empty parent; only length
  may be observed. Full child at cap, valid dynamic endpoints at 0 and
  parent len. Signed or ill-typed offsets fail rather than being cast
  implicitly.
- Parent has valid physical backing cells beyond logical len; creating
  child or accessing child beyond *logical* extent fails with a
  replayable counterexample. Reversed dynamic endpoints or arithmetic
  overflow cannot be interpreted as a negative or wrapped extent.
- Distinct source endpoint variables modified while evaluating later
  arguments: child uses left-to-right captured values, while the
  current scalar variables may change. Dynamic later argument reads
  and nested shared calls do not invalidate the parent.
- Callee postcondition uses `old(*r)[i]` and exact length, proving
  the correct parent element, not a shifted, copied or inactive cell.
  A deliberately false projection assertion must be refuted or remain
  Unknown; no proof admission.
- Forged raw MIR child points to a nonparameter, fixed-array
  reference, exclusive dynamic slice, mismatched element kind, wrong
  coordinate type, wrong output reference mutability or ordinary
  reference local; reject even in dead blocks. Forged child outside
  direct call args, including spec, dereference, return, assignment
  and aggregate storage, is forbidden.
- Parent is used after a successful child call, with same length and
  exact initialized elements. Same-parent shared aliases are allowed;
  preserve existing conflict rejection for mixed shared/exclusive
  arguments and escaping returned references.
- Independent interpreter uses the actual active parent vector and
  selects only the checked relative interval, never slicing the
  ambient backing or exposing inactive values. Counterexample replay
  reconstructs the active parent only. Concrete tests do not replace
  proof of the symbolic relation.

If the current bounded arithmetic or symbolic-cell solver cannot prove
the new exact guards or contract, the result must remain Refuted or
Unknown, never admitted by an assumed range or a successful sample.
This proof phase involves no host operations. Future reference and
backend consumers must separately implement the exact same typed
projection and lifetime checks before native admission.
