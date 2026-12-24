# Proposed call-only exclusive subslice reborrow

Status: design only (ordinary pure ownership). The checked shared
subslice profile already lets a function delegate read-only work to a
helper on a window of a received shared slice. Existing mutable slice
parameters can be forwarded whole or mutated directly, but cannot
delegate just a smaller mutable window. The next narrow feature is
one call-scoped exclusive child of an already live exclusive dynamic
slice parameter, with exact restoration of the parent descriptor
and an exact frame outside the child's selected interval.

Do **not** make this profile a general lifetime solver, a source value
for references, simultaneous same-parent disjoint mutable views,
reference-return, heap collection, or arbitrary alias analysis. The
first extension retains whole-origin exclusion; accepting multiple
mutable children merely because their syntax or current constants look
disjoint would be an unsound change to the existing ownership boundary.

## Source and useful collection operation

Proposed local collection helper:

~~~rb
#[verified] #[total]
fn replace_single(r: &mut [u8], value: u8)
requires { (*r).len() == 1 }
ensures { (*r).len() == old(*r).len() }
ensures { (*r)[0] == value }
{
    (*r)[0] = value;
    return;
}

#[verified] #[total]
fn replace_at(r: &mut [u8], i: u64, value: u8)
requires { i < (*r).len() }
ensures { (*r).len() == old(*r).len() }
ensures { (*r)[i] == value }
ensures { forall j:u64 in 0..(*r).len() {
    j == i || (*r)[j] == old(*r)[j]
} }
{
    replace_single(&mut (*r)[i..i+1], value);
    return;
}
~~~

This is a proposed example, not an already admitted program. The
caller proves a positive one-element child, including checked
`i+1` and containment in the actual logical parent, not physical array
capacity. The callee's postcondition controls its one mutable cell;
the parent's other cells are unchanged by the child's exclusive frame.
A general admitted helper may update any or all of its active child
cells, and need not return unit; evaluate its return and writeback
jointly under its exact contract.

The new source form is an immediate complete internal call argument
`helper(&mut (*r)[lo..hi], ...)` where `r: &mut [T]` is an exact,
immutable-binding, live dynamic slice parameter, and the callee expects
the same exclusive dynamic scalar slice type. Bounds are contextual
u64 expressions, evaluated once in source order. No new syntax or
implicit coercion. Reuse the already parsed half-open range expression
and the existing scalar specialization rules. No lexical child
binding (`let child = &mut (*r)[...]`), ordinary assignment, return of
a child, storing in an aggregate, passing to an external/unknown
callee, mutable parameter descriptor reassignment, comparison or cast.
Reject shared parents, shared descendants of exclusive parents
(a separate suspension rule), fixed-array reference parameters,
scalar reference cells, snapshot reference aggregates, field/range
projections of lexical owners, or computed references at this stage.
Existing shared subview and whole mutable forwarding stay unchanged.

This is useful for compositional operations on ordinary initialized
arrays and received mutable views, including bounded buffer updates,
nested window transforms and small collection primitives. It does
not by itself provide borrowing an inline array field inside an owned
record such as a const-generic bounded collection. Field projections
need exact typed place-path/frame rules beyond this milestone.
Specializations resolve scalar T and any const u64 endpoint expressions
before typed lowering; neither a const capacity nor nominal record
layout proves a runtime logical-view bound. Preserve the existing
limits (initialized fixed backing <=256 cells, active dynamic view
<=64, scalar/bool element) and private call word limits. A mutable
subview has the same two-word private reference shape as its parent,
no new exposed representation.

## Lifetime and separation decision

An incoming exclusive parent denotes one live capability with
immutable geometry `(origin, a, n)` over initialized backing B,
`a+n <= |B|`, `n <= 64`. Its current active cells may change under
admitted exclusive operations; its descriptor cannot. Shared parents
remain read only and cannot generate mutable authority. Incoming
different origins are separated when at least one is exclusive by the
existing checked call discipline from a closed entry. Do not treat
two values with equal contents, or two distinct names for the same
parent, as independent storage capabilities.

Evaluate lo then hi exactly once into immutable u64 snapshots **before**
acquiring this child. Earlier enclosing or earlier-argument loan
reservations remain active; fail if an existing reservation already
forbids accessing the parent. Until child acquisition the parent is
still live, so any permitted nested call evaluating endpoints obeys
ordinary exclusive origin and snapshot rules, including a possible
mutation before the child exists. The child's pre-state is the
actual current parent after these endpoint effects, not a stale value
from before evaluating lo. The parent extent is immutable through
such effects. If this ordering cannot be faithfully represented in a
first implementation, reject the unsupported endpoint effect rather
than capturing incorrect state.

Then establish
`0 <= lo <= hi <= n`, `k = hi-lo`, and the ordinary checked u64
arithmetic facts. The child interval is exactly
`[a+lo, a+lo+k)`, within the active parent and physical backing.
An empty child at any valid endpoint, including n, is legal and does
not authorize any cell access.

Immediately reserve the **whole parent origin** in exclusive mode
for the remainder of later argument evaluation and the complete
callee execution. This is the first limited suspension rule:

| While the child reservation exists | Allowed? |
| --- | --- |
| Access or write through original parent, or whole-parent forwarding | No |
| Shared or exclusive second child of the same parent | No, even if extents appear disjoint or empty |
| Later expression that calls another helper using parent | No |
| Earlier by-value scalar already materialized from parent | Yes; earlier immutable snapshot has completed before acquisition |
| Ordinary admitted calls/mutation on independently separated other origins | Yes |
| Descendant of the child in its own callee, via another exclusive subview call | Yes, under the same immediate-parent suspension rule |
| Use of parent after normal completion | Yes; same descriptor, exact recomposed contents |

Apply existing transient reservations to direct parent reads,
writes, forwarding, nested call arguments and endpoint evaluation
in subsequent arguments; the child is not a new independent origin.
Independent raw typed call scanning must also reject two reference
actuals of the same origin when either is exclusive, regardless of
their extents or whether the block is reachable. Both the parent
suspension and child lifetime are bounded by the call; no first-class
capability may escape. Release exactly the reservations introduced
by this call after successful ordinary writeback; enclosing
reservations persist. The callee cannot use its caller's original
parent while holding the selected child.

Examples to distinguish ordering:

- `f((*r)[0], &mut (*r)[lo..hi])`: the earlier scalar read is
  materialized before the child, subject to its own bounds.
- `f(&mut (*r)[lo..hi], (*r)[0])`: reject; original parent is
  suspended during the later argument.
- `pair(&mut (*r)[0..2], &mut (*r)[2..4])`: reject in this profile
  even if both intervals are provably disjoint.
- A shared subview from a separately admitted shared parameter and
  an exclusive child of another parent may coexist under existing
  call-origin separation.

This conservative rule provides usable local composition without
trying dynamic separation of simultaneous sibling loans.

## Explicit typed operation

Prefer a distinct typed full-call-actual expression rather than
overloading the existing shared child or owned-array BorrowSlice:

~~~
ExprKind::BorrowExclusiveSubslice {
    parent: LocalId,
    start: Box<Expr>,
    len: Box<Expr>,
}
~~~

The result type is exact exclusive `Ty::Ref{mutable:true,
inner:Slice(scalar)}`. The parent is an immutable-binding, definitely
initialized parameter of that same *reference* type. The name
`mutable:true` is capability to update referent cells, not permission
to reassign the reference binding. The start/len actuals are the
captured immutable u64 local snapshots (or representable u64 literal
in independently validated raw IR); no arbitrary expressions,
mutable coordinates, integer cast of a reference, or ordinary
unsized value. Enforce exact call-only placement, type and provenance
also for malformed/dead structural input, independently of parser.
Relative extent and definite initialization obligations are established
before admitting the call; raw metadata cannot assert extent safety.

The origin returned to ordinary call and loop mutation analysis
is `parent, exclusive=true`, not a new scalar or owner identity.
Add explicit independent phase gates, a separate serialized semantic
tag/version policy, and update every exhaustive traversal. Until
proof and independent reference composition agree, unsupported
exclusive-subview nodes reject. Do not reinterpret the existing
shared node as mutable based on a mismatched declared type.

## Exact frame and parent restoration

An exclusive child is not simply a forwarded mutable parent. In the
current logical call engine, the entire view of a forwarded reference
can be replaced with its post-view, and an owned-array slice borrow's
mutated backing can be written to its owner local. Neither operation
is directly correct for a child of a reference parameter: **the child
and parent have the same type but different geometry**. Assigning
the child's fresh descriptor into the parent slot would shrink or
shift the parent's visible length and start. Type equality alone
cannot detect that error.

Let the actual parent just before callee preconditions be

~~~
P = Slice(B, start=a, len=n)
C = Slice(B, start=a+lo, len=k)
0 <= lo <= n, 0 <= k <= n-lo
~~~

Both refer to the same initialized B. The child's entry snapshot
contains exactly B[a+lo .. a+lo+k). Establish the callee requires
and their definedness on that exact view. For an admitted ordinary
call, let B' be a fresh symbolic backing such that

~~~
B'[j] = B[j]               if j ∉ [a+lo, a+lo+k)
B'[j] = fresh typed cell    otherwise
C' = Slice(B', start=a+lo, len=k)
P' = Slice(B', start=a,    len=n)
~~~

The callee current slot is C', with child old slot C. Its admitted
ensures constrain fresh active cells and return value; no extra
within-child identity/equality follows from the reference type.
The parent's current caller slot must receive **P'**, with original
a,n and same origin. Preserve parent extent/cap and every backing
cell outside the child, including regions outside the parent.
Preserve unrelated owners/slots and the caller's independent
entry old snapshot. If the callee writes no cells by contract,
within-child preservation is a proved fact; if its contract is
weak, it is not guessed. The empty child has exact identity
writeback on all cells even with a weak callee contract, since
its mutation interval is empty.

The existing bounded `havoc_slice` operation already expresses
unknown current active contents and exact outside-view frame through
interval membership; it can be reused for C' only after
independent child geometry checks. Keep the parent geometry from
the caller's actual pre-call slot, not a recomputed or fresh
descriptor. Build the child post-slot and parent writeback from
the same exact B', so callee ensures and caller reads refer to the
same current cell terms. Use mathematical, nonwrapping membership
and exact element types. A model that separately refreshes the
parent backing after applying callee postconditions would lose or
invent constraints. No post-state writeback on an unsupported or
failed obligation. Unknown remains non-admission.

If the same origin is involved in a loop, include the parent in
the exact mutation-origin set. Conservative loop havoc of the
**whole parent active view** is sound, preserving immutable extent
and physical outside-parent frame; more precise per-iteration
child interval framing requires corresponding proof of the dynamic
range invariants and is not assumed. In particular a stale caller
invariant or equality about mutable child contents must not survive
the call by omission from a mutation set.

Independent pure execution may represent current active parent cells
as a finite sequence of length n. Derive child cells by the exact
relative slice at lo,k; on successful call validate that the
returned child effect has the same type and length k, then set only
that selected segment in the original parent sequence. Keep every
other parent cell, its length and identity exactly. No ordinary
callee-return value can replace the whole parent. Recover the
descriptor/contents together on normal return. Separate caller
entry old(*r) and child entry snapshots; do not mutate saved
entry state during writeback. Reject malformed effect, length
change, stale identity, alias or incomplete extent instead of
clipping, padding or inventing a frame.

## Proof obligations and independent model

The first proof goal is not universal ownership in the language,
but a narrowly scoped extension of the existing bounded logical
reference contract rules:

1. Exact source identity/type and argument capture preserve the
   immediate-parent lifetime. Earlier argument values and enclosing
   reservations survive; after acquisition all same-origin
   accesses/exclusive/shared siblings reject.
2. Prove child interval containment, ordered endpoints, exact
   relative-to-parent index, invariant length/cap and no arithmetic
   wrap. A physical backing index existing is insufficient.
3. Prove well-defined callee requires using exact C and its entry
   geometry. Use only a successfully admitted callee's explicit
   guarantees for current child/result. Keep old child and old
   caller independent.
4. Compose B' into P' without parent geometry change; exact
   outside-child frame, empty interval identity, nested
   composition and absence of unrelated mutation. Verify
   relative index/value agreement between child and recomposed
   parent at lo+i. Do not equate old and current within a child
   when a contract does not establish it.
5. The same parent identity and original extent are restored on
   ordinary return, after successful writeback, with no escaping
   child. No use of parent while suspended.
6. All malformed/unsupported typed origins, contexts, modes,
   alias combinations, extent forms and missing proofs fail
   closed; existing whole-view and shared-only cases retain their
   established semantics.

An independent Lean theorem set can model the active parent as
`Fin n → T`, exact child update as replacement of a sequence of
length k into range [lo,lo+k), and prove length/geometry
preservation, unchanged outside cells, exact readback at lo+i,
identity for empty replacement and composition of nested updates.
The existing independent shared-subview model covers read-only
interval arithmetic, not this mutable writeback. A separate
theorem about pairwise-disjoint segment replacements can be useful
for a future milestone, but must not be used to admit simultaneous
siblings at this stage. These mathematical laws alone do not prove
that a type checker, symbolic engine, evaluator or compiler
implements them.

## Test matrix for the next implementation

| Case | Expected result |
| --- | --- |
| Parent window starts away from zero, child updates interior | Parent same length/start, exact child result, both physical and parent outside-child frame |
| Parent passed to helper again after child call | Whole original parent is available, updated cells visible; first child's authority ended |
| Empty child at either endpoint, weak/no-op contract | Exact identity, no cell access; nonempty callee precondition fails |
| Child covers entire parent; nested child at nonzero offsets | Exact same geometry on restoration, composed offset, nested written cell visible at correct caller position |
| Unproved lo<=hi<=n, hi beyond parent but in backing, max-u64 endpoint | Refutation/Unknown; no clipped or wrapped interval |
| Weak callee contract then caller demands child cell unchanged | Refute unless invariant/ensures actually establish it; outside-child frame still preserved |
| Caller old(*r), distinct child old(*c), earlier mutation while evaluating endpoint | Correct separate entry values and post-state, no stale snapshots |
| Mutable child then later parent read/forward; other shared/exclusive sibling incl empty or disjoint | Source and raw typed call scanner reject |
| Earlier materialized parent scalar then child; child + independent other origin | Valid if exact bounds/types/other contracts hold |
| Wrong mode, shared parent, fixed/scalar-cell source, mutable descriptor, escaped/stored/returned child, forged dead IR | Reject before admission |
| Body/loop mutates child but claims stale parent invariant | Refute; mutation-origin tracking includes parent |
| Const specialization distinct scalar types and capacities | Independently checked concrete shape and current ABI/value caps; no implied runtime bound |
| Explicit false child postcondition or wrong inside-cell index | Reject with concrete active sequence/contract witness |

## Subsequent separation roadmap (not part of this proposal)

After the single-child extension is independently verified,
the next distinct feature for algorithms that exchange or copy
between **two disjoint mutable windows of the same parent** could
be a single-call pair of children, preferably an explicit split
relation (e.g. checked left/right partition) rather than arbitrary
simultaneous aliases. That requires an interval-aware origin model
and a proof that half-open active intervals are disjoint in the
same parent, not just distinct names or pointer comparisons.
Specify separately whether zero-length intervals are accepted as
disjoint (empty does not license a general aliasing loophole).
Bounds and disjointness must refer to the actual evaluated
snapshots; a solver Unknown cannot grant exclusive capabilities.
Existing no-alias rules remain for all other cases.

For such a later paired call, derive both children and old snapshots
from the **same current parent**. Admit both only after the
combined bounds/separation conditions hold and suspend the
parent for the full call. Post-state composition must merge
both independently constrained segment effects into one common
B', framed outside the union, with original parent descriptor.
Do not simulate each sibling as an independent parent copy and
perform sequential stale full-view replacements (would lose the
other sibling's update). A theorem for commutation/union of
disjoint segment replacements plus proof of active-cell constraints
would be prerequisites. Overlap, uncertain interval relation,
unexpected alias and escapes fail closed. No general range loans,
mutable-to-shared freeze, lifetime annotations or reference
returns should be bundled in that step.

Lexical scope blocks for easier release and borrowing exact array
fields inside inline records can be separate follow-on work, with
their own scope/place-frame checks. The current action remains
the single-child proposal; no compiler changes or claimed new
language support accompany this document.
