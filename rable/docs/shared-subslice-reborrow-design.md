# Proposed call-only shared subslice reborrows

Status: design only (pure reference profile). The existing language has
bounded lexical loans over owned scalar arrays and internal shared/exclusive
array/slice parameters. A helper can forward an entire received slice, but
cannot derive a smaller view of that parameter for another helper. This is
a real compositional limitation for collection operations that should work
on caller-provided windows rather than demand the original owned array.

The next narrow lifetime feature should be a **shared view derived from an
already live shared dynamic slice for one internal call**. It is not
general lifetime polymorphism, a first-class reference, an escaping loan,
an exclusive-to-shared conversion or arbitrary mutable reborrowing.
Instead of extending the ownership algebra, make the first nested lifetime
a monotone shared capability with a checked smaller extent and no writeback.

## Proposed source surface

Existing calls from owned arrays remain:
`first(&data[lo..hi])`. Existing forwarding remains `first(r)) when
`r: &[T]` has the exact expected type. Add only

~~~rb
#[verified]
#[total]
fn first(r: &[u8]) -> u8
requires { 0 < (*r).len() }
ensures { result == (*r)[0] }
{
    return (*r)[0];
}

#[verified]
#[total]
fn first_window(r: &[u8], lo: u64, hi: u64) -> u8
requires { lo < hi && hi <= (*r).len() }
ensures { result == (*r)[lo] }
{
    return first(&(*r)[lo..hi]);
}
~~~

This is a proposed example to be compiled and tested, not a current
admitted program. The existing AST range-index and borrow forms can
represent `&(*r)[lo..hi]`; verify the parser preserves their exact shape.
The new source case is an immediate ordinary internal call argument whose
expected type is shared `&[T]`, with the range base exactly a
dereference of a live shared dynamic slice parameter. No direct source
addresses or source pointer math. No implicit array-to-slice coercion,
`..=`, open endpoints, range values, slice of a temporary, nested
computed reference expression, field projection, or generic procedural
macro. Endpoint values are exact u64 (as with existing captured range
borrows), not implicit signed-to-unsigned casts.

Only source parameters of exact shared dynamic slice type qualify. A
scalar reference may be represented internally by a singleton array;
that representation does not grant source-level array/slice reborrowing.
Likewise, a shared snapshot reference to a record, a fixed array
reference, or exclusive dynamic slice is not the first profile's parent.
A named lexical slice over an owned array can still be passed whole by
the existing mechanism; `&s[lo..hi]` of a lexical slice is a separate
feature. A child cannot be mutable; even a read-only child of an
exclusive parent is deferred because it would need parent suspension and
a more general capability/lifetime rule.

The slice parameter binding is immutable. No new reference value can
be assigned, stored, returned, passed across a function closure, nested
in an aggregate, compared, cast, or made through `let q=&(*r)[...]`.
The child is usable solely by its immediate callee and disappears when
that call returns. Nested functions can derive new shorter views from
their own shared parameters; all such calls still belong to the existing
verified acyclic internal call graph. No recursion, global references,
external ref ABI, heap, raw pointers or concurrency is admitted.

Why this rather than broader extensions:
- Whole-array-to-slice argument coercion is convenient syntax for an
  already expressible operation, but cannot solve the received-window
  problem.
- Plain lexical scope blocks could improve loan release ergonomics
  independently, with no new ABI, but do not enable a callee to decompose
  an incoming view.
- General exclusive reborrows, disjoint mutable subslices, explicit
  lifetime annotations, references in values or reference returns
  require suspended-parent tracking, alias composition and effect
  writeback. They should not be bundled into a read-only subview.

## Lifetime and evaluation invariant

Use the existing call reservation stack and independent call-origin
checks, not a general region solver. Let a shared parent parameter
capability be described abstractly by

```
(parent_id, allocation_origin, B, a, n, shared, live)
```

where B is the initialized backing sequence, a the parent's absolute
start, n its logical length. In the proof domain an externally quantified
helper input uses a fresh bounded logical view; in a closed caller the
actual origin still comes from a stack-owned initialized array. Parent
descriptor and extent are immutable, with

```
0 <= a, 0 <= n <= 64, a+n <= |B|.
```

For a child requested as `[lo..hi]`:

1. Resolve the parent by lexical identity to the exact admitted shared
   dynamic reference parameter, not by comparing source spelling or
   underlying storage values. No copied descriptor is an independently
   authoritative origin. Ordinary incoming mutable parameters are
   separated from all aliasing shared inputs by the existing caller
   origin check; two shared parents may alias without write effects.
2. Evaluate lo then hi in source order, exactly once each, into fresh
   immutable u64 temporaries before the new child's reservation. Endpoint
   expressions may read the parent or call already admitted helpers;
   their effects preserve the parent because it is shared. Transient
   reservations from earlier arguments of enclosing calls remain active.
3. Establish `0 <= lo <= hi <= n`, subtraction fits u64, set
   `k = hi-lo`. This is relative to the parent view, **not** to
   the larger physical backing array. Empty at any valid endpoint,
   including `lo=hi=n`, is legal. No wrapping recovery.
4. Reserve the parent parameter's existing origin LocalId as shared
   across all evaluation of later call arguments and the call itself.
   The child is not a new independent owner. A duplicate shared actual
   of this origin is allowed; any contrary mutable reservation/access is
   rejected. Exact shared forwarding of parent and child in the same call
   is safe. Unrelated admitted mutable operations may proceed on distinct
   origins.
5. The child denotes the same B with absolute start a+lo, length k,
   mode shared. Parent fields and contents are unchanged. No new
   allocation, copy, mutation, move or lifetime escape.
6. On ordinary completion of the call, remove only reservations created
   for that call (retain enclosing reservations). There is no writeback
   of a child or parent descriptor. The caller's pre-state snapshots and
   all other reference effects follow their existing rules. A failed
   check, unsupported shape or incomplete proof never yields a child.
   This design does not extend abnormal execution/cleanup guarantees.

The shared lifetime is transitively nested inside the caller frame;
no callee returns references or stores them in a place. This ensures
every native pointer and abstract view remains backed by live initialized
storage while used. Monotonicity is in capability (shared stays shared)
and extent (child interval is a subset), not a newly invented allocation
identity or a proof that source-level objects can outlive their owners.

## New explicit typed MIR actual

Prefer an unambiguous node rather than broadening the existing
`BorrowSlice { local, start, len }`, which denotes a borrow of an owned
fixed array in all current consumers.

~~~
ExprKind::BorrowSharedSubslice {
    parent: LocalId,
    start: Box<Expr>,
    len: Box<Expr>,
}
~~~

Its exact type is shared `Ty::Ref{mutable:false, inner:Slice(scalar)}`.
Parent must be a live, initialized, immutable parameter LocalId of the
**same** exact type; not an owned array (existing BorrowSlice handles
that), mutable ref, scalar singleton-cell reference, nonparam local,
invalid ID or snapshot record. start/len are relative u64 snapshots,
prefer exact immutable initialized compiler locals or typed literals.
It is allowed only as a complete executable internal call actual, never
a nested expression, ordinary value slot, spec expression or place.
The source lowerer materializes extent checks as ordinary check nodes
before forming the actual. Independently validate the new node even in
dead/raw MIR and replayed artifact input: exact type and origin, parameter
membership, immutable descriptor and allowed operand forms, child length
bound, call-only placement and all call argument alias restrictions.
Shape checking alone is not proof of extent or initialization.

Use the same parameter origin in `reference_origin` (logic, semantics,
backend) as for whole shared forwarding. A shared descendant must not be
mistaken for a new independent array or for an exclusive mutation target.
Neither `writes_in_cycle` nor call-effect forwarding should add a
mutation for this actual; malformed mutable subslice nodes reject before
any effect/havoc model. Other exclusive parameter/owner effects in the
same call remain unchanged.

This is a serialized MIR extension, not just syntax: allocate an
explicit distinct tag in the artifact schema, update encoding/decoding,
all exhaustive traversal/validation, and bump/version the artifact
format (or explicitly decode the prior version only with its original
tag set and full current admission). Never silently reinterpret existing
BorrowSlice or treat an unrecognized new tag as a previous expression.
A decoded program remains data, not a verification token; proof cache
keys must bind exact full concrete MIR and the applicable verification
semantics. No reuse across changed/mutated child extent or origin merely
because the native ABI width matches.

## Proof, reference and backend correspondence

**Verifier.** The current symbolic `Repr::Slice` holds backing, start and
length. Derive a child from the *same* parent backing with
`child.start = parent.start + lo`, `child.len = k`. Preserve the exact
parent pre-state and all immutable extent facts. Add relative definedness
guards using mathematical unsigned values:
`lo <= parent.len` and `k <= parent.len-lo` after ordered start check;
physical containment follows by parent invariant and interval
composition. Independently ensure nonwrapping absolute addition and
backing bound when materializing mathematical coordinates. Child
length <=64 follows from parent cap; verify rather than trust forged
metadata. A child's active index i denotes B[a+lo+i] for 0<=i<k;
inactive backing cells are never authorized by a physical bound alone.
Calls use exact child values for callee requires and old/current ensures.
For example, the caller above must establish first's nonempty
precondition from lo<hi, then use the admitted callee postcondition to
derive result == parent[lo]. A valid child with length zero is legal as
a value but cannot satisfy a callee's positive-length precondition.
Do not invent a relation between snapshot cells or accept solver unknown.
Use replayable linear arithmetic certificates where supported and the
existing ordinary contract machinery for other formulas. False dynamic
bounds should retain concrete input length, lo, hi and active cells in
counterexamples.

**Reference.** Independently evaluate the new call actual once. Require
the exact live shared slice parameter and relative bounds, construct a
logical read-only view of its selected sequence. The current reference
interpreter represents shared views as typed active sequences, so a
denotational selected sequence is acceptable (not a claim of native
copying). Compare parent and child's observed cells, extent, return and
unrelated mutable effects; parent is unchanged. Check before any host
indexing or converting from target-width u64 to host usize. Invalid
raw artifacts, unsigned overflow, parent-kind mismatch/escape and
relative out-of-bounds produce a fault/rejection, not a clipped window
or a valid shorter result.

**Native.** The existing private x86-64 ABI for shared/exclusive slice
parameters is two 64-bit words (ptr,len). Reuse it for the child; no
additional hidden descriptor/owner parameter or aggregate result word
beyond existing rules. Parent must resolve to the already checked
internal stack-backed pointer/length parameter location. Independently
check 0<=lo<=parent.len<=64 and k<=parent.len-lo without adding lo+k
in machine arithmetic before the checks. Then compute
`child.ptr = parent.ptr + lo*8`, child.len=k using the existing canonical
8-byte scalar-cell representation. Bounded offset (<=512 bytes) plus
the admitted parent storage provenance prevents wrap; do not emit a
load at one-past for an empty child, even if parent is also empty.
The base pointer is private, not supplied by arbitrary source integer.
Child reads retain the normal relative index bounds-check rules; a
successful parent proof alone is not a reason to elide them. Preserve
all transient/alias checks in native admission; no emitted pointer
before failed extent guard and no write through a shared descendant.
Compare actual x86-64 ELF, decoded model and independent MIR
observations for nonzero parent start and nested child starts. This is
not an end-to-end verified compiler theorem.

ABI/profile limits remain: scalar/bool element types, initialized fixed
backing <=256 cells, logical dynamic length <=64, 32 flattened words
including any existing hidden aggregate result word, internal acyclic
verified callers, no new externally exposed ref entry. Current
by-value scalar-array argument cap is separately narrower; no bypass
through representation changes. Two-word children count independently
even if they derive from the same origin; zero length does not evade
ABI accounting.

## Generic composition and integration sequence

Resolve all concrete scalar element types, const bounds and declarations
through the existing function monomorphization before creating the typed
node. A const argument can supply lo/hi as a typed u64 expression only
if resolved under the ordinary specialization rules. No const-generic
inference, parameter capture, generic lifetime binder, implicit proof
of hi<=parent.len, or type substitution into an unverified child. A
const capacity bound and runtime view bound are separate constraints;
a phantom capacity cannot authorize a larger slice. Existing const-only
effect-template rejection guards remain authoritative. Coordinate with
[const-generic functions](const-generic-functions-design.md) before
touching parser/mono, and preserve old concrete specializations and
their ABI limits.

Suggested staged implementation:
1. Extend the exact source call lowering and typed MIR representation;
   reject mutable/stored/escaping children and all unsupported uses.
   In shared helper code, factor endpoint capture where it preserves
   order and definition checks; no general borrow/lifetime redesign.
   Add explicit fail-closed consumers and artifact version tests.
2. Logic definition/term/view and call-origin validation, proof of
   relative interval composition; retain exact child/parent value
   relation and checked old snapshots. Independent Lean view law
   tests may show interval composition, index correspondence and
   parent/other-origin framing; they are not proofs of Rust code.
3. Reference execution, native descriptor formation and all artifact
   validation behind the existing checked pure-program admission.
   Compare exact concrete counterexamples and decoded/runtime outputs.
4. Compose a shared collection helper that reads a subwindow from
   caller-supplied slice, with nested forwarding and different
   specialized scalar types. Keep ordinary verified value/borrow
   contracts and negative corpus stable. Follow separate CI/test
   integration after all consumers agree; never advertise this from
   parser/MIR support alone.

## Boundary and negative tests

| Case | Expected property |
| --- | --- |
| Parent owner slice at nonzero start, then nonzero child start | Exact relative-to-absolute composition; independent native/reference selected value and length |
| Several nested shared children, same parent passed twice | Same backing provenance, two-word actuals and unchanged parent; no pointer copying into ordinary value slot |
| Empty child at start/interior/end, empty parent and [0..0] | Legal extent and len=0, no loads; first-like callee rejects nonempty precondition |
| hi exceeds parent but fits physical array, lo>hi, lo/hi maximum u64 | Proof failure/replayed bound witness or independent defensive trap before pointer formation; no wrapping/clamping |
| Endpoint expressions change unrelated mutable scalar/array | Strict left-to-right snapshot order, exact call effects and reservation protection |
| Shared parent plus unrelated exclusive parameter/owner in same call | Only independently admitted mutable effect; shared backing/frame unchanged |
| Existing shared lexical owner and whole-slice forwarding | Old semantics/ABI unchanged |
| Mutable child, shared child of exclusive parent, scalar-cell/fixed-array parameter, shared snapshot record | Rejected by first source/type profile (not inferred from internal layout) |
| Create from temporary, local reference value, move/copy/store/return child, source integer/cast | Rejected source or typed placement |
| Forged parent invalid ID/not parameter/incorrect scalar type/mutable, forged spec/dead nested expression | Independent MIR/artifact/reference/backend validation rejects |
| 32-word exact private call incl hidden aggregate result; one extra shared-subslice argument | Existing exact width boundary enforced; no zero-length exemption |
| False callee contract, unsupported arithmetic or relative bounds proof incomplete | Rejected/Unknown, no artifact execution |
| Const-generic helper specialized at two capacities/element types | Distinct exact instances/proofs, unchanged specialization keys and const-scope rejection |

The first result is modest but useful: a reusable read-only collection
function may pass a checked interval of its caller's borrowed slice to
another helper with no ownership transfer. General lexical lifetime
regions, mutable split views, reference-return and dynamic owned
collections need explicit later designs.
