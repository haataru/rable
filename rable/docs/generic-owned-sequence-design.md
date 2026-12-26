# Typed owned sequences of closed values

Status: design proposal, documentation only. The existing compositional
`ResourceProgram` admits a bounded abstract `Vec<u8>` proof profile.
The pure profile now also has closed fixed-value records, scalar/record
arrays, scoped lexical loans and ghost structural equality of admitted
record values. A generic owned sequence should combine these two
independent disciplines, not silently convert pure values into owners
or treat an owning sequence as a copyable collection.

## One element domain, two distinct kinds of value

The first target is a homogeneous `Vec<T>` whose concrete element
type T is an exact, closed, initialized **copy-valued** pure type:

* fixed-width integer (signed or unsigned) and bool;
* bounded nominal record recursively containing the already admitted
  initialized scalar, record and fixed one-dimensional array shapes;
* bounded one-dimensional arrays of admitted scalar/record elements.

Reuse checked concrete type/layout descriptions and nominal identity
rules, but interpret them as a logical ordered tree of typed values,
not a storage layout theorem. Restrict aggregate element size to at
most 32 scalar leaves and the existing record/depth/field/array shape
limits. A malformed nominal, recursive by-value shape or unsupported
child is rejected even under a zero-length array or empty sequence.
Exclude unit, sums/enums, nested dynamic owner elements, references,
slice elements, arbitrary trait/destructor semantics and partially
initialized values in this first profile. Zero-leaf empty records and
zero-length supported arrays may be admitted if their exact shape is
validated; they still have a logical element identity as a value of T
and a distinct sequence position. They are not fabricated sentinel
values. Their capacity and work must remain bounded.

Two separate judgments are essential:

* A value of T is an initialized logical value of the exact type. It
  can be copied into an element, loaded as a copy, passed by value
  and returned by value. Copies cannot grant a borrow or own another
  resource; a later assignment to the copied value does not mutate
  the sequence.
* A value of `Vec<T>` is one unique logical owner of a sequence of
  those T values. Its owning place can move or retire once; it is
  never a T value, ordinary scalar, record field, array element or
  copy operand. Equal element contents and capacity do not imply
  equal owner identity.

Element types are resolved and held in a canonical concrete type
table. Use exact structural type + nominal identity (including
specialization), never a name string, width/cell-count equality or
unchecked index alone. Validate the entire element tree and all
referenced type IDs in the actual graph. Built-in Vec is reserved in
the resource namespace; a conflicting user-defined nominal must not
silently obtain resource meaning. Initially allow concrete T shapes
(e.g. Vec<u16>, Vec<Record>) in ordinary functions. User generic
resource helpers and inference of ownership bounds through type
parameters are a subsequent monomorphization milestone, not an
assumption that a pure generic substitution handles new owner roles.

## Exact logical collection state

For each live logical identity i, maintain

```
H[i] = (element_type: T, capacity: C, initialized: P : List(Value(T)))
0 <= |P| <= C <= cap_bound(T)
```

All P elements are fully initialized and exact T, with no representation
for observable spare elements. Capacity and index count **elements**,
not logical leaves or bytes. The identity carries immutable T across its
lifetime. No retyping a Vec even if element shapes coincide. A fresh
empty Vec has distinct identity, capacity zero and P=[] independently
of T.

Retain the current four-live-owner global bound and acyclic call/body
profile. Define the first proof-domain budget, for a validated shape,

```
cost(T) = max(1, number_of_scalar_leaves(T))
cap_bound(T) = min(64, floor(64 / cost(T)))
```

Thus Vec<u8> retains cap 64 exactly, a two-scalar record admits at
most 32 elements and a 32-leaf aggregate admits at most 2. Logical
capacity times cost is <=64 per owner and <=256 across all four live
owners, including retained caller frames. This is a conservative
initial proof-domain bound, **not an allocation policy**. A request
outside it is not an ordinary denial edge. The number of shape nodes,
nested depth, cloned snapshot terms, active value locals and proof
work also need independent checked budgets; zero-leaf shapes cannot
bypass them. Do not equate flattened logical leaf counts with a
physical size or performance claim.

The primitive ordinary relations preserve existing Vec<u8> behavior:

| Operation | Exact typed relation |
| --- | --- |
| Empty(T) | Fresh sole owner of T, C=0, P=[] |
| ReserveTo(v,target) | Prove target <= cap_bound(T). For target<=C, true unchanged and no response consumed. Otherwise available response sets C'=target; denied response false with full prior C/P/identity unchanged. Both preserve all initialized elements. |
| Push(v,x:T) | If len(P)<C, true with P'=P++[copy(x)]; otherwise false unchanged. No implicit reserve. |
| Len(v) | Return len(P) as u64. No spare-cell observation. |
| At(v,i) | Requires i<len(P); return a fully initialized value copy of exactly P[i]:T. |
| Move | Source becomes unavailable; vacant destination receives same typed identity and exact state. |
| Drop | Retire this unique identity once, no outstanding loans. No element-specific effects because T is copy-valued and has no destructor. |

For a useful follow-up, Replace(v,i,x:T) would require initialized
index and replace exactly that element, preserving peers, geometry
and identity; no per-leaf partial initialization. TryPop would
return the original last T and shorten P by one without shrinking
capacity, or explicit empty outcome unchanged. Do not admit it by
writing a dummy/default value for an empty sequence. It needs a
checked value-Option<T> result or typed conditional edge/definite
initialization rule of its own. No arbitrary partial moves from P.

## Typed resource graph and value-copy sublanguage

Extend the typed ownership roles, not the existing pure ABI or its
copying assignments. Illustrative canonical slots:

```
Copy(T) | Owner(T) | Shared(T) | Exclusive(T)
```

Ordinary parameters and results carry concrete T; owner return
provenance remains Fresh or TransferParam of an exact typed Take
formal. A scalar/status is just an admitted Copy type, not an owner.
The entry remains closed with ordinary scalar or unit result.
Support Copy(T) function actuals/results with the same full-shape
checks as element operands. Initially keep explicit local types and
the existing nonrecursive acyclic CFG and explicit effects [Alloc]
profile. The effect marks its abstract resource footprint, not a
claim that every call allocates.

Existing byte-only Operand cannot represent arbitrary T merely by
declaring an integer wider or packing several fields. Add a bounded
closed copy-value operand/expression representation for exact local
value, typed literal/record/array construction and selected admitted
field/index projections. Validate definite initialization recursively.
Evaluate complete aggregate RHS before a primitive/copy assignment,
with checked scalar arithmetic and checked indices. Reuse typed pure
value laws, not arbitrary pure MIR terms containing reference
descriptors, embedded calls or logical snapshots. In the first slice,
materialize any supported expression into a typed copy local before
passing/pushing it. No nested effectful resource expression or
implicit owner-to-value conversion.

Maintain real typed owner instructions and actual call bindings in
the resource graph. Every Create carries or derives validated T from
its exact destination role. Reserve/Len preserve T; Push's operand
and At's destination must match that exact T. Transfer source and
destination must have identical T, not merely identical leaf cost.
Call actual/formal mode and T must match, result destination must be
vacant for owner return, and return provenance must match actual
typed moved input or dynamically fresh identity. Distinct resource
shapes may coexist in one graph; identity and peak checking are still
global. Preserve typed checks on unreachable graph components, and
existing exact ownership-origin join and definite-initialization rules.

One useful motivating example (proposed source, not implemented):

~~~rb
struct Sample { tick:u64, reading:i32 }

#[verified]
fn append(v:&mut Vec<Sample>, item:Sample)->bool effects [Alloc]
ensures { result == (proof_len(old(v)) < proof_cap(old(v))) }
ensures { proof_cap(v) == proof_cap(old(v)) }
ensures { (result && proof_len(v)==proof_len(old(v))+1) ||
          (!result && proof_len(v)==proof_len(old(v))) }
ensures { forall i:u64 in 0..proof_len(old(v)) {
    proof_at(v,i)==proof_at(old(v),i)
} }
ensures { !result || proof_at(v,proof_len(old(v)))==item }
{
    return vec_try_push(v,item);
}
~~~

A client could create a Vec<Sample>, reserve a bounded number of
elements, append a complete initialized sample, inspect a copied
sample's fields, transfer the Vec via an ordinary helper and explicitly
drop it. Changing a copied Sample must not mutate the sequence.
An empty/no-space failure preserves the whole previous prefix.
A record of identical layout but different nominal type cannot be
substituted for Sample.

## Ownership and scoped reference composition

The existing resource discipline is the baseline. Each live identity
has exactly one owning place or return packet; a borrowed formal
refers to that same identity with nonowning capability. Call-only
whole-owner shared/exclusive references are the first profile:
shared aliases of the same origin can coexist read-only; any exclusive
or Take actual conflicts with another same-origin actual even if
sequence length/capacity is zero. A mutable borrowed formal may
reserve/push/read the owner's sequence but cannot replace its owner
identity, change T, move it, drop it or return the loan. Callee
returns restore the caller's authority with the exact same typed
descriptor and current sequence. Ordinary peer frames and immutable
entry snapshots remain separate. Nested forwarding of borrowed formals
remains rejected until an independent suspension/restoration rule
is implemented. No element references or borrowed owner result.

Standalone lexical blocks in pure fixed-value code already delimit
nonescaping borrows. A subsequent resource-specific scope stage can
introduce a local whole-owner loan:

~~~rb
{
    let r = &mut samples;
    // admitted primitives through r, no moving or dropping samples
}
// samples available again, with its current typed prefix
~~~

This is a proposal, not current resource source support. A loan must
be an explicit checked capability associated with its origin, mode
and lifetime, not a stored copy of an owner. Derive acquire/release
events from the actual typed graph if scope lowering is added:
same-origin shared aliases, whole-origin exclusive suspension,
scope-local immutable loan binding, no hidden drop of an owner.
Release exactly loans of each exited scope, including early ordinary
return/control transfer. Views cannot escape into a surrounding
slot, record/sequence element, result or longer scope. A hidden outer
loan remains live under shadowing; release only its proper scope.
Every block-local owner must be explicitly moved/dropped/returned
before its scope ends. Branch joins merge definite copy
initialization by intersection and require identical survivor owner
origins, T and loan reservations (or reject conservatively).
General loops and flow-dependent/nonlexical lifetime shortening are
not admitted by this design. Do not infer the resource block rules
from the pure fixed-value block's absence of runtime cleanup.

## Contract and reference correspondence

Ghost snapshots `old(v)` consist of mathematical T/C/P and origin
relations, not live loans. `proof_len` and `proof_cap` are elements;
`proof_at` returns the complete typed T logical value under an
initialized bound. Same-origin borrowed current/old snapshots stay
coherent at call substitution; independently quantified shared inputs
may conservatively overapproximate allowed alias correlations without
asserting distinct identities. Owner-return provenance remains a
separate checked signature fact; payload equality never demonstrates
Fresh or TransferParam.

Exact T equality of initialized copied values is recursive leaf,
record and array equality with validated nominal/extent checks.
Reuse the existing ghost record/record-array equality laws where
admitted; standalone scalar-array element equality, if added, needs
an explicit typed ghost rule and independent equality tests. No new
executable aggregate equality or equality on owners/references.
Quantifier endpoints are mathematical element ranges within the
proof-domain cap; every projected element and nested field/index must
be defined. Preserve prior prefix with equality over each initialized
position, never over arbitrary spare values or physical identifiers.
For symbolic state, each possible element is a full typed symbolic
value; update exactly one complete position conditionally and preserve
all other initialized positions. Fresh unknown poststate from a weak
exclusive contract remains constrained only by its proved frame/type/
length/capacity properties, not guessed old content.

Build an independent logical homogeneous sequence model with exact
typed value construction/copy, identity-aware store, scoped capability
map, ordinary explicit responses and checked cleanup. Compare the
canonical lowered role plan to independent source graph observations
on all supplied relevant response schedules: complete typed element
values, capacity/length, identity relations, untouched peers and
normal ordinary result. Never use proof summaries as the executable
reference. Prove independent abstract laws for exact typed prefix
append/selection, reserve frame, move/retirement identity,
same-origin shared alias observation and copied-value separation.
Those mathematical laws are not proof that all compiler consumers
implement them.

## Order of implementation and acceptance

1. Shared validated closed element descriptor and typed resource slots/
   operations, structural profile gate; preserve old byte-only tests
   and fail closed on unimplemented consumer types.
2. Typed copy-value source/graph lowering and exact ghost value
   projection/equality. Verify concrete scalar shapes first, then
   bounded aggregate T. No broad inter-profile call adapter yet.
3. Independent symbolic proof and concrete reference with explicit
   proof-domain budgets and role-plan correspondence. Bind the exact
   graph, including element table, contracts, origin/shape and resource
   bounds, to the verified token. Unknown or invalid shape is
   non-admission. Keep the existing named byte profile distinct until
   equivalence has been tested on its full supported subset.
4. Compose lexical local loans and block-exit checks only as a separate
   source/typed transition milestone after direct call-only roles.
   Generic resource function specialization, owning sums, nested
   owners, variable loops and broader collections remain independent
   projects.

| Acceptance case | Required result |
| --- | --- |
| Vec<u8> baseline and Vec<i32> | Exact sign/width, same existing u8 relation and cap |
| Two nominal records with equal shape | Cross-type push/move/call/return rejected |
| Record/array nested copied element, empty shape | Exact initialized value/nominal/extent; bounded cost and metadata checked |
| Grow denied/succeeds, no-op lower/equal/full push | Exact capacity and full copied prefix, unchanged on denial |
| Read copied element then mutate local copy | Original element unchanged; no alias |
| Four mixed typed owners across suspended caller frames | Exact global count and typed stored-cell budget; fifth rejected |
| Shared alias pair plus distinct mutable peer | Coherent same-origin read; exact peer frame on return |
| Take/return same or freshly created typed owner | Correct identity, T unchanged, source unavailable |
| Malformed dead operation or uninitialized aggregate | Reject before plan/proof admission |
| Capacity beyond type-specific cap, even empty element type | Non-admission, not ordinary allocation denial |
| Wrong current/old element index, false aggregate frame | Proof not accepted; independent concrete check of actual supported counterexample |
| Scoped owner loan follow-up: shadow/early exit/owner leak | Explicit loan lifetime and cleanup; no hidden release or escaping authority |

Nothing in this note changes native execution, external operations,
unsafe features or the current claims of the byte-only implementation.

## Checked byte representation milestone

The closed one-frame sequence proof now also has a mathematical packed
byte graph for nonempty scalar and flat scalar-field record elements, with
an ordinary `u8` result. Its exact source-bound plan preserves nominal
types, checked little-endian extents, initialized prefixes and explicit
owner transfers. Independent typed-source and byte-model observations are
compared at operation and return sites; branch/goto choices are reflected
in the resulting site sequence. A missing growth response is incomplete,
and a byte-work `Limit` is non-admission, not a certified completed-event
prefix or an ordinary program result. This finite correspondence check is
not a native runtime refinement, executable admission or host allocation
guarantee; the broader ownership and layout proposals above remain staged.

## Private closed Sample machine observation

One exact checked `Vec<Sample>` fixture (a flat 12-byte record containing a
`u64`, `i16`, `bool` and `u8`) and a distinct `Vec<u16>` peer now have a
test-only compiled Linux x86-64 image. It uses the existing opaque byte
runtime without a packed native typed load, with a 64-byte per-owner machine
profile, explicit complete-element append/read checks and source-site
completion markers bound to the actual compiled caller frame. The independent
decoder compares the complete active prefixes, owner identities, typed Copy
cells and grouped byte-runtime effects against the typed source and byte
references for all eight allocation schedules, plus an early-denial prefix.
Missing responses, changed markers and another source graph are rejected.

The separate Linux regression runs the exact retained image only after its
complete model gate, using private descriptors and child-only allocation
limits. It requires a normal return of 42 and an actual first allocation
denial returning 20; it records other valid observed outcomes separately.
This is a finite controlled regression, not observation of every native heap
byte, a guarantee of any particular allocation schedule, a general native
`Vec<T>` build route or a backend correctness theorem. The public sequence
verification commands remain proof-only.
