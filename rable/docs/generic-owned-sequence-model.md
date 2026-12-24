# Proposed generic owned initialized sequence

Design and pure data model only. The target is a compositional
`Vec<T>` abstraction, not another byte-specialized interface and not an
implementation of allocation or storage. The existing byte-owner
proof/reference routes remain unchanged. No source, MIR, host, native,
allocator or executable admission follows from this proposal.

## Element and owner state

For each admitted **closed, initialized, ordinary copy-valued** type T,
interpret a live owner as

~~~
(id, T, C, P)
~~~

where id is an opaque unique logical owner identity, C is conceptual
capacity in *elements*, and P is the exact ordered initialized prefix of
complete T values, with 0 <= len(P) <= C. In a typed mathematical model
P : List (Value(T)); no tag or layout erasure is required to represent
a homogeneous sequence. Indexing uses positions in P, never positions
up to C.

The first candidate T domain is the already admitted fixed scalar and
closed nominal/fixed aggregate value domain with bounded exact layouts.
Preserve scalar kind, nominal definition and concrete specialization,
ordered field shape, and exact fixed array extents of every element.
A whole nested record is one conceptual sequence element, even if its
logical value has several scalar leaves. Do not equate different shapes
with equal flattened width. A copied element is a complete ordinary
value snapshot, not another owning sequence or a loan. Recursive
nominal layouts, arbitrary new layouts, resource/borrow-bearing
elements, references, dynamic slices, owning sums, user destructors and
partial element moves are deferred. The ghost-only
[recursive typed equality relation](pure-aggregate-equality-audit.md)
can express exact data preservation without changing ordinary runtime
equality or the element type system.

The owner identity and element T do not change under growth, push,
pop, replacement or transfer. A move consumes the sole source binding
and makes the same resource available at a checked vacant same-T
destination. Equal initialized payloads do not imply equal owners.
Creating an empty owner mints a fresh logical identity even if its
prefix/capacity is zero. Retiring it invalidates that identity; reuse
of a variable or allocation site cannot resurrect it. At a call,
shared/exclusive formals are scoped permissions to the same identity.
They do not copy element sequences or create a second owner. This
design continues the direct whole-owner call-only permission profile;
borrow forwarding, element references, simultaneous exclusive loans
and general lexical lifetime expansion require separate rules.

## Pure primitive relations

Use exact initialized values and a finite supplied choice of abstract
growth response. Operations below describe their ordinary logical
outcomes and do not expose a physical allocator or backing store.

| Operation | Exact result and ordinary state transition |
| --- | --- |
| Empty | Fresh sole owner, same fixed T, C=0, P=[]. |
| ReserveTo(target), target<=C | True, same C/P/id/T, no growth response consumed. |
| ReserveTo(target), target>C and admitted request, response Available | True, C'=target, exact P/id/T unchanged, consume one response. |
| ReserveTo(target), target>C and admitted request, response Denied | False, exact previous owner state, consume one response. |
| Push(x:T), len(P)<C | True, P'=P++[x], same C/id/T. No implicit growth. |
| Push(x:T), len(P)=C | False, exact previous state. No growth response. |
| Pop, P=A++[x] | Return Some(x), P'=A, C/id/T unchanged. |
| Pop, P=[] | Return None, exact prior state including capacity/identity. |
| Len | Exact len(P), no owner change. |
| Read(i), i<len(P) | Copy exact P[i]:T; entire owner unchanged. |
| Replace(i,x:T), i<len(P) | Same id/T/C/length; P'[i]=x, all other initialized values exact. |
| Read/Replace(i), i>=len(P) | No initialized element exists there. A proof-required operation rejects/incomplete; an explicitly designed fallible API may return None/false without state change. Never fabricate a value. |
| Move | Source becomes vacant; destination obtains the actual same identity/T/C/P; no extra owner or copied capability. |
| Drop | Explicitly consume sole unloaned owner, retire its identity. |

The choice of T is part of each operation's typing obligation. For
example, a record replacement cannot accept another nominal record
with the same number of scalar leaves. The logical model does not
rewrite invalid out-of-type values into valid elements. Growth
preserves the *whole* initialized sequence, not merely its length;
partial growth or partial element publication is outside these
ordinary transitions. A failed operation does not roll back prior
successful operations in the caller/callee; this is a primitive frame,
not a transaction over its enclosing procedure.

Pop and replacement are useful data relations now, but source
admission is not assumed. An empty pop needs an exact typed
`Option<T>`-like outcome with no fabricated payload; if T uses an
aggregate that existing sum payload admission cannot represent,
the typed API must remain deferred. Any optional/checked read and
replacement need similarly explicit result semantics and actual
initialized-range obligations. The first implementation milestone can
retain Empty/Reserve/Push/Len/At/Drop/Move/Call and the existing call
discipline, generalizing only T; pop and replacement follow when
their exact result type and frame are independently checked.

## Profile bounds, not allocation semantics

Conceptual capacity is an element count. A conservative candidate
proof-domain policy, discussed with ownership and logic, is

~~~
width(T) = max(1, exact number of scalar leaves in the admitted element shape)
capFor(T) = min(64, floor(64 / width(T)))
0 <= len(P) <= C <= capFor(T)
~~~

This retains the existing compositional width-one capacity 64 and gives at most
64 conceptual scalar cells per owner, including at least one unit of
budget for an otherwise zero-leaf value. Keep the existing separate
maximum of four simultaneously live logical owners across all frames,
so the total logical capacity is at most 256 conceptual scalar cells.
Use mathematical natural/integer arithmetic or checked representable
metadata, and separately bound layout depth, predicate/term work,
function count, call depth and expanded execution. This is a proof and
enumeration budget, not physical size or ABI information.

Before a genuine reserve operation, prove/check the candidate request
lies in the profile domain. A request outside the profile is
unsupported, not an ordinary allocator Denied response, and not an
instruction to silently clamp the requested count. A proven
lower/equal request has no abstract response. Missing a required
response is incomplete; never infer Available or Denied from a solver
success. Neither capFor(T) nor the logical cell bound guarantees
successful growth. Actual storage, copying, release, byte layout and
external operations are explicitly outside this specification.

## Compositional proof boundary

Each admitted procedure's old/current logical observations include
exact T, identity relation where applicable, capacity, initialized
length and every initialized element. A value result contains a
complete ordinary T value (or explicitly typed absence), not an ownable
identity. A returned owned sequence, if permitted by the procedure
signature, transfers the exact same taken identity or a genuinely
fresh identity under the checked provenance rule. No ghost equality
test can grant ownership authority.

The modular summary should specify, per ordinary status/return edge,
the exact constrained relation between entry and exit sequence states
and a frame of unrelated resources. A weak contract may leave some
current element values unconstrained; a caller must not assume those
values preserved merely from unchanged identity or capacity. Shared
observations retain the exact sequence; exclusive operations may
change the permitted owner according to their verified contracts.
Read-only copies made before a mutation retain their old value
shape/content. Different owners' frames, including suspended caller
owners, stay exact. T must be instantiated consistently throughout
source, typed graph, proof summary, independent reference and any
later execution consumer. No foreign/resource ownership is smuggled
through a copy-valued element.

All ordinary feasible outcomes, for explicit abstract growth
nondeterminism and fallible operation results, must be checked.
Unproved pre-/postconditions, malformed graph or missing/undefined
indices are not successful ordinary observations. No theorem over
initialized data replaces ownership or scope checking.

## Independent checked mathematics

[GenericOwnedSequence.lean](../formal/lean/GenericOwnedSequence.lean)
defines the pure homogeneous list/capacity model, explicit response
consumption, push/pop/read/replace data relations and a simple typed
linear binding transfer. The domain is arbitrary mathematical
ordinary values of one type, including the shape-indexed complete
values of the independent equality model. The theorems establish
reserve no-op/available/denied cases and initialized invariance,
push append/full/frame, pop exact last/prefix/no shrink and push-pop
round trip, initialized read bounds, exact replacement and disjoint
cell frame, owner identity preservation under a state update and
move, and the proposed per-type logical capacity bound.

The binding theorem is a two-slot data transformation under an
explicit sole-owning-binding premise. It is not a proof of a global
generational owner table, a borrow checker, arbitrary call execution
or linear type system. The model establishes no physical
representation, layout correspondence, allocator implementation or
compiler translation theorem. The separate [closed sequence proof-only
profile](owned-sequence-pop-replace-design.md) now checks typed conditional
pop and replace outcomes; this independent list model does not admit a
typed program or establish a compiler-to-model correspondence.

The conditional-value relations refine the earlier partial replacement
poststate relation: `replaceValue` returns the exact old indexed value
when inside the initialized extent, and None with the entire sequence
unchanged otherwise. Theorems prove both outcome conditions in both
directions, exact capacity and length, unchanged disjoint reads, and
validity. Pop's Some value is the exact previous last element; the removed
index is no longer initialized, all surviving reads agree, and capacity
is preserved. A valid sequence is restored by pushing its popped value
back. Distinct in-range replacements commute and return each unaffected
original value; replacing an element again returns the first written
value, and restoring the original value restores the sequence exactly.
Replacement in the surviving prefix commutes with removal of the final
element, preserving both old values. Typed owner/peer wrappers show
unconditional origin and peer frames, including a peer of a different
element type, and exact whole-frame preservation on None. These are
mathematical copy-valued observations without additional ownership.

A future independent reference campaign should instantiate the same
abstract sequence operations for scalars and nested closed value
records, with complete distinct sentinel elements. Exercise
zero/one/full capacities, the exact typed capFor bound and one beyond,
growth denied then retry, lower/equal no-op, last-element returns,
empty pop, full push, every initialized replacement/read index,
rejected spare-capacity indices, old snapshot preservation, and
two equal-valued but distinct owners across same-origin transfer.
Compare identity, status, complete prefix and capacity separately,
with no stale alias, hidden element or invented response. The
positive reference executes actual admitted typed operations rather
than assuming a proof summary; a finite test campaign is not
universal correctness evidence.

Pinned pure check from `rable/`:

~~~sh
bash formal/lean/check-generic-owned-sequence.sh
~~~

The check audits 64 unique theorem reports; only standard Lean foundational
axioms may appear.
