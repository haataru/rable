# Owner transfer through typed sequence helper calls

Status: implemented in the explicit `rable verify-sequence-module` proof-only
profile, with independent typed reference replay. [The copy-helper module](owned-sequence-copy-helpers-design.md)
remains the foundation. Passing a Vec<T> by value and returning it (or a
new one) extends that closed, bounded multi-function profile. This extension preserves the
existing logical initialized sequence, exact nominal shape, static
call/CFG restrictions and finite replay. It does not extend source
references, host effects, physical storage or executable admission.

## Ordinary syntax and explicit owner return relations

A nonrecursive verified function may take a Vec<T> by value, alongside
ordinary initialized copy arguments. Taking transfers the unique
descriptor and retires the caller's binding, not merely a copied value
or a borrowed view. Formal bindings remain immutable for this stage;
a callee can move an owner to a mutable local to change its sequence.
A function can return at most one owner, one copy value, or unit.
The closed entry main still has no parameters and returns only a copy
or unit. All owners other than a returned owner must be explicitly
consumed or dropped on every ordinary exit, including parameters.
No implicit drops, escaping borrowed references, owner-valued tuples,
conditional owner payloads or recursion.

Source uses existing by-value function parameters and an explicit
`let` for the owner result. For example (supported proof-only source):

~~~rb
struct Sample { tick:u64, reading:i32 }

#[verified]
fn append(input:Vec<Sample>, item:Sample) -> Vec<Sample> effects [Alloc]
ensures { proof_same_owner(result,old(input)) }
ensures {
    (proof_cap(result)==proof_cap(old(input)) &&
        proof_prefix(result)==proof_prefix(old(input))) ||
    (proof_cap(result)==proof_cap(old(input)) &&
        proof_prefix(result)==proof_append(proof_prefix(old(input)),item))
}
{
    let mut buffer:Vec<Sample> = input;
    let added:bool = vec_try_push(&mut buffer,item);
    return buffer;
}

#[verified]
fn new_sample(item:Sample) -> Vec<Sample> effects [Alloc]
ensures { proof_fresh_owner(result) }
ensures {
    (proof_cap(result)==0 && proof_prefix(result)==[]) ||
    (proof_cap(result)==1 && proof_prefix(result)==[item])
}
{
    let mut buffer:Vec<Sample> = vec_empty::<Sample>();
    let ready:bool = vec_try_reserve(&mut buffer,1);
    if ready { let added:bool = vec_try_push(&mut buffer,item); } else {}
    return buffer;
}

#[verified]
fn main() -> Sample effects [Alloc]
ensures {
    result == new Sample{tick:7,reading:-3} ||
    result == new Sample{tick:1,reading:0}
}
{
    let input:Sample = new Sample{tick:7,reading:-3};
    let seed:Vec<Sample> = new_sample(input);
    let mut filled:Vec<Sample> = append(seed,input);
    match vec_try_pop(&mut filled) {
        Option::<Sample>::Some(previous) => {
            vec_drop(filled);
            return previous;
        },
        Option::<Sample>::None => {
            vec_drop(filled);
            return new Sample{tick:1,reading:0};
        }
    }
}
~~~

The prefix operators in contracts above are deliberately bounded ghost
observations, not new first-class sequence values. They reuse call/old/array
grammar and the existing concrete type catalog. Source lowering must
validate every clause exactly, not recognize one special body. A returned
owner specifies **both** one exact provenance clause
(`proof_same_owner(result,old(param))` or `proof_fresh_owner(result)`)
and a nonempty finite disjunction of capacity/prefix equalities. There
is no generic unchecked `ensures {true}` for owning result. For copy/unit
results the previous relation and syntax remain unchanged.

This is useful even without owner-state mutators in specifications: a
function can transfer the input unchanged, return a sequence whose
contents are explicitly stated, or append one specified element when
space exists. The example's push has no implicit grow: old state or
one appended element are the two allowed ordinary alternatives. Its
contract does not assert successful append when full. Reserve denial
and no-op behavior are those already used in the existing model.

## Typed extension to the same module, not a second owner language

Keep ShapeId, Ty, Value, Operand, LocalDecl, existing typed sequence Op
and conditional Exit semantics. Owners remain impossible inside a
copy Operand or Value. The shared type catalog is the source of exact
nominal identity and shape/capacity limits for all function signatures.
A formal's role is its existing LocalDecl: Value(T) for copy or Owner(T)
for take. In either case it is immutable, unique and initially
initialized in the appropriate state. Every other slot begins vacant.
All static parameter definitions are preexisting producers.

Replace the module call packet's copy-only forms with distinct modes:

- `CallArg::Copy(Operand)` or `CallArg::Take(LocalId)`;
- `CallDest::Unit`, `CallDest::Copy(LocalId)` or `CallDest::Owner(LocalId)`;
- `Op::Call { callee: FunctionId, args: Vec<CallArg>, dest: CallDest }`.

The existing source copy-call forms lower to the identical typed Copy
packet and retain their semantics. Do not use parallel ad hoc owner
call variants, implicit numeric handles, or a flag reinterpreting a
copy-valued operand. Keep the legacy single SequenceProgram result
shape and `Exit::Return(Option<Operand>)` for unit/copy. Add
`Exit::ReturnOwner(LocalId)` only for module owner results; the
legacy graph checker rejects it and every Call even in dead code.

The module SequenceFunction has a result mode Unit, Copy(ShapeId), or
Owner(ShapeId), and a matching typed return relation:

- Unit: exactly Unit (old ensures true).
- Copy: existing nonempty alternatives Literal(Value) or Param(LocalId)
  of the same copy shape, with Param referring only to a captured
  immutable copy formal. No owner in either alternative.
- Owner: `OwnerRelation { origin: OwnerOrigin, states: Vec<OwnerState> }`
  with `OwnerOrigin::{Fresh, TransferParam(LocalId)}`, nonempty
  bounded states. Every TransferParam names an owner formal of exactly
  the result shape. Fresh is a different provenance, never an alias
  for a parameter. Do not allow arbitrary origin disjunctions; all
  normal returns of one function have the same declared origin class.
  Fresh can originate at distinct Empty/call sites in separate returns.

Each OwnerState is the conjunction of one exact capacity and one exact
complete initialized prefix relation. Use a typed finite comparison
vocabulary, not an arbitrary untyped expression:

- `CapacityTerm::Literal(u64)` or `OldCapacity(LocalId)` (owner formal
  of exact result shape).
- `PrefixTerm::Literal(Vec<CopyTerm>)`, `OldPrefix(LocalId)`, or
  `Append { owner_param: LocalId, value: CopyTerm }` (at most one
  append to the captured complete prefix).
- `CopyTerm::Literal(Value)` or `Param(LocalId)`, of exact element
  type T. Literal prefix length and capacity are bounded by cap(T);
  dynamic terms must satisfy actual shape/invariant before comparing.
  No reference-bearing or nested owner element type.

All snapshots originate at function entry, independent of later
moves/drops/changes to the actual owner. They are immutable specification
data, not additional owners. An OwnerState is true only when both the
actual capacity and the entire initialized ordered prefix equal its
terms. It cannot access spare storage, discard an element or compare
only a length. A longer-than-capacity expected prefix cannot be used
to admit an impossible result. The ordinary state invariant remains
`0 <= len <= cap <= cap(T)`. Empty prefix is an exact sequence,
including for zero-width T, not absence of a descriptor.

Validate typed relation metadata and bounds even for unused functions.
Source contracts translate only the displayed finite grammar:
`proof_cap(result)==capacity_term && proof_prefix(result)==prefix_term`,
or a finite OR of these conjunctions, plus the single explicit identity
clause. Capacity uses a checked exact u64 literal or `proof_cap(old(p))`.
Prefix uses a bounded array of exact copy literals/formal values,
`proof_prefix(old(p))`, or `proof_append(proof_prefix(old(p)),x)`.
No omitted conjunct, extra clause ignored, nested append, quantified
generalization, arbitrary ghost function calls or executable access to
these observation terms. Existing copy/unit ensures semantics remains
separate. Nothing assumes the return relation to establish program
behavior.

## Ownership flow and call/return frame invariants

Generalize the existing unique static origin from a producer site to
`Origin::Param(LocalId)` or `Origin::Created(Site)`. A new Empty and
a call returning Fresh introduce a fresh producer site; a call returning
TransferParam uses the exact original origin captured from the matching
actual. Owner moves preserve the origin. Each formal owner has one
distinct entry origin and each local owner declaration has precisely
one static producer; reject immutable formal overwrite, alias, overwrite
of a live or previously spent owner slot, double move and duplicate take.
Do not recycle local owner slots in this first profile.

A Call checks the complete signature against exact argument modes and
shapes, including dead sites. Capture initialized copy actuals in
source order, check each Take denotes a distinct currently-live caller
owner, and transfer those owner origins into the corresponding params.
No copying a descriptor, hidden cloning, borrowed owner or owner as
copy actual. Arguments remain direct literals or initialized copy
locals, or direct owner names; there are no nested computation calls
in arguments. Validate the packet before effectful state transition;
a well-typed packet has no inter-argument observation of moved owners.
The destination is typed to Unit/Copy/Owner as appropriate; owner
destination is fresh and cannot also be an actual. Copy destination
can equal a copy actual as previously, since all actuals are captured
before the ordinary result is written.

Caller flow loses every taken owner binding, including a transferred
one that will eventually return under a new name. The caller's other
owner origins and copy slots are unchanged. During the suspended call,
all taken owners reside only in the callee frame and the old caller
bindings remain unavailable. For copy/unit returns the result creates
no owner. On ReturnOwner, require the returned slot live and of exact
result shape with declared provenance. TransferParam must retain the
specified entry origin even if forwarded through multiple nested
helpers. Fresh must originate from a producer created during this
activation (which may be a nested Fresh return). Remove that returned
owner from the callee live set and require that the remaining live set
is empty. An explicit Drop consumes an owner; any other live owner
at return rejects, including a second parameter. For copy/unit returns
the callee live set must be empty without exception.

At CFG joins require exact live origin map (same local slots and
ownership identity), not merely owner counts or shape. A fresh call on
two different branches does not merge into one generic identity.
Copy definite initialization remains the intersection across incoming
flows; immediate pop/replace payloads remain Some-only and cannot
become owner results. Early returns check the same cleanup/provenance
invariants. Source scope exit rejects an unconsumed owner, with return
by value considered an explicit consume. Do not insert implicit drops
or loosen branch constraints to admit an example.

The runtime-independent reference/proof semantics uses one global
monotonic generation frontier; a descriptor is uniquely bound to
one visible frame/local or one transfer packet in flight. Moving the
packet retains the same descriptor, capacity, initialized sequence and
identity. A returned Fresh identity is at least the first unminted
generation at function entry, never any of its input owners or an
owner predating the activation. A returned TransferParam identity
equals the actual captured parameter ID, not its static slot number
or a similarly shaped descriptor. Retire closed IDs, never reuse them.
After return restore exactly one transferred/fresh result descriptor
to the new caller binding; all peer caller descriptors retain their
identity and entire state. There is no second live owner for a saved
contract snapshot. Check provenance, capacity and prefix relation
before completing the ordinary return.

## Global bounds and proof boundary

Preserve the current nonrecursive module limits: all static calls and
all per-function CFG blocks checked, call DAG includes dead sites,
32 functions, 8 params, depth 8, 64 shared shapes and current aggregate
local/block/op, metadata, path and step charges. Any function mentioning
owner parameters/results or using owner operations requires abstract
`Alloc`, as do its callers transitively; this does not assert every
invocation allocates. The entry remains Alloc, effect-free copy-only
functions retain the old empty effect set. No source owner loans yet.

At a reachable call, measure the pre-call local live owner/cell peak.
The callee transitive peak includes its live owner parameters at entry
(even if it has no ordinary operations before returning them).
Subtract the exact taken owners and their conservative cap(T)*cost(T)
weights from the caller live set before adding the callee peak.
Otherwise a transfer would falsely double count one descriptor; ignoring
the suspended caller instead would undercount. Recheck the caller
peak after ordinary result transfer. Count both suspended frames
and in-flight ownership once globally. Retain the existing global 4
owners and 256 capacity-weighted logical cells; all arithmetic checked.
This includes zero-capacity and zero-width owners as distinct identities.
The local frame-slot/depth bound still includes all suspended frames
and conservative static call chains. Track every reachable actual
logical owner and capacity exactly in independent proof/reference
replay, and charge snapshots of full prefixes and copy values, call
packets, alternatives and growth forks to the single global work
budget. Raising a bound cannot serve as a proof of a missed obligation.

The module checker uses static declared return provenance solely for
flow typing; it checks all possible reachable structural returns in
each function against that provenance. It does not assume the dynamic
return state relation to replace an execution. The proof replays each
actual reachable call, preserves identity and exact contents through
every modeled reserve-response path, checks every owner's relation
against the captured entry data at every normal return, then checks
the root result relation. The independent reference also executes
the body and checks the owner return relation; neither consumes an
unverified helper summary. No universal contract for unreachable
parameter values or unused helper; no false proof from empty path set.
A future symbolic compositional proof of contracts may avoid replay,
but not this stage. Retain explicit proof-only admission and distinct
immutable token binding the exact module, extended relations and
resource bounds. All old interfaces reject newly extended graphs
until their corresponding checked semantics are integrated.

Diagnostics identify function/call/return site, argument or owner role,
actual return provenance/shape and capacity/prefix relation if false.
Outside-profile capacity or exhaustion is inconclusive, not ordinary
denial. Dynamic contract violation is refutation. Check all ordinary
paths for cleanup even when normal main result would otherwise satisfy
its contract.

## Integration and tests

1. Shared typed signature/call/result/flow extension, explicit rejected
   new cases in existing proof/reference paths until implemented.
2. Exact source lowering reusing the call signature interner and nominal
   catalog, explicit take at the call and ReturnOwner consume. Every
   contract clause checked; no new native or host route.
3. Independent finite proof/replay of return identities and contents,
   exact dynamic observations at call/take/return with related call path
   and reserve outcomes; cross-check both engines before exposing source
   verification.

Positive cases: immutable take then local mutable move, no-op transfer
keeping empty/reserved identity, Fresh with denied/granted reserve
and exact prefix alternatives, helper with multiple owner params
dropping all but one transferred result, nested take/return preserving
original identity, caller retaining a distinct peer while callee owns
its transferred argument, exact resource limit four without double
counting. Include generic concrete record/array and zero-width values.

Ordinary rejection suite: owner copied or wrong-mode argument, same
owner twice, moved caller binding use, incorrect nominal shape,
incorrect return destination, owner result of wrong/undeclared
provenance, fresh result actually old parameter, transfer result
actually new owner, a remaining owner on one exit, an ownership
mismatch at a join, missing owner state clause, malformed ghost term,
wrong complete prefix/capacity despite correct identity, false helper
contract despite correct entry result, and true local per-function
peaks but exceeded global peak/depth/work. Keep the existing copy-only
regressions unchanged. This profile creates neither executable code nor a generalized owner reference model.
