# Typed pop and replace outcomes for closed owned sequences

Status: implemented in the bounded typed sequence proof-only source profile
(`rable verify-sequence`) with an independent reference model. No executable
admission. The bounded typed
owned-sequence source profile now constructs exact closed Vec<T>
graphs and verifies every modeled reserve-response path against
a finite declared normal result set. Its initialized-prefix ops
currently include Empty, ReserveTo, Push, Len, At, Move and Drop.
The graph now includes `TryPop` and `TryReplace` for removal and
replacement of complete initialized values.

## Choose a typed conditional result, not a fabricated payload

An unsuccessful pop has no T value. Returning a bool and writing
a default T into a second destination would invent a value of an
arbitrary record or array type and make definite initialization
depend on convention. The implementation exposes a precise conditional result,
consumed immediately by an exhaustive match.

Supported source (one standalone verified finite profile; proof only):

~~~rb
struct Sample { tick:u64, reading:i32 }
#[verified]
fn main() -> Sample effects [Alloc]
ensures {
    result == new Sample{tick:9,reading:7} ||
    result == new Sample{tick:0,reading:0}
}
{
    let mut v:Vec<Sample> = vec_empty::<Sample>();
    let ready:bool = vec_try_reserve(&mut v,1);
    if ready {} else {
        vec_drop(v);
        return new Sample{tick:0,reading:0};
    }
    let pushed:bool = vec_try_push(&mut v,new Sample{tick:9,reading:7});
    match vec_try_replace(&mut v,0,new Sample{tick:10,reading:8}) {
        Option::<Sample>::Some(previous) => {
            vec_drop(v);
            return previous;
        },
        Option::<Sample>::None => {
            vec_drop(v);
            return new Sample{tick:0,reading:0};
        }
    }
}
~~~

Use `match vec_try_pop(&mut v)` with the same exact two arm
forms for removal. The grammar for `Option::<T>::Some(name)` and
`Option::<T>::None` already exists in the pure generic sum parser
and tests, including specialization over fixed arrays and concrete
records (e.g. `generic_aggregate_sums.rs`). The owned-sequence
lowerer resolves these immediate matches to typed abstract terminators.

In this particular resource profile, reserve Option only as the
immediate typed outcome marker for these two primitives, not as a
new general value type, arbitrary enum declaration, owner-containing
sum, constructor or stored discriminant. No `let r:Option<T>`,
deferred match, returned wrapper, unguarded payload accessor,
implicit extraction or default fallback. Existing pure Option
declarations and other source profiles remain unchanged. The Some
payload is a copy-valued T, not a reference or additional owner.

## Exact abstract transitions

For the existing live descriptor (identity I, exact type T,
capacity C, initialized sequence P), every ordinary transition
preserves I, T and C. Use the same typed capacity profile,
fully-initialized element shape and bounds as before. This is
independent of any concrete storage.

| Operation and actual condition | Outcome, poststate |
| --- | --- |
| TryPop, len(P)=0 | None; exact unchanged P/C/I/T |
| TryPop, len(P)>0 | Some(copy(P[len(P)-1])); P'=P without its last element, no capacity change |
| TryReplace(i,x), i<len(P) | Some(copy(P[i])); P'=P with exactly index i replaced by a copy of x:T, same length and cap |
| TryReplace(i,x), i>=len(P) | None; exact unchanged P/C/I/T |

Both require a live mutable owner and exact typed arguments.
A wrong operand type, retired or moved owner, unavailable value,
bad shape, or unadmitted resource state rejects through ordinary
type/proof checks; these are not None outcomes. The replace index
is exact u64 and is compared to the initialized element count,
before selecting an element. It does not interpret a large value
as a negative or wrapped index. The checked existing At operation
continues to require a proof of initialized index; it is not changed
to a fallible lookup.

A nonempty full Vec can be popped or replaced. TryPop never
requires additional capacity, never shrinks the reserved capacity,
and can make a previously full Vec have one free slot. TryReplace
does not consume spare capacity or push into it; even when there
is spare capacity an index in that spare region takes the None
edge. Empty Vec with cap zero and empty-but-reserved Vec both
return None for pop and any replace. Existing Push full behavior
remains false with unchanged state. Neither new operation consumes
an abstract reserve response or introduces a nondeterministic
choice: the exact current prefix selects its one actual outcome.

The Some old value is the whole initialized value that existed
before the mutation, in its exact nominal type and shape. A copied
record or array remains independent of the now modified sequence.
Replacement operands (index and complete new T) are materialized
from the actual pre-transition values in source order. No partial
field writes, speculative access on None, uninitialized payload or
inferred zero default. Zero-length array elements still represent
a definite logical value and position; zero leaf count does not
make Some indistinguishable from None.

## Minimal conditional graph extension

The graph uses explicit typed branching terminators in the existing acyclic
`SequenceProgram` rather than a separate status variable convention:

```
Exit::TryPop {
    owner: LocalId, dest: LocalId,
    some_block: BlockId, none_block: BlockId,
}
Exit::TryReplace {
    owner: LocalId, index: Operand, value: Operand, dest: LocalId,
    some_block: BlockId, none_block: BlockId,
}
```

The owner is a live mutable Owner(T) slot, the Some destination
is a fresh immutable Value(T) slot, and replace input is an exact
U64 operand and exact full Value(T) operand. Both successors must
exist and differ. Treat the terminator destination as a unique
static producer (even if unreachable), never a mutable overwrite
or ordinary status assignment. No owner role can be the payload.
No other operation or branch can initialize that payload slot,
and its prestate is vacant. Malformed static shapes and producer
reuse reject before proof on every graph component.

Structural flow distinguishes outgoing states for these terminators:

* Require live owner, exact type/mode, defined input operands and
  not-yet-initialized destination, just as ordinary typed operations
  check their operand roles and source initialization.
* On Some edge, record its Value(T) destination definitely
  initialized. On None edge, leave it absent. The set of live
  owners and their creation origins is unchanged on both edges.
* Acyclic joins still require exact owner identity mapping and
  intersect definitely initialized copy values. Thus a direct raw
  payload use reachable from None rejects; if both continuations
  join, payload authority is not silently made definite. A common
  outer mutable copy local may be explicitly assigned on both
  branches, with the ordinary initialization rules.
* The ordinary block/operation resource bounds cover the actual
  graph, including both successors and dead cycles. Count the
  mutating terminator once per visited block and charge any
  additional snapshot, copy and selected-value work to the existing
  bounded proof/reference budgets. Recompute metrics rather than
  reuse a previous proof token. Owner count and type-specific
  maximum capacity budget are unchanged; no hidden second owner
  is created by the Some copy.
* Every return still requires all owner identities explicitly
  retired. A Some value may escape only by a normal copy or
  supported result of exact T, never as a reference to the original
  element. No new dynamic owner or scope cleanup rule is implied.

This preserves the independent structural checker as a gate, not
a proof of the dynamic condition. Even a statically obvious empty
prefix does not justify deleting Some's shape, types or cleanup
from the checked graph. The later exact proof derives feasibility
from the actual executed path.

## Source and finite proof consumers

The restricted source lowering accepts only immediate
two-arm exhaustive match on `vec_try_pop` / `vec_try_replace`,
with direct `&mut owner` and complete typed operands. Resolve the
Some/None pattern's concrete T through the same shared
monomorphization and nominal catalog as the owner. Each
Option::<T> marker must refer to the exact owner element type;
reject wrong nominal specialization, missing/duplicate/mixed
arms, incorrect payload count or stored result wrapper. Existing
`Mono::stmt` sum handling resolves names through declared enum
templates; the **profile-limited** immediate-match rewrite resolves
this reserved outcome marker, not a general enum bypass.
Retain real AST spans, arm order/name resolution, and complete
typed source body lowering. The Some arm introduces its lexical
value binding in the existing arm scope, while the None arm
has no binding of that name (outer bindings retain their normal
lexical behavior). Fallthrough of both arms must obey the same
source owner availability and drop requirements as ordinary
conditionals. Neither arm gains any authority to ignore the
owner. Use actual graph branches, not canned sequence patterns.

The existing finite proof enumerates reserve choices, keeps
exact concrete values and complete initialized prefixes at each
path, and independently checks the finite allowed normal result
set. The two deterministic transitions over this state
snapshot selected old T only on Some; update the exact sequence
then install Some's value and choose its successor. On None no
mutation or payload write; no reserve response cursor movement.
Reject type/bound or incomplete work rather than fabricate an
ordinary failure. The proof token remains bound to the exact
graph, requested result set and recomputed bounds. Independent
reference execution applies the same mathematical relations
separately, reporting actual returned old value, before/after
prefix, identity and capacity. Neither should consume an
"actual status" offered by the other as input. Record observation
of None/Some explicitly in the trace and compare actual full T,
not merely status or final scalar result.

Independent mathematical laws already modeled for homogeneous
sequences (pop/replace prefix and capacity, disjoint element
frame) can guide proof/reference tests. They do not prove source
typing, graph lowering or compiler implementation by themselves.

## Acceptance matrix

| Case | Required observation |
| --- | --- |
| Empty with cap zero; reserved but empty | None for both, exact unchanged owner; no payload or reserve response |
| Singleton and full nonempty sequence | Pop Some exact last T, length decreases, capacity unchanged |
| Repeated pop to empty, then push old value | Last element order exact; freed logical slot reusable, no reserve consumed |
| Replace first/interior/last initialized index | Return exact old T before full typed replacement; length/cap/other positions unchanged |
| Replace at len, within spare capacity, or max u64 | None unchanged, no speculative read and no cursor movement |
| Record/array values, signed boundaries, zero-leaf array element | Full exact nominal/content Some value, copy independent of owner; Some distinct from None |
| Two other owners retained | Mutating operation affects only its exact origin; global live count unchanged |
| Source match both arms with explicit cleanup and common copied result | Exact branch result, no leaked owner or hidden default |
| Missing/malformed pattern, wrong element type, immutable owner | Source/structural rejection, even bad dead typed instruction |
| Raw payload used on None or after a mixed join | Definite-initialization rejection, even if condition looks constant |
| Wrong claimed old return value, stale element assertion | Independent proof rejects the mismatching ordinary outcome |
| Existing At on out-of-initialized index; Push full | Established proof failure/false status retained; no implicit change of meaning |

Keep the initial implementation in the closed finite proof-only
sequence profile. General owning sums, lexical resource loans,
loops, reusable borrowed functions and broader collection operations
remain distinct milestones. These proof-only operations change no executable
interface or ordinary allocation behavior.
