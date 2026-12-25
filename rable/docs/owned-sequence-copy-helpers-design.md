# Copy-valued helper functions for bounded owned sequences

Status: implemented as a separate proof-only `rable verify-sequence-module`
profile. The original [`verify-sequence` profile](owned-sequence-pop-replace-design.md)
still checks one closed graph with finite ordinary outcomes. The module profile
extends the same typed value and owner model to reusable direct copy-only
functions; no borrowed or transferred owner parameters, executable admission,
or universal helper summaries.

## First ordinary source fragment

A closed parameterless `main` invokes nonrecursive verified helpers with
fully initialized copy arguments and a copy or unit result. Helpers can
create, move, use, and explicitly drop their own bounded Vec<T>. This
requires neither a new type system nor a new operation on a sequence.

Supported proof-only source, using the existing function, contract, record,
Vec and immediate Option-match grammar:

~~~rb
struct Sample { tick:u64, reading:i32 }

#[verified]
fn saved_sample(value:Sample) -> Sample effects [Alloc]
ensures { result == value }
{
    let mut saved:Vec<Sample> = vec_empty::<Sample>();
    let ready:bool = vec_try_reserve(&mut saved,1);
    if ready {
        let added:bool = vec_try_push(&mut saved,value);
        match vec_try_pop(&mut saved) {
            Option::<Sample>::Some(previous) => {
                vec_drop(saved);
                return previous;
            },
            Option::<Sample>::None => {
                vec_drop(saved);
                return value;
            }
        }
    } else {
        vec_drop(saved);
        return value;
    }
}

#[verified]
fn main() -> Sample effects [Alloc]
ensures { result == new Sample{tick:3,reading:-7} }
{
    let input:Sample = new Sample{tick:3,reading:-7};
    let answer:Sample = saved_sample(input);
    return answer;
}
~~~

This illustrates function-local sequence creation and cleanup, not
physical allocation. The added conditional outcome remains checked
exactly. Helper contracts are first limited to one explicit disjunction
of `result == complete literal` or `result == immutable copy parameter`.
A unit result requires literal `true`. Parameter alternatives refer to
the initial captured value (formals are immutable in this stage).
Main still has its existing finite literal result relation. Require no
precondition or literal true, no decreases/totality, all functions
`#[verified]`; no owner parameters, return owners, references, stored
Option wrappers or recursive/indirect calls. Non-generic function
signatures first; generic concrete record and const specialization remain
the existing mechanism, not independently implemented. No new expressions
or statement forms in this step. Calls are direct RHS to a typed copy
local or exact unit call statement, with operands that are complete
literals or initialized copy locals; no nested call operands.

Permit only the existing abstract Alloc effect or no effects. Require
canonical effect set equal to the union of direct sequence operations
and declared callee effects (including statically dead call sites).
Owner-free copy-only helpers may declare `effects []`. No effects are
silently erased. Main retains `effects [Alloc]` on this resource route.

## Factor, do not fork, typed admission

Use a separate `SequenceModule` holding the one coherent nominal shape
table, a vector of functions, and explicit main FunctionId. The ordinary
`SequenceProgram` remains the old single closed graph interface. Share
the current Block, Exit, Op, Value, Operand, LocalDecl, ShapeId, shape
inspection and flow checker by factoring frame validation out of
`owned_sequence::check`. The module has an exact declared local and
block table per function, ordered parameter LocalIds, entry BlockId,
optional result ShapeId, effect set and typed return relation. Each
parameter must designate a distinct immutable Value(shape) slot already
initialized at frame entry; all other slots start vacant. Parameter
slots are preexisting definitions in the static producer audit. Return
alternatives can be `Literal(Value)` or `Param(LocalId)`, exact same
result shape; unit has no alternatives other than Unit. Validate the
entire relation, including names, value nodes and parameter ownership.

Add a single direct typed call operation, conceptually
`Call { callee: FunctionId, args: Vec<Operand>, dest: Option<LocalId> }`.
Only the new module structural checker understands it. Legacy one-frame
check, proof and reference paths reject any call, including dead calls,
until given the separate module semantics. No owner can appear as an
operand, argument, destination or result. Check arity, exact shape
(including nominal identity and array extent), initialized actuals in
source order, callable result type, fresh or assignable copy destination,
and parameter uniqueness. Capture all actuals before initializing the
destination, including the case where a mutable copy local is both the
argument and assignment target. Unit calls have no destination.

At source boundary extend the existing `lower::sequence::signature`
to a whole-module validation pass; use `mono::preprocess_sequence` and
the existing shared `resolve_nominal_catalog` across all declarations
once. Intern the exact common type catalog once, rather than inventing
per-function nominal meanings or a second layout algorithm. Reuse
SourceBuilder with function-local scope, static param producer info and
a shared signature table; ordinary `copy_rhs` resolves typed direct
helper calls through that table. Preserve existing explicit copy/owner
binding rules, branch join scopes and conditional payload restrictions.
Reject unknown helper names, duplicate definitions, reserved primitive
names, unsupported forms and missing ordinary return; never skip a
declaration to meet the profile.

Check every function's static instructions and exits even if unreachable,
reject all call graph cycles (including unreachable functions/sites) and
all per-function CFG cycles. At a reachable call the caller ownership
flow is unchanged, and the result copy becomes definite only after
ordinary return. Entry-local owners still have a unique static producer;
at a join require exact owner origin map and intersect definitely
initialized copies. Every reachable return in each function requires
complete local owner cleanup, even after nested helpers, moves and
conditional Some/None outcomes. No implicit or cross-frame drop.

## Dynamic call boundary and proof

A concrete replay frame contains its exact FunctionId, current block/op,
copy slots and local owner map, a monotonic activation ID and one saved
continuation. All live descriptors across frames have unique logical
identities; a new Empty mints a fresh identity for that activation.
Retired identities are never reused; a call to the same static helper
from two sites cannot alias its previous local descriptors. On call,
capture exact initialized argument values, suspend the caller unchanged,
create a fresh frame, and initialize only its parameter slots. No address,
owner identity or reference is exposed through a copied value. Each
sequence op retains the existing exact initialized-prefix semantics and
cap(T). On ordinary return, require no live callee-owned descriptor,
evaluate the helper relation against actual return and the captured
entry parameters, pop the frame, and write exactly the copy result into
the caller destination (or no value for unit). The caller's owner map,
generation-independent identity and initialized sequence values do not
change during the call. Check every helper return encountered; a false
relation is a refutation, not an assumption the caller may use.

For the first proof, prefer exact bounded call-stack replay over source
or CFG inlining. Extract the existing concrete sequence-op transitions
and apply them to the top frame. Replay all admissible growth outcomes,
with globally ordered observations and exact call context; successful
no-op reserves consume no response. Each positive grow forks Available
and Denied as before, and preserves both the caller's suspended frame
and other live owners. Function-local deterministic pop/replace takes
exactly its appropriate edge. Preserve existing OutsideProfile for
out-of-domain capacity and OutOfBounds for invalid initialized index;
neither becomes a denial or successful proof. Unsupported state and
exhausted resources are not admissible. A closed module proof succeeds
only when all complete modeled paths return with every checked helper
and main result relation true, no live owners and no incomplete paths.

This is *closed program verification*, not a theorem about a helper for
arbitrary inputs. All reachable calls from this main, all reachable
parameter values and all modeled growth schedules are covered. Uncalled
functions receive full static checks but no dynamic contract proof.
Never issue a standalone summary for such a helper, assume its
postcondition to avoid analyzing its body, extrapolate to another caller,
or report universal contracts. A later compositional prover could prove
symbolic input relations plus heap frame and resource bounds independently.
That would justify replacing body replay by verified summaries; it is
not required for this finite slice. Deterministic CFG inlining could reuse
a one-frame evaluator, but requires fresh IDs, explicit return checkpoints,
call-site provenance and bounded amplification; it would duplicate many
operations and obscure frame/resource accounting. The bounded stack is the
clearer initial semantics and the independent reference model should use
the same contract boundary without depending on the proof evaluator.

The entry `verify_sequence_module(&SequenceModule)` returns a
distinct immutable `VerifiedSequenceModule` bound to the exact module,
typed relations and measured bounds. No reuse of an old graph-only token.
Its report distinguishes root normal outcomes from helper observations,
and records actual typed return values and ordered reserve outcomes at
(function, block, op, activation/call path). Proof/reference must agree
on these, not just a set of main results. For a structural diagnostic
include FunctionId, local block/op and existing source span; for a
false helper result include helper return site, actual arguments/result
and originating call stack. Exhaustion reports inconclusive at the
specified global limit, not a purported counterexample.

## Conservative shared limits

Keep cap(T)=min(64,floor(64/cost(T))) and all current shape limits. Initial
module limit 32 functions and 8 copy params per function. Keep aggregate
256 local declarations, 256 static blocks, 4096 static ops across module,
64 exact shapes, 256 return alternatives per function (also charged to
the shared metadata budget). The topological call-depth limit is 8;
reject even if a deeper static call chain is dynamically unreachable.
Compute conservative peak at each reachable call site by adding the
current caller live owners/cells to the callee transitive peak, using
reverse topological call-graph order and checked arithmetic. Global peak
remains 4 live owners and 256 capacity-weighted logical cells; count
suspended caller owners too, not four per frame. Sum active frame local
slots and value shapes conservatively as a separate stack bound.
Acyclic individual CFGs alone do not bound repeated call expansion
cheaply: count call/return, frame initialization, argument/result copies,
branch forks, all value nodes and retained observation data against
shared (not per-frame or per-function) work, step, path and metadata
limits. Start with existing 65,536 global work/step budgets and 8192
path limit. Preflight expansion bound may reject a feasible instance;
do not silently truncate. Check dynamic counters independently.
On a replay branch, copying analysis state is a mathematical alternative
history, not a second live program owner.

## Staging and acceptance

1. Shared typed module check and exact source lowering; old closed graph
   route remains unchanged and downstream module callers fail closed.
2. Independent finite proof and reference replay, matching correlated
   outcomes. Distinct immutable proof token and diagnostics; no routine
   claiming verified execution.
3. The explicit `verify-sequence-module FILE.rb [--json]` action consumes
   only the module proof result and reports the reachable-only scope. The old
   source and proof behavior remains separate.

Positive cases: record/scalar/zero-width copy parameters and returns;
two calls to the same helper creating distinct identities; nested helpers
with caller owner suspended; allocation denial and success branches;
unit helper; mutable destination also used as input; conditional
Some/None payload copied across call boundary. Compare every growth
schedule with the reference; prove helper postcondition as well as root.
Ordinary rejection cases: incorrect arity/nominal type/extent, owner
as actual or return, uninitialized argument, wrong result destination,
duplicate parameter or producer, missing drop on one branch, helper
contract false though main contract true, call cycles/body cycles/dead
malformed op, mismatched declared effects, capacity outside profile,
peak >4 due to suspended owners, and call depth/work/path exhaustion.
These are proof-only ordinary language and abstract ownership examples,
not evidence of an executable implementation or universal helper proof.

The independent [copy-helper frame mathematics](../formal/lean/COPY-HELPER-FRAME.md)
checks ordered typed captures, clean copy/unit return frames, immutable
entry metadata, suspended caller suffixes and monotone logical generations.
It does not establish a compiler-to-model correspondence.
