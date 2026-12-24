# Proposed compositional heap-owner functions

Status: design only. Rable's established bounded byte-buffer and
file profiles verify particular closed-effect functions/plans.
They deliberately do not give a general contract boundary for an
owned dynamic value passed to and returned from an ordinary user
function. Adding more special main shapes would not solve that
problem. This RFC proposes a **resource-aware multi-function typed
CFG and compositional contracts** for the first reusable heap
element type. It changes neither the existing pure MIR's copy
semantics nor the established closed-effect admission gates.

## Narrow initial language profile

Use only `Vec<u8>` as an owned resource. Work over initialized
logical byte sequences and opaque never-reused resource identities.
Every admitted live vector has exact logical capacity C and
initialized prefix P, with `0 <= |P| <= C <= 64` elements.
The 64-element bound is an initial **proof-domain restriction**:
a reserve request must be proved <=64 before admission. Do not
change existing byte-buffer semantics by treating >64 as a new
ordinary allocator failure. The much larger closed buffer profile
is not weakened, and this profile does not admit vectors merely
because they fit its backing resource implementation. No
user-defined element/destructor, generic heap ownership, String,
owning Result or other owning aggregate, partial element moves,
element references, escaped/returned loans, or implicit cleanup
in the first slice.

Functions use regular declarations, expressions and control flow
within a bounded subset, not a recognizer for a particular main
body. One module can declare multiple independently verified
functions; an ordinary closed main returns a scalar or unit and
starts without owned input. Internal functions can have these
parameter modes:

| Parameter source type | Entry capability |
| --- | --- |
| u8, u64, bool | Checked copy-valued scalar |
| Vec<u8> | Unique owner transferred by value |
| &Vec<u8> | Whole-owner shared loan, callable read-only |
| &mut Vec<u8> | Whole-owner exclusive loan, callable mutation |

The formal reference binding is immutable; its referent may be
changed only under the exclusive capability. Keep by-value
parameter bindings immutable in the initial grammar as with the
current pure profile: a callee that needs to mutate a taken owner
can explicitly move it to a new mutable binding. Mutable owner
bindings are needed for direct exclusive borrowing, not for
moving or consuming an owner. The result is a scalar, unit or
**one** owned Vec. No by-reference result, result tuple, generic
owning enum, conditional payload, or branch-dependent return
provenance at this stage.

Every resource function explicitly declares `effects [Alloc]`
and is verified. That effect marks involvement of the resource
state even for read-only inspection or transfer, not a claim
that every invocation allocates. The initial resource call graph
contains only these functions, no cross-profile pure helper call
adapter, file, stdio or other effect. Ordinary scalar computation
inside its CFG uses a checked subset of the established scalar
type and arithmetic rules; do not extend pure value expressions
to silently copy owners. No arbitrary external calls.
Bodies are acyclic typed CFGs (ordinary if/else, different
normal returns, scalar assignments/checked expressions); the
global call graph is a DAG, including statically present
unreachable calls. General loops, recursive calls and their
resource/termination invariants are separate work. The initial
module does not admit `#[total]`; the result is ordinary
partial correctness over modeled responses, not a claim of
unconditional completion.

Proposed source examples, not current admitted API:

~~~rb
#[verified]
fn make_empty() -> Vec<u8> effects [Alloc]
ensures { proof_fresh_owner(result) }
ensures { proof_len(result) == 0 && proof_cap(result) == 0 }
{
    let mut v: Vec<u8> = vec_empty::<u8>();
    return v;
}

#[verified]
fn identity(v: Vec<u8>) -> Vec<u8> effects [Alloc]
ensures { proof_same_owner(result, old(v)) }
ensures { proof_len(result) == proof_len(old(v)) }
ensures { proof_cap(result) == proof_cap(old(v)) }
ensures { forall i:u64 in 0..proof_len(old(v)) {
    proof_at(result,i) == proof_at(old(v),i)
} }
{
    return v;
}

#[verified]
fn append_byte(v: &mut Vec<u8>, byte: u8) -> bool effects [Alloc]
ensures { result == (proof_len(old(v)) < proof_cap(old(v))) }
ensures { proof_cap(v) == proof_cap(old(v)) }
ensures { (result && proof_len(v) == proof_len(old(v))+1) ||
          (!result && proof_len(v) == proof_len(old(v))) }
ensures { forall i:u64 in 0..proof_len(old(v)) {
    proof_at(v,i) == proof_at(old(v),i)
} }
ensures { !result || proof_at(v,proof_len(old(v))) == byte }
{
    return vec_try_push(v, byte);
}
~~~

These illustrate exact intended behavior and contract terms;
in particular the last clause needs definedness checking on
the guarded success branch, not unguarded indexing. A helper for
reserve has `requires { target <= 64 }`, exact prefix/length
preservation, and the capacity/status relation below.
A shared inspector can specify
`ensures { result == proof_len(v) }` and return `vec_len(v)`.
An owned argument may instead be consumed by an explicit drop
and return a scalar. A caller can create, reserve, append using
a borrowed helper, transfer a vector through a by-value helper,
inspect it, and explicitly drop it before returning its scalar
result. Allocation/condition failures are ordinary branches with
complete cleanup; no hidden success assumption or destructor.

## Resource state and primitive semantics

The global abstract state maps unforgeable logical identities to
typed initialized vectors. Every live identity has exactly one
owner location (possibly in a suspended caller, call packet or
callee frame). Shared/exclusive loans authorize access, not
additional ownership. Identity is not an executable value,
integer comparison, address observation or source expression.
Create an empty logical owner with a fresh identity, capacity
zero and empty prefix even if no backing storage is needed.
A move preserves identity, capacity and exact prefix; drop
retires the identity once. Identities are generative per dynamic
creation, not equal merely because allocation sites or contents
match. A retired identity never becomes usable again.

Keep the established byte-only operations and explicitly separate
status from resource occupancy:

| Operation | Exact ordinary relation in this admitted domain |
| --- | --- |
| Empty | Fresh sole owner, C=0, P=[] |
| ReserveTo(v,target) | Prove target <=64. If target<=C, true and unchanged. Otherwise true with C'=target or false with exact prior C/P/identity unchanged; both preserve P and identity. |
| Push(v,byte) | If len(P)<C, true, P'=P++[byte], unchanged C and identity. Else false with exact state unchanged. No implicit reserve. |
| Len, At | Shared observation of len(P) or exact P[i]; At requires proof i<len(P), not i<C. |
| Move | Transfer sole owner capability to vacant destination; origin unchanged; source no longer usable. |
| Drop | Ordinary resource retirement exactly once, with no outstanding loan. |

A live exclusive loan authorizes direct reads of its referent as
well as the mutating primitives, and reserve may change its
capacity. The identity and permission refer to the logical owner,
not to its current capacity. No assignment replaces the borrowed
owner with a different identity. A shared loan cannot mutate,
reserve, consume, move or drop the referent. The nonowning formal
does not create a new logical allocation and cannot be returned
as a Vec. Primitive behavior is the pure abstract memory-state
relation above; allocation availability/denial is explicit
nondeterminism for formal analysis, not a fabricated guaranteed
success. Ordinary retirement is modeled as consuming; any
abnormal boundary remains outside the ordinary-return theorem.
There is no unwind/destructor theorem in this proposal.

## A distinct typed resource CFG, not a shadow plan

Introduce a resource-program representation with a checked
internal function table: each function has ordered typed parameter
modes, return kind/provenance, local declarations, explicit basic
blocks and typed requirements/ensures. The ordinary scalar local
domain remains separate from the owner-slot and borrowed-formal
domains. Do not encode `Vec` as a copyable integer, reuse a pure
`Place::Local` scalar assignment for ownership, or pass owner
slots through general scalar expressions.

Illustrative typed interface (names to be finalized by the
implementation phase):

~~~
ResourceProgram { functions: Vec<ResourceFunction> }
ResourceFunction {
    signature: { parameters: Vec<ParamMode>, result: ResultMode,
                 effects: ..., return_origin: Option<ReturnOrigin> },
    locals: Vec<LocalKind>, entry: BlockId, blocks: Vec<ResourceBlock>,
    requires: Vec<ContractExpr>, ensures: Vec<ContractExpr>,
}
ParamMode = Scalar(ScalarType) | TakeByteVec | ShareByteVec | MutByteVec
LocalKind = Scalar(ScalarType) | OwnedByteVec | BorrowedByteVec(Mode)
ReturnOrigin = Fresh | TransferParam(ParamId)
CallArg = Scalar(ScalarOperand) | Take(OwnerSlot) |
          Share(OwnerOrBorrowPlace) | Mut(OwnerOrBorrowPlace)
CallDest = Unit | Scalar(ScalarSlot) | Owner(InitiallyVacantSlot)
Op = Empty | Move | ReserveTo | Push | Len | At | Drop |
     checked scalar operations | Call { callee, args, dest }
Exit = Jump | ScalarBranch | ReturnScalar | ReturnUnit | ReturnOwner
~~~

Each resource operation binds actual typed input/output slots and
the exact move, borrow, initialization, access and drop transitions.
Call edges must be part of the actual checked executable graph,
not a detached assertion that a call took place. Derive ownership
events from those operations and terminators (including call
packet transfer and ordinary owned return), or implement their
direct structural transfer rules. The existing separate
[ownership CFG plan](ownership-cfg.md) is useful groundwork, but
an arbitrarily supplied sidecar cannot establish correspondence
with an unrelated executable body. Check all static local/role
types, successor IDs, function arities, argument modes and call
graph cycles even in dead/unreachable syntax. Unknown operations,
type mismatches and invalid destinations reject; no special
"main" graph substitution.

The source lowering must bind real lexical identities and actual
source expressions in a multi-function module. A declaration
of an owned local is an explicit creation or transfer into its
vacant slot. An owner returned by a call must be captured in a
new owned binding (or an explicitly supported vacant
destination); assignment into an already live owner is not
permitted, since it would silently lose a resource. For the first
source subset require a direct bound local for moving, borrowing,
consuming or returning an owner. No hidden owner temporary,
resource call inside arbitrary arithmetic/boolean expression,
or implicit early-return propagation. Ordinary helper calls
return a scalar or owned value through a complete statement,
declaration or verified normal return as permitted by the typed
lowering. This is general control-flow/function composition,
not the existing finite closed-main statement template.

## Transfers and scoped calls

A source owner name represents the current sole capability; a
move invalidates that name immediately. The destination obtains
the **same** logical identity. No duplicate owner arises during
transfer: the conceptual call packet temporarily owns taken
arguments until callee entry. Evaluate arguments left-to-right;
materialize scalar values before later argument effects and
move/reserve each resource argument at its source evaluation
point. To limit first implementation complexity require complete
resource calls and no nested effectful resource actual
expressions. Scalar actuals are checked side-effect-free scalar
values/expressions; any unsupported evaluation order rejects.
Do not defer a source move until after a later argument reads
that owner. Passing a value owner also conflicts with any earlier
or existing shared/exclusive reservation of that origin.

For a borrowed actual, keep ownership in the caller frame;
the callee obtains only the whole-owner permission. A shared
actual may alias another shared actual of the same identity.
Any same-origin combination involving exclusive permission or
a value transfer is forbidden, even an empty vector, and even
if names/types differ. Use lexical/provenance identities, not
equality of bytes or local labels from different activations.
The baseline admits direct borrowing from a live owned caller
slot, while a borrowed formal can execute its primitive
operations. Same-mode forwarding of a borrowed formal to another
internal function is the intended next substage: that child call
suspends the parent's conflicting access for the duration. Until
nested permission suspension and restoration have separately
passed typed, proof and reference checks, reject forwarding
borrowed formals rather than treating their descriptors as owners.
A live exclusive formal
may read directly via Len/At, but converting it to a shared
child in a call, mixing modes, general lexical loans or
deriving a slice/element reference are deferred. Terminate only
the reservations of the completed call; no loan escapes or
outlives its owning frame. Borrowed identities must remain
live through normal completion and cannot be consumed.

Callee-owned parameters enter as unique live owners. At an
ordinary scalar/unit return all taken/created owners in that
frame must have been explicitly dropped or otherwise transferred
in an ordinary internal call whose fate is checked. For an
ordinary owned return exactly one live owned slot transfers into
the caller's vacant result slot; every other callee-owned identity
is consumed. No returning borrowed formal or fabricated handle,
no implicit drop during transfer. Preexisting exclusive/shared
borrowed objects remain in their originating owner frames;
shared state is unchanged, and exclusive actual state becomes
the callee's exact post-state of the same identity.

## CFG initialization, joins and resource budgets

Track each owned slot's lexical scope, definitely vacant/live/
consumed disposition and symbolic origin/provenance class;
borrowed formal permissions and active reservations are separate.
A live slot has one initialized vector descriptor with the
prefix invariant above. Scalar locals use the existing definite
initialization intersection, independent of capacity slack.
Moves, drops, normal return and scope exit are explicit checked
linear transitions. An owner slot may be moved/dropped only
if definitely live, with no active incompatible loan. Subsequent
use of a moved/dropped name rejects. A source drop consumes and
cleans its slot; scope exit cannot silently discard a live
vector or leave a loan behind.

Initially require exact ownership shape, live-origin class and
loan/scope agreement on all structural incoming edges at joins.
A live-vs-consumed or incompatible-origin slot is not a
permissible dynamic "maybe owner" that could be used or dropped
without a discriminator; both arms must balance resources
before joining or return independently. Branch-local ownership
must be explicitly cleaned/transferred out on its own edge
before merging scopes. Both branches of a structural condition
are checked irrespective of dynamic feasibility, while semantic
verification may prove only a feasible branch's value
obligations. Status-only reserve/push outcomes do not alter
ownership shape; they affect initialized bytes/capacity in the
symbolic state. Exact scope/identity facts suffice in the first
acyclic graph; general loop joins, conditional ownership
payloads and drop flags need their own verified algebra later.

A possible first resource-budget policy: per vector maximum
logical cap 64; maximum **four simultaneously live owner
identities** over the entire call stack (not merely four local
declarations in each function); at most eight formal arguments,
depth at most eight internal activations, and explicit bounded
function/local/block/op and expanded ordinary call-work budgets.
Suggested caps: 64 resource functions, 256 locals/blocks and
4096 operations per function; reject overflow or exceeded
expanded-work limits rather than silently truncating execution
or proof. These are engineering admission bounds, not a proof
of generalized resource capacity. Preserve the existing
ordinary scalar type/complexity checks as well.

Compute a conservative live-owner demand over the acyclic
call graph and checked local ownership transitions. At a call,
taken identities temporarily move to the packet/callee and
must not be double-counted as caller residents. Retained
caller owners (including objects lent by reference) stay
live while its frame is suspended; the callee extra demand
includes its taken parameters and its own creations/nested
call demand, not new copies of borrowed formals. A returned
owner remains an existing/transferred identity or a fresh
callee-created one, not an extra live object created by the
return itself. Distinct slots in nested activations do not
imply distinct underlying objects; the exact transfer relation
ensures uniqueness across frames. Check resource demand before
admission, account for zero-capacity logical owners as owners,
and keep dynamic fresh identities generative despite reuse of
static creation/call sites.

## Modular logical contracts

The proof boundary needs explicit typed resource terms, not
source-visible identity scalars or a contract assertion of the
compiler's own observed output. Proposed reserved specification
forms `proof_len(v)`, `proof_cap(v)`, `proof_at(v,i)` refer to
the initialized logical snapshot of a resource; `old(v)` denotes
its actual callee entry snapshot. They are non-executable terms.
For a borrowed parameter v in ensures the current referent
snapshot remains available; for taken parameters no current
snapshot of a consumed/moved binding may be read. Its `old(v)`
still denotes immutable entry state, even after drop or owned
return. An owned `result` is a logical resource snapshot in
ensures, not an ordinary copied scalar or movable source value.
Prove expression definedness (at requires i<len, correct types,
bounded quantifiers) at the point where a formula is used,
including status-guarded definedness. Undefined contract terms,
unrecognized predicates or omitted required provenance
conditions are rejected, not ignored.

Every owned-return signature has exactly one typed resource
provenance clause, either
`proof_fresh_owner(result)` (fresh identity created inside this
activation, not any live input/peer) or
`proof_same_owner(result, old(taken_param))` (the precise
specified by-value entry identity). Fresh is specifically an identity minted within the dynamic
extent of this activation (including a nested creation helper and
ordinary transfer back), with a generation strictly newer than
the entry identity high-water mark. Retiring a preexisting live
identity does not make it fresh or reusable. These predicates are
checked structural resource/provenance statements, not arithmetic
comparisons or integer observations of identity. Bind them to
concrete function parameter IDs and actual normal return slots.
The proof of every normal return must establish that provenance
and cleanup. The returned shape may vary subject to its
explicit contract but provenance mode is the same on every
ordinary path. Mixed fresh-versus-input or two different input
identities on different returns require a future conditional
owning summary and are excluded now. Scalar/unit return has
no owner-export clause.

For every helper, verify its actual body universally over all
admissible bounded entry resource states, initializer/loan
states, scalar inputs and all permitted allocation outcomes.
Shared formal inputs may alias; universal verification must admit
that case or safely overapproximate their read-only contents by
independent values without assuming distinct identities. Actual
call substitution of shared aliases uses the same identity and
exact coherent snapshot for each alias. Any separated exclusive
or taken actual retains the unique-origin requirement.
Use a bounded symbolic byte backing (up to 64 cells), exact
logical length/cap and sequence of active initialized values;
cells outside active prefix have no observable value or
read permission. Track identity/ownership separately from
numeric solver terms. In reserve/push, split the ordinary
response relation exactly; on reserve denial all prior
logical state remains unchanged. On a successful reserved
append update exact prefix and byte. Prove requires and
normal-return ensures including resource framing, cleanup and
return provenance. Unknown/unsupported expressions, missing
proof and exhausted work fail closed. No empirical fixture
or successful shape check constructs a proof token.

At a call in DAG order:

1. Verify the exact callee body first and bind its checked
   contract/resource summary to the immutable typed function,
   not only its name or result type. Resolve and check arguments
   into the callee entry capability map; establish preconditions
   against their actual pre-state after permitted argument
   captures. No caller-scope leakage into callee contract terms.
2. Freeze callee entry snapshots. For ordinary completion
   release all nonreturned taken identities; borrowed identities
   remain where owned. Generate fresh symbolic valid post-shape
   and contents for each exclusive borrowed state and exported
   owned result, constrained solely by invariant and admitted
   explicit ensures. The returned identity is either the
   specified input identity or a fresh generative identity,
   irrespective of arbitrary shape changes.
3. Shared borrow state and every unrelated live caller
   identity/slot remain exactly framed. Exclusive borrows
   may change initialized contents/length/cap through the
   admitted operations, but not identity; caller must not
   retain stale content/cap/length assumptions after the call
   unless the postcontract establishes them. A weak postcontract
   gives only the invariant and exact resource footprint,
   not guessed element/frame preservation within the mutable
   vector. Old caller snapshots stay immutable and distinct
   from the callee's entry snapshots.
4. Instantiate callee ordinary postconditions relating current
   borrowed states, immutable old states, returned value and
   return provenance. Transfer exactly one owned return into
   the originally vacant destination, or return scalar/unit;
   close the call's loan scope. Caller origin count/permissions
   continue from that exact post-state. Any proof admission
   must bind the entire checked resource program and its
   contracts, not individual disconnected effect traces.

This is modular partial correctness: a verified callee
summary may conservatively admit arbitrary valid within-footprint
poststates consistent with its contract. It cannot invent new
permissions, returned identities, or mutable access to
unrelated owners. Verification of a true caller obligation
with this overapproximation is sound; an inconclusive/false
obligation must not be declared proved by choosing a convenient
concrete response. The proof token is a separate resource-program
artifact, not a reused pure/closed-buffer/file token.

## Independent abstract execution and acceptance

Maintain one generative identity store across actual resource
activation frames. Reference evaluation executes the real typed
callee bodies with the given allocation-response schedule,
rather than substituting a proof contract or a canned program.
Transfer ownership by invalidating the caller slot before
opening the callee frame. Loans refer to exactly the caller-owned
identity, never new allocations. Validate mode, scope, lengths,
capacity, availability and descriptor identity on every ordinary
transition; borrowed mutation updates the same object. Match
the callee's ordinary return against its declared transfer
provenance and verify every nonreturned owner has been
consumed. Close loans and restore caller access with the
exact current byte sequence and capacity. Track all other
frames for the global resource bound. Missing response or
inconsistent transfer is an incomplete/rejected observation,
not a fabricated ordinary return. Compare exact state/identity
lineage, contents, capacity, scalar statuses, cleanup and
contract outcomes on chosen schedules; independent finite
checks are not universal proof.

| Acceptance or negative case | Required result |
| --- | --- |
| Empty factory -> owner result -> moved caller binding -> explicit drop | One fresh identity, no duplicate, exact zero prefix/cap |
| Taken Vec returned by same-identity helper | Old caller name unusable, same lineage and bytes at result |
| Taken Vec consumed to scalar | Exactly one ordinary cleanup, caller cannot use moved name |
| Callee makes fresh vector and drops taken input | Verified fresh provenance, old identity retired, no leaked allocation |
| One return Fresh, another returns original input | Rejected until conditional return provenance exists |
| Shared inspector, repeated shared actual of same owner | Exact immutable frame, no additional owner |
| Exclusive reserve denial / success; push full / available | Exact status, capacity and initialized-prefix contract; no stale caller content facts |
| Borrowed formal forwarded same mode to helper | Baseline rejects; later scoped-forwarding stage verifies nested reservation/restoration, no identity escape, and exact current state |
| Earlier Take then later use/borrow same owner; shared+exclusive aliases, duplicate Takes | Structural/source rejection, including statically dead call site |
| Return borrowed formal, drop borrowed identity, copy owner through scalar slot, overwrite live destination | Rejected before proof |
| Branch-local owner forgotten, live-vs-dropped join, different origin classes collide | Reject unless explicit cleanup/transfer balances the checked graph |
| Callee weak contract, caller claims unspecified mutable contents preserved | Failed caller proof; unrelated owners and shared facts stay framed |
| Old snapshot of consumed input in ensures vs executable use-after-move | Immutable ghost allowed; executable current read rejected |
| Capacity 0, target 64, request>64, At within capacity but not initialized | Exact admitted boundary and prefix proof restrictions |
| Nested callee allocation exceeds global live-owner budget despite local counts | Reject, no per-frame loophole |
| Recursive helper, cycle in dead path, excessive expanded work | Reject/Unknown; no truncated proof |
| Pure or closed/file profile token/graph substituted for modular resource graph | Independent profile admission rejects |

Integration should start with the actual multi-function source example
(factory, reserve helper, append helper, by-value pass, inspector,
explicit cleanup on success and all denial branches), with no
ambient inputs and deterministic bounded allocation schedules for
independent reference comparison. Stage typed structural checking
first with explicit fail-closed other consumers; then abstract
contract/proof/reference composition; then acceptance examples and
the rest of the language integration separately. Do not mark this
profile implemented from these design and model tests alone.

## Keep the existing profiles separate

The original pure value MIR, closed dynamic byte/string profile,
specific owning Result conversion and bounded file plans remain
unchanged. Select the multi-function resource route on an explicit
typed-aware resource profile decision: exact Vec<u8> signatures,
Alloc-only functions and ordinary scalar entry, never by a branch
of a source template with ignored statements. No fallthrough from
a failed modular check to a less restrictive pure, closed-main or
file route. Conversely old pure structs with similar names do not
become resource-bearing types by inference. No profile token or
unchecked graph may authorize another. Richer String and owning
Result error contracts, owner slices, recursive/general loops,
owned aggregates and cross-profile adapters require separate
verified extensions after this compositional foundation.
