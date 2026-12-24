# Independent heap-owner call reference design

Design only. This extends the *proposed* resource-function profile in the
direction of an independent concrete evaluator, not an admission gate or a
proof of a function summary. The existing
[logical memory model](memory-reference-model.md) and
[byte-vector operation semantics](byte-vec-reference.md) remain the starting
point. This proposal changes neither.

## Representation and scope

The initial domain is an acyclic typed ResourceProgram, with an acyclic
internal call graph, scalar arguments/results and whole Vec<u8> owners.
The only capability modes contemplated here are Take, Shared and Exclusive;
a result is either scalar/unit or a single owned value with declared
TransferParam(p) or Fresh provenance. Support only the subset actually
admitted by the eventual checker. There are no escaping loans, owner-valued
ordinary scalar operands, nested ownership aggregates or external operations.
This is a logical allocation model; identities are not addresses.

Use one store throughout a whole evaluation:

    H : Id -> (capacity, initialized byte sequence)
    A : stack of call frames, each with its own local namespace
    Q : stack of scoped loans, each naming its exact Id and holder
    g : monotonically advancing identity supply
    u : monotonic work accounting

Every live Id in H has exactly one owning location, either a frame slot or
a transient transfer packet, and no owning location names a retired Id.
A vacancy carries no residual authority. Every loan resolves to one live
Id. Its mode, holder, parent scope and availability are explicit. Suspended
frames retain their owning locations but cannot execute guest operations.
An empty vector is a real logical owner with a distinct Id, even when it
has no allocated backing.

The contents of H[id] are exactly the initialized prefix P, satisfying
0 <= |P| <= capacity. No read can consult spare capacity. A borrow or
argument packet is not a second buffer. For the proposed proof profile,
capacity <= 64 is a bound on admitted states/requests, not a new
source-level capacity limit: if existing reserve semantics might exceed
that bound, the profile rejects as unsupported rather than fabricating a
normal false return.

Owner IDs are opaque and fresh relative to the entire run, including
retired identities. Frame-local numbers and the same name in different
frames are not identities. The evaluator's private observation interface
may record IDs for audit, but no guest scalar operation can inspect,
create, compare or recover an ID. A ghost old-state projection is an
immutable mathematical value, not another owner or loan.

## Call transition

1. Evaluate arguments in the caller's specified order, including any
   previously admitted scalar effects. Capture each actual exactly once.
   Check its current type, initialization and permission against the
   actual identity, not its spelling or an entry snapshot taken before
   the argument effects.
2. Transfer a Take actual into a linear argument packet, invalidating
   its caller binding at the transfer point. A Shared actual reserves
   its read authority until return. An Exclusive actual suspends the
   conflicting authority at acquisition and remains exclusive through
   subsequent arguments as well as the callee. Check conflicts against
   all active and reserved loans by Id: aliases of distinct local names
   are not automatically disjoint. Only admit shared/shared aliases if
   the typed profile permits them. Do not copy a capability to preserve
   convenience at a later argument.
3. Check actual entry conditions with the current scalar values and
   initialized byte sequences. A false or undefined required condition
   is a rejected execution, not a normal result. Record immutable entry
   observations of the admitted parameters and the global freshness
   frontier for independent postcondition/provenance checks.
4. Push a fresh local frame. Consume the transfer packet into its owning
   formal slot, and grant the exact scoped borrow permissions to the
   loan formals. The callee executes its *typed body*: resolve operations
   against H, not a fabricated fresh value per formal or a proof-engine
   postcondition. Fuel, call-depth budget, logical live-owner count,
   capacity accounting and reservation-response schedule remain global.
5. On each ordinary return check the result's type and scalar or owning
   mode. The callee's taken inputs and fresh local owners must have been
   explicitly consumed, except for the single returned owner. Loans
   belonging to this call end; no reference or loan packet escapes.
   A borrowed origin remains live with its original unique owning
   location. If an exclusive borrow modified H, ending that loan restores
   authorization only; it does not restore an outdated byte snapshot.
6. Transfer an owning result to the predesignated vacant caller
   destination; an ordinary scalar return cannot carry a hidden owner.
   The taken input's old binding remains vacant, except if the explicit
   destination is exactly that binding and rebinding is allowed. No other
   caller location or suspended outer scope is restored from an old copy.
   A caller may use the returned owner only after this normal transition.

For the minimal non-reborrowing profile reject calls forwarding borrowed
formals. If a later profile admits forwarding or nested loans, explicitly
represent the suspended parent permission and resume only that permission
after the child returns. A nested loan does not acquire a second owning
location. A normal return validates precisely the loans introduced by its
frame; it may not release an outer scope's unrelated loan.

Check the full typed graph before interpreting, including dead blocks and
uninvoked bodies. The concrete executor must independently check the live
state, not assume a shape gate implies dynamic values or bounds. Failing
validation or exhausting a budget is never a successful scalar return.

## Transfer provenance and frames

Let H0 be the entry store of a call, and E its distinct actual resource
identities. Define F = dom(H0) minus E, the untouched caller frame. Let
g0 be the greatest minted identity at entry (or the corresponding
monotone generation frontier). On a normal return:

- TransferParam(p) returns exactly entry_id(p), where parameter p was
  taken by value. Compare identities, never capacity/payload equality.
  A drop followed by an equal allocation cannot satisfy the mode.
- Fresh returns an identity created after g0, including an identity
  created in a verified nested call. It may not return an existing
  borrowed owner, a taken input, or any retired identity.
- A scalar/unit result leaves no callee-owned identity live. An owning
  result leaves exactly its returned identity live in the transfer
  packet until installation.
- Each shared borrowed identity is present with the same capacity and
  exact initialized prefix as at entry. Aliased shared formals have
  one common observation, not independent unconstrained copies.
- Each exclusive borrowed identity remains present, with the same
  owner location and a valid current capacity/prefix. Its exact current
  content is the result of operations in the executed body, not assumed
  unchanged or supplied by the declared postcondition. The contract, if
  supported by the reference, can be checked against that observation.
- Every identity in F retains its entry owner location, active outer
  loans and initialized metadata/content. Fresh identities never collide
  with F or with retired identities. The identity supply and consumed
  work need not be unchanged.

In particular, checking an exclusive callee's old/current content
relation must not grant access to bytes which were absent at either
corresponding observation. Returning an equal initialized sequence is
not the same operation as returning its owner.

## Primitive and resource accounting

Retain the existing exact reserve/push/read/write rules within the
agreed implemented subset, including no-op reserve and ordinary denial.
For a genuine fallible growth, both available and denied responses must
be expressible by a supplied finite schedule. Denial leaves the *entire
logical resource state* (including freshness) unchanged except the
status result, event trace and spent work. It does not roll back earlier
operations in this call or earlier argument effects. No-op growth does
not consume an allocator response. Drop consumes an identity only on
the ordinary supported path. An unexpected release failure, missing
required response or invalid bound is classified separately; do not
invent cleanup, a normal return, rollback, or bytes. The independent
model is not a model of failure after an abnormal termination.

Account for |dom(H)| and sum of capacities once across every live
identity, whether transferred, lent, held by a suspended frame or
temporarily in a packet. Two aliases do not add two capacities. A callee
request cannot reset the caller's allocation quota or fuel. Count
argument preparation, transfers, calls, returns and all byte inspections
against explicit work limits, including observation snapshots and trace
aggregation. Call depth and total work need separate bounds: an
acyclic call DAG may be expanded along many distinct paths. Exhaustion
of a replay/proof-profile bound is inconclusive, not proof of guest
allocation denial or nontermination.

Keep a diagnostic identity trace at meaningful boundaries (transfer,
loan acquire/end, create/drop, return), with allocation requests and
chosen responses and exact initialized prefixes. A normal observation
contains the exact result, final resource projection and correlated
effects. A partially evaluated trace is labeled rejected/inconclusive
with its reason; it is not inserted into a set of normal observations.
For proof comparison, identities can be canonically renamed by fresh
generation order, preserving equality/inequality at every transfer.
Never compare unrelated run-local raw IDs as globally meaningful.

## Minimum independent obligations

These are state-level lemmas and test targets, not proofs already
established by this document.

- **Linearity preservation:** if each live Id has one owning location,
  moving it into a packet, consuming that packet, and moving it out of
  a callee preserve the multiplicity exactly. Only create/drop change
  the identity domain. A failed transfer cannot create authority.
- **Borrow coherence and restoration:** acquiring/ending a valid loan
  changes only authorized access scope, not ownership multiplicity.
  Through one shared/exclusive origin all observations refer to the
  same H entry; an exclusive write commits a change there, not to an
  alias-specific copy. Ending it preserves the exact current sequence.
- **Disjoint frame:** if an operation's footprint excludes F, its
  primitive state transition preserves H restricted to F and F's
  authority. Sequential composition and well-nested call transfers
  preserve this property, but only where every body transition respects
  the checked footprint.
- **Freshness:** mint strictly beyond the global frontier; transfer and
  borrow do not mint; retired IDs do not return. Thus freshness survives
  nested call composition. Fresh return and same-input return are
  mutually exclusive for a live taken entry identity.
- **Resource measure:** partition live IDs into disjoint F and E plus
  subsequently allocated callee IDs. Count each exactly once. Transfers
  and loan boundary transitions preserve total logical capacity; only
  grow/create/drop change it according to their exact relations. An
  independently established callee peak bound can then combine with
  the unchanged frame rather than double-counting its actuals.
- **Defined initialized access and atomic primitive failure:** at every
  normal state, P fits in capacity. A read is defined only inside P.
  Denied growth/full push returns exactly the input resource projection.
  An ordinary call with failure status is not automatically atomic.

For eventual implementation, derive a simple standalone finite
association-map/splicing oracle for these relations, independent of the
production checker and proof summaries. Compare the reference body
execution against the oracle and checked summary relation rather than
reusing the verifier's symbolic primitive implementation.

| Required finite test family | Independent expected observation |
| --- | --- |
| Move there and back through two functions | Same Id and exact modified prefix; old source unavailable until explicit rebind. |
| Drop input and return an equal new buffer | Fresh passes; TransferParam fails despite equal bytes/capacity. |
| Nested creation/return plus retired peer | Returned Id is fresh against all enclosing and retired identities, not merely this frame. |
| Shared alias (if admitted) versus distinct peer | Aliases agree exactly; peer unaffected; mutable alias rejected. |
| Exclusive mutation, including empty owner | Same owner identity after loan release; accurate new bytes and capacity; no stale writeback. |
| Conflicting actual after move/loan acquisition | Rejected at that point even if the callee would not touch the actual. |
| Callee reads first byte of capacity-only buffer | Rejected unless that byte was initialized. |
| Denial after successful mutation, and retry | Primitive state unchanged on denial; earlier mutation remains. Retry observes exact current state. |
| Ordinary exit with missing drop, extra result or escaping loan | Reject, no fabricated cleanup or result. |
| Distinct owner peers in suspended caller frames | Peer frame and outer loan authority unchanged after child success or normal denial. |
| Full global capacity/live-count budget, nested calls | Reject/incomplete at the correct global bound; no new per-frame quota. |
| Missing outcome or call work/depth exhausted | Inconclusive with no normal observation. |
| Bad IDs in dead graph, mismatched modes, recursive edge | Reject structurally, regardless of selected concrete branch. |

Before reporting correspondence, replay both sides of each represented
fallible operation, mixed sequences of responses across nested calls,
and boundary byte values 0/255, length zero, exactly full buffers and
owner slots reused after consumption. Exhaustive short operation
histories are useful, but a finite campaign does not establish a general
theorem or justify native admission.

The verifier must prove a contract for general permitted entry states and
all modeled ordinary outcomes. The reference executes a particular
concrete body and permitted response sequence; an abstract proof
countermodel requires corresponding concrete replay before it can be
reported as a witnessed refutation. Matching a finite sample proves
neither summary completeness nor universal runtime correspondence.
