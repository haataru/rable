# Compositional heap-owner contract proof design

Design only. The existing closed byte-owner proof and independently
checked memory-shape/operation rules establish a narrow starting point.
This proposal does not add source or MIR admission, host operations, or
native functionality. Ordinary nonrecursive heap-owner functions need a
resource-aware call proof distinct from an ordinary scalar contract.

## Initial boundary

Start with a separate typed ResourceProgram using the existing Vec<u8>
owner and primitive semantics, a closed
and acyclic internal call graph, and acyclic bodies for the first
symbolic transfer checker. A nonrecursive function may still contain an
unbounded loop; loops require separately admitted inductive invariants
and decreasing measures, not an inference from the call graph. No owner
embedded in copyable aggregates, arbitrary owner-generic functions,
stored references, arbitrary aliases, globals, or escaping loans in
this first proof boundary. Exact resource signature and result forms
must be jointly specified by the typed ownership layer before
implementation. Possible staged signatures are:

- one moved input owner, returning a scalar and explicitly consuming
  that owner or returning a single owned result with verified same-input
  or fresh provenance; no implicit destruction;
- a whole shared owner borrow returning a scalar, with an exact owner frame;
- a whole exclusive owner borrow returning a scalar/status, with an
  explicitly constrained same-identity state transition;
- later, an owning result with an immediately consumed active variant,
  whose resource transfer is defined separately for each arm.

The proposed initial profile restricts per-owner capacity to 64 by an
explicit proof gate; it does not change the existing primitive reserve
semantics. Do not admit forms beyond the agreed typed signature merely
because these are conceptual modes.
Select the first one or more that can be bound exactly to source, typed
operations, proof summaries and the independent reference.

## Logical resource judgement

A function state comprises an ordinary typed scalar environment and

```
place -> unique live owner identity
identity -> (kind, element type, capacity C, initialized sequence P)
live loans -> (origin identity, permission, scope)
freshness lineage and retired identities
```

Every live identity has exactly one owning place unless it is explicitly
in transit at a call boundary. An active borrow never creates another
owning place. Content is the exact initialized sequence P, not just
a count; 0 <= |P| <= C <= the profile's per-owner capacity bound.
A future Text owner additionally satisfies the strict UTF-8 invariant of P; it is not part of this first Vec<u8> gate.
Spare capacity is not observable. Empty logical owners still have
distinct identities. Owner identities are opaque proof resources, not
source integers, equality-test operands, or scalar capabilities.
Release retires a logical identity; even a later allocation with equal
bytes/capacity does not resurrect it. Freshness extends across all frames
including retired identities; alpha-renaming a symbolic fresh identity
is only legal when it remains fresh for the complete caller lineage.

The proposed non-executable contract predicates proof_len, proof_cap and
proof_at operate on current owners or immutable old() snapshots. The
old() state for an owned or borrowed formal parameter is a
mathematical snapshot of its entry kind, length, capacity and initialized
content. It is not a second live owner/borrow and cannot authorize a
move, write, or access to a retired owner. A contract that refers to an
old element must establish the old initialized bound, not a bound in the
current buffer. Each current index is separately bounded by current
initialized length, not capacity.

The primitive transition rules establish the exact state and frame
before any user-defined function summary is used. E.g. valid reserve
growth may succeed or fail, and preserves capacity and bytes exactly
on failure; success changes only capacity to the agreed exact target,
preserving identity/content. A lower/equal reserve target success is
a no-op in the existing source model. Push into available capacity
appends exactly its supplied byte, otherwise failure preserves everything.
A failed operation never creates a detached fictional byte, changes
the origin, or grants a resource in a different owner. A malformed
input owner/loan or an out-of-initialized-prefix access is not an
ordinary allocation-denial result. Text conversion uses the predicate
on the current sequence; no stale remembered validity flag.

## Checked summary, not trusted annotation

For each admitted function construct a checked summary relation S over
typed entry scalar/resource parameters, ordinary result and exit
resource state. The summary records, per parameter and normal return
shape, the declared transfer/borrow mode, origin identity mapping,
which input resource is consumed or returned, and the postcondition
on exactly the affected state. The entry precondition is over current
entry state; requires/ensures clauses have typed definedness guards.
A user-written contract is a proof obligation, never an assumption of
correctness before its body has been checked.

Prove the function on an arbitrary permitted entry state (not initially
empty heap unless the signature actually says so). Preconditions must
be nonvacuously feasible in the implemented profile. Apply primitive
relations only to the owner's currently authorized identity. For every
ordinary exit verify:

1. All typed result and postcondition obligations, including exact
   initialized content/length/capacity relations promised by the summary.
2. The declared linear resource result, input consumption/retention,
   and no extra live owner or escaping loan. A scalar result cannot
   hide an owner. The same-origin result mode returns the actual moved
   input identity, not merely an equal byte vector; the fresh mode
   returns a provably new identity, never an old borrowed or moved peer.
3. Exact frame for all non-footprint resources, including same-origin
   metadata and any still-live shared observations, and no accidental
   writes via an obsolete place, argument alias, or retired identity.
4. Every feasible status/return edge; failure is not silently discarded
   because success was easier to prove. Discarding an edge requires a
   checked infeasibility result. Unknown is not unreachable.

A declaration such as `ensures true` may be a valid weak scalar
contract, but it is never permission to copy/lose arbitrary linear
resources. Structural ownership and effect/frame summaries remain
mandatory. If the summary promises no exact bytes after a write,
the caller must treat those bytes as nondeterministic subject to
the checked invariant, not as the old bytes. A proven narrow frame
can preserve peer bytes even when another owner's content is
unspecified. Do not equate exact identity preservation with exact
content preservation.

The proof token for a callee is bound to the exact typed body and
signature, including its resource transfer modes, pre/post relation,
effect declaration, call graph dependencies and proof obligations.
Verify callees bottom-up in the acyclic DAG. A purported summary from
a different version, different generic specialization or unverified
body is not usable. No summary may be provided by the caller as
an untrusted declaration bypassing this check.

## Applying a call

Before the call, lower actuals in evaluation order and capture ordinary
scalar argument values. Reserve each borrowed origin through evaluation
of the remaining arguments; a value transfer may occur only from a
currently live owner with no conflicting/escaping loan. At call entry:

- A by-value owner moves its identity from the caller place into the
  callee formal place. The former place is unavailable until an
  explicit later initialization, including while evaluating later
  actuals. It cannot be used to satisfy another parameter. Returning
  the owner does not retroactively restore that place.
- A whole shared borrow does not move the owning identity. The
  caller retains the owner and the callee receives a non-owning
  read-only loan of the same identity. Shared observations may alias
  only under the existing whole-origin shared policy; do not assume
  that two distinct local names mean distinct allocations.
- An exclusive borrow temporarily suspends the caller's authority
  over that origin and grants the callee the unique loan. The
  callee cannot drop, move, duplicate or return authority to that
  borrowed owner. Initially the conflict rule is conservative at
  the entire owner, not inferred disjointness of ranges.

Check each defined actual precondition against the current caller state.
Construct the callee namespace using those exact identities and
mathematical entry snapshots; do not create fresh independent copies
of input sequences that may alias during summary application. The body
proof must quantify over allowed shared aliases, or overapproximate
their contents independently without assuming identities are unequal;
instantiation with a same-origin actual preserves exact correlation.
An owner that is neither passed nor
borrowed belongs to a disjoint caller frame. The resource portion of the
callee judgement is parametric over any valid disjoint frame. It cannot
read/write/drop/move its peer allocation identities, live loans or
initialized bytes. The allocation freshness supply is global across
this decomposition, not reset per callee.

Instantiate the checked normal-return relation with those entry values.
For every permitted status/variant, identify exactly the resource output
origin and install it into the designated vacant caller destination, or
end the call's borrow and restore exactly the appropriate owner/loan
permissions. The moved input binding remains dead. A result that returns
an owner is itself linear; it cannot be projected repeatedly from an
ordinary value aggregate. The initial result mode must declare exactly
TransferParam(p) or Fresh. TransferParam requires returning precisely
the moved identity of p. Fresh requires freshness/disjointness against
the entire caller lineage, and all taken inputs not returned must be
explicitly consumed. The proposed ghost provenance clauses
proof_same_owner(result,old(v)) and proof_fresh_owner(result) have no
executable identity comparison semantics. Identity equality is not
inferred from equal bytes.

Update only the named exclusive/owned footprint. For a weak summary,
introduce fresh symbolic content/capacity as permitted by the stated
postcondition and resource invariants; preserve exact identity and
all other resources. For a shared/read-only call the current and old
owner states are identical. In either case the current state after the
call is not the old projection by default. Summary instantiation must
not assume promised success from a boolean returned by an unverified
function.

Ordinary status variables do not carry resources. Keep status predicates
correlated with conditional state (e.g. reserve success vs exact failure
frame). Only merge paths with compatible linear resource shapes; if
resource presence or active owner kind differs, retain the explicitly
checked variant/branch discipline instead of inventing an available
owner at the join. An owning Result must have its active payload consumed
exactly once along the selected branch. A branch with conditional owner
availability cannot be accepted under a detached status check.

## Separate bounded resource theorem

Separate safety/functional content proof from a *resource peak bound*.
An independently checked theorem for a callee summarizes maximum live
logical owner count, logical capacity sum, and call depth in its
ordinary executions relative to its entry resource footprint. In
particular, local slot declarations or a per-function owner count
alone do not bound simultaneous resources across nested calls.

Let F be the untouched caller frame (including suspended owners not
transferred into the callee). Let E be the actual distinct entry
identities of the callee, counting borrowed or moved owners exactly
once, even if a shared alias occupies several parameter positions.
A verified callee bound K describes its peak resource usage including
E, or explicitly describes an additional peak delta above E; choose
one form and use it consistently. At the call, independently prove

```
peak_live_at_call <= |F| + K.owner_count
peak_capacity_at_call <= cap_sum(F) + K.logical_capacity
```

with no duplicated identity in F and E. Include the caller's local
pre/post peaks and all proper nested call peaks, taking maxima over
branches and summing only disjoint simultaneous frames. For a first
acyclic graph, compute finite conservative peaks and call depth
bottom-up; additions and byte-size multiplications must be checked
mathematically, not wrap. If the theorem uses per-owner capacity bounds
rather than exact symbolic sizes, document the resulting overestimate.
Moves, forwarding and temporary loans do not add another logical
owner identity. Empty owners count logically but this is not a claim
about physical allocations beyond the abstract model.

Allocation failure remains a legal ordinary outcome for every
otherwise permitted fallible growth. A proven logical peak ceiling
does not guarantee that a request succeeds or establish an exact
physical memory consumption theorem. A caller retaining unrelated
resources cannot turn a callee's possible allocation denial into a
success guarantee. Conversely a mathematical proof-checker exhaustion
is not an ordinary allocation status: it rejects admission. Resource
peak composition and logical content/ownership proof are separate
checked gates; neither establishes the other.

## Symbolic initialized sequences and proof limits

The existing exact closed profile represents actual concrete prefixes;
ordinary functions with arbitrary owner inputs need a symbolic
representation. The agreed first profile bounds both logical capacity and initialized
prefix by 64. Use a finite symbolic byte envelope of that size with
separate exact capacity and length. Every observation must use current
initialized length, and every admitted reserve target and state
transition must be proved to stay within the profile. A reserve that
could succeed above 64 is not redefined to return false: this proof
route rejects the unrepresentable transition, leaving the existing
closed byte-buffer semantics unchanged. Values in the inactive envelope
are never readable. Failure to represent a legal larger vector is
Unknown/unsupported, not an ordinary allocator failure.

A later scalable layer can represent exact symbolic sequence
terms: empty, entry P, append a concrete or symbolic byte/sequence,
and checked index observation with independently proved length equations.
Only introduce such a layer with a precise sequence equality/projection
calculus; a pair of unrelated sequences with the same length is not
an exact append/frame. Do not replace general symbolic contents with
sample bytes or a finite number of successful concrete runs. Do not
materialize a million symbolic cells merely because a capacity bound
permits that many bytes.

The initial certificate checker should keep existing solver/work
limits, use replayed linear obligations for length/capacity and extent
arithmetic when applicable, and independently validate sequence/identity
relations and all structural calls/returns. Unknown arithmetic,
unsupported sequence proofs, missing effects or budget exhaustion
must remain non-admission. For a refuted symbolic candidate, decode the
actual entry lengths, active bytes, scalar values and modeled operation
outcome schedule, then replay through the independent reference. If
a weak abstract callee summary produces a spurious countermodel, do not
report an exact executable witness without replay.

## Acceptance and negative evidence

- Identity-return function over arbitrary input prefix; move into callee,
  use after move rejected, result is exactly same origin and content.
  Suspended caller has no duplicate ownership; peer owner survives.
- Consuming scalar-return function drops the single input on every
  normal return; missing cleanup or extra returned resource rejected.
- Shared length/index helper frames identity and entire initialized prefix.
  Same-origin shared aliases preserve coherence, no accidental copying
  of ownership; bogus access to capacity slack rejected.
- Exclusive helper with status-dependent reserve/push, both ordinary
  failure and success; successful append exact byte and failed append
  exact frame. Caller's peer identity/bytes untouched. Old snapshot and
  current prefix are correctly distinguished.
- Reject stale/mismatched owner after call, forged status granting
  ownership, aliased exclusive call, same-owner duplicated actual,
  borrowed owner consumption/escape, extra undeclared write footprint,
  incompatible resource joins, wrong owner return even when contents
  coincide, hidden resource in ordinary scalar/aggregate.
- A weak summary must not accidentally prove an unstated byte equality.
  An overclaimed strong summary fails at a feasible callee return;
  a successful sample cannot eliminate a possible allocation denial.
- Distinct checked function versions or signatures, missing call target,
  recursive/cyclic call graph and unsupported logical contract rejected.
  Proof budget exhaustion is inconclusive, never acceptance.
- Peak theorem tests a caller retaining several owners while a callee
  creates/transfers/drops additional owners, nested calls, both denial
  and success, and same-origin alias counted once. Reject an inferred
  bound from only the maximum local count across functions; do not
  add moved or borrowed identities twice.
- Independent reference compares exact resource/loan transitions and
  output identities across the complete call stack, including ordinary
  failure branches. No external operations needed.

These are a separate proposed heap-call proof gate, not a change to
existing scalar contracts or the closed byte-buffer proof route.
