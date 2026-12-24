# Compositional resource execution boundary

Status: design proposal, documentation only. The typed
`ResourceProgram`, compositional abstract proof and independent
reference already check ordinary multi-function `Vec<u8>` programs.
The CLI's resource route reports `execution_supported:false` and
`admitted:false`, even when `proof_verified:true`. Preserve that
distinction until the additional execution boundary is implemented and
reviewed. This is not a general native correctness theorem.

## Why a separate resource ABI

The pure MIR ABI supports ordinary copied scalars and particular
fixed-size values/reference views. A dynamic owned sequence instead has
one identity even when its backing allocation changes. Neither a copied
scalar nor a fixed view with a constant backing address can express its
linear transfer and capacity updates.

The closed byte-buffer executor's lazy empty backing is useful, but a
single nullable backing token is insufficient as a *borrowed* function
argument. For example, an exclusive callee can reserve a previously
empty vector. Updating a callee-local copy of the physical token does
not update the caller's vector. Conversely, passing a raw pointer to
caller-local storage would entangle descriptor lifetime with call frame
lifetime and invite incorrect transfer/return rules.

Introduce a separate internal resource-call representation with a stable
logical descriptor identity and replaceable backing. It is not a new
source type or a value representation of `Vec` in pure MIR. Keep the
first profile's exact bounds and types: Vec<u8>, capacity at most 64,
four simultaneous logical owners globally, finite acyclic graph and
call depth at most eight, no nested borrowed-formal forwarding, only
unit/scalar/single owned result. Resource functions keep their existing
explicit Alloc footprint; no additional external-effect adapter, file
operations, stdio or other effect imports.

## Representation and ownership relation

A private, initially empty resource context exists for the entire closed
entry invocation, not for each function and not as source-visible global
state. It contains a fixed-size table for at most four live logical
descriptors. Each entry has:

* live/retired state and a fresh generation for this logical object;
* exact capacity and initialized length satisfying 0 <= len <= cap <= 64;
* optional dynamic backing, absent for logical empty cap=0;
* an internal binding between the descriptor identity and its backing.

Capacity/length may reside in an already checked buffer implementation
instead of duplicated metadata; there must be one authoritative
representation of them. A cached duplicate is not an independent proof
of the backing's current bounds. Spare cells are never observable.
An Empty operation creates a distinct logical identity regardless of
whether storage is allocated. Free table slots can be reused only with
fresh generational identity; a closed profile's finite work bound
lets us bound creations, not infer permanent global identity equality.
No generation wraps into a previously issued identity.

A function's owner slot refers to its descriptor identity and carries
unique logical ownership authority. A moved or dropped slot is
unavailable. The identity is never an operand of scalar arithmetic,
comparison, serialization, source return-as-integer, or user-supplied
address. A nonowning formal refers to the same descriptor under its
exact shared or exclusive permission. Equal payloads do not imply
identity. Reusing the table index for a different object does not permit
the old object to be used. The runtime can maintain an explicit live
state for its implementation invariants, but actual authority comes
from the typed ownership transfer and independent proof, not from a
self-declared metadata field.

Define a refinement relation R between the abstract global heap and
the implementation context: each abstract live owner identity maps
injectively to exactly one current live descriptor, whose capacity and
initialized bytes agree; the only owning binding is the matching
abstract frame place or explicit transfer packet. Active nonowning
formal references agree on the same mapping. Suspended caller bindings
remain present in the abstract relation, but their use is governed by
the checked call reservation. Retired and vacant slots own no storage.
In particular, R is about the initialized prefix only, not spare bytes
or the numerical values of physical addresses. Neither logical nor
physical identifier equality is exposed to source or contract evaluation.

Keeping descriptors in a stable enclosing resource context also heals
the lifetime problem of returning a freshly created callee-owned Vec:
the descriptor outlives that callee's frame, not the entire program. A
returned owner does not point to an ended stack local.

## Calls as checked transfers

The resource context is an internal implicit parameter shared by the
closed resource function table. Scalar values use exact u8/u64/bool
value representation; results obey the typed result kind. Owner-related
arguments/results use a private descriptor role, not the pure value
convention. This may occupy ordinary machine storage internally, but
is not a scalar of the Rable type system. The first implementation
must have separate internal entry points and no public external resource
ABI.

Each call builds its argument packet in already checked source evaluation
order. Complete scalar argument values are captured before call entry.
Lower only the actual selected ResourceOp::Call and its ordered modes:

| Mode | Entry | Ordinary return |
| --- | --- | --- |
| Scalar | Copy exact typed scalar | No owner change |
| Take | Remove caller owning place; transfer same descriptor | Consumed by callee, or transferred into the declared result destination |
| Share | Keep caller owner, borrow stable descriptor read-only | Release scoped nonowning authority, descriptor unchanged |
| Mut | Keep caller owner, suspend caller access, lend stable descriptor exclusively | Release scoped authority, caller regains the same descriptor with updated capacity/prefix |

Two shared formals may refer to exactly the same descriptor; never create
a shadow copy or additional owner for either. Any combination involving
Take or Mut on an already reserved origin rejects, including an empty
vector. Distinct formal names are not evidence of separation. Forwarding
a borrowed formal to another user function is still rejected in this
profile. Direct primitives use a borrowed formal's exact permission.

A transferred owner result is bound into a checked vacant caller
destination. TransferParam must denote the actual taken formal's
descriptor, not one with equal bytes. Fresh must denote an identity
created after callee entry, not a retained/taken old one or a revived
retired slot. The proof already checks the returned origin; the
representation preserves it without reconstituting an owner from its
payload. Do not copy a result into an existing live destination. Exact
return/cleanup validation applies on every normal exit; abnormal
termination makes no normal cleanup guarantee.

The source has no subexpressions containing resource calls. Thus the
current capture rules can be implemented without inventing dynamic
evaluation between reservation and transfer. Later relaxation of this
syntax needs its own argument-lifetime proof before being admitted.

## Exact primitive obligations

This stage retains the existing proof relations; a physical storage
implementation must refine them, rather than redefining contracts to fit
implementation convenience.

| Operation | Representation obligation |
| --- | --- |
| Empty | One fresh live descriptor, no backing required; zero capacity and length |
| Move | Same descriptor/bytes/geometry; only owning binding changes |
| ReserveTo | Request proven within profile; lower/equal is successful no-op. Growth updates the same descriptor and exact capacity only after successful allocation and copy of initialized prefix; denial leaves prior state exactly unchanged |
| Push | Append precisely one byte if initialized length is below capacity; otherwise false unchanged, no implicit growth |
| Len, At | Observe exact initialized length or admitted initialized byte, including through shared/exclusive aliases |
| Drop | Retire the unique descriptor once, free the backing if present, invalidate owning binding |

No resize creates a new logical identity merely because backing moved.
An exclusive borrowed reserve mutates shared descriptor state rather than
replacing the caller binding. Contract old() snapshots are mathematical
values, not additional live descriptor references; implementation need
not materialize them for execution. Check proof-domain capacity
separately from ordinary allocator denial: an out-of-profile request is
not the false edge. Use exact scalar arithmetic and boolean branch
semantics; do not lower an overflow, uninitialized access or invalid
origin as a normal zero result. Any unexpected implementation result
is outside the normal-return contract, not fabricated as ordinary
allocation denial. A failed growth may not release the old backing,
change identity, or make spare cells part of the prefix.

The bounded resource model permits allocation success or denial where
growth is required. Actual allocation policy may realize a subset of
these outcomes, provided every observed ordinary result corresponds
to a permitted abstract response; it need not independently produce
both outcomes in every execution. For validation, controlled response
schedules must be available in a test-only implementation of the storage
boundary. No hidden forced-success proof assumptions.

## Admission and trusted boundary

1. Preserve the existing source lowerer and exact typed ResourceProgram
   as the single executable graph. No substitution by a known example,
   string-matched pattern, or reconstructed sequence of "equivalent"
   operations. The independent proof token owns the exact graph and
   checked bounds, not mutable caller metadata.
2. Add a separate resource execution admission entry taking the
   `VerifiedResourceProgram` of that same graph. Recheck supported
   static shapes, all local/operand/output/callee identities, topology,
   depth, work and global peak. Neither unverified graph source nor
   artifact bytes suffice. Unknown is rejection, not permission.
3. Derive representation transitions, primitive invocations and calls
   from the exact graph. Verify ordinary descriptor state at each
   required transfer and normal exit. Do not claim that a program is
   native-admitted merely because its abstract proof passed.
4. Keep target-independent logical execution of this representation and
   the existing separately written ResourceProgram reference distinct.
   Compare their observations under the same externally supplied,
   admissible allocation-response schedules; never use proof summaries
   as the oracle for concrete effects.
5. Native lowering is a later consumer of the separately admitted
   representation. It must preserve explicit ownership moves, call
   packet roles, descriptor identity and ordinary cleanup exactly, and
   use only the permitted allocation/byte-storage helpers. Keep its
   build/entry API independent of the pure MIR and closed buffer
   profiles. Treat the runtime, backend and checked-translation layer
   as additional trusted components until their correspondence has
   been proved. A proof of contracts over ResourceProgram does not
   prove either the compiler translation or the storage implementation.

The target-independent stage can consume the abstract finite model
without native or external operations. The proved source route remains
proof-only until the corresponding ordinary observations are verified.
No changes to the existing native routes or to their public claims are
needed during this design stage.

## Independent tests and release criteria

Compare both reference and independently implemented representation
transitions, including exact byte values, capacities, identity
relationships and retirement rather than only function result:

| Test | Required observation |
| --- | --- |
| Two empty vectors, equal byte contents | Two distinct identities, no backing alias |
| Exclusive helper reserve on caller's empty owner, success and denial | Caller still owns same identity; exact capacity/prefix; denial unchanged |
| Successful grow of nonempty owner | Old initialized prefix unchanged, same identity, exact new capacity |
| Take, return same owner through nested calls | One owning slot at each boundary, actual original identity returned |
| Fresh helper return then drop/recreate | Fresh generation, no old identity revival |
| Shared alias pair | One live logical descriptor, coherent read observations |
| One taken plus retained/loaned peers, nested creation | Exact global peak, accepted four, no fifth |
| Borrowed mutation then caller reuses owner | Same descriptor, updated exact bytes, disjoint peers unchanged |
| Each failure and early return branch | Correct status, every owner accounted for, no normal leak |
| False postconditions, wrong provenance, wrong argument role, stale local | Reject before executable admission; source and independently forged typed inputs |
| Dead malformed op/edge, wrong result destination | Structural rejection even if no concrete path executes it |
| Numeric underflow/overflow or out-of-prefix index | No ordinary success or manufactured status edge |
| Zero capacity, full capacity, capacities 1/63/64 | Correct boundary statuses and prefix reads under both response schedules |
| Multiple sequential invocations | Fresh empty resource context each invocation; no retained state across entries |

Use the existing staged record-builder example and oracle as an
end-to-end acceptance workload after ordinary representation admission.
It must actually call reusable resource functions (not inline a fixed
main graph), exercise success and denied growth, transfer one owner
through a function boundary, and return a checked scalar or unit with
explicit cleanup. Repeat under varied valid response trees; an unknown,
unsupported or invalid path cannot be reported as a successful run.
Retain existing pure and closed-effect regression suites and independent
Lean ownership/identity frame laws. These tests are evidence for the
supported profile, not a universal proof of implementation correctness.
The next implementation milestone belongs to its own reviewed semantic
branch; no broader native execution, heap generics, host I/O, or other
features are admitted by this document.
