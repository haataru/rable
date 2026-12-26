# Proposed compositional owner application: bounded record builder

Design only. This is an application acceptance target for the
[owner-function source design](compositional-heap-owned-functions-design.md)
and [compositional heap-owner proof design](compositional-heap-proof-design.md),
not a new source grammar, proof token, implementation or execution claim.
It uses only local in-memory raw byte owners and ordinary scalar results.
No File, String, owning Result payload, general owner-generic container,
host I/O, native-machine assumptions or arbitrary pointer operation is
required in the first profile.

The purpose is to demonstrate reuse of actual owner-aware functions:
create data, grow storage fallibly, write exact initialized bytes, inspect
through shared loans and transfer ownership through a call. A monolithic
closed-main buffer fixture does not establish that composition works.

## Application data and contract

A small record stream contains a sequence of length-prefixed records.
The initial stream has one one-byte record, encoded as [1, 0x41].
Append a two-byte record, encoded as [2, 0x00, 0xff], if sufficient
contiguous capacity can be reserved. The raw payload includes NUL and
0xff deliberately; neither denotes an end marker or a UTF-8 property.
The final successful initialized sequence is exactly
[1, 0x41, 2, 0x00, 0xff]. Failure to grow must preserve the initial
complete record, not expose a partially written prefix for a new record.
No backing bytes beyond initialized length are part of either result.
This is a simple in-memory serialization format, not a file, socket
protocol or generalized variable-length writer.

The first accepted language slice uses Vec<u8> only, an explicit
per-owner proof capacity bound C<=64, at most four live logical owners
across caller/callee frames, checked nonrecursive acyclic function bodies
and unique owning authority per actual origin with no conflicting loans
(shared aliases follow the separately checked policy). The
ordinary reserve and push primitives keep their existing meanings:

- Reserve takes an absolute target capacity (not additional bytes).
  If target<=old capacity it succeeds without changing any contents,
  capacity or identity. Otherwise a legal positive growth may succeed
  (capacity becomes target, initialized bytes unchanged) or be denied
  (everything unchanged).
- Push appends exactly one byte iff initialized length is below capacity.
  It does not allocate or silently grow. A full buffer deterministically
  returns false without modifying its prior bytes.
- Empty logically creates a new owner identity with length/capacity 0;
  physical empty sentinels are not identity equality. No source-visible
  address or token comparison is introduced.
- Treat denial in the allowed domain as an ordinary typed false result,
  not a panic, implicit retry or error-as-empty result. Written bytes
  and identity claims must be checked independently on both outcomes.

The narrower capacity bound is an admission proof assumption, not a
change to the global existing primitive/native capacity semantics.
There is no need to test host allocation or real file content for this
application.

## Reusable owner-function contracts

The following are proposed semantic signatures only, pending the
resource-source interfaces. Each resource-profile helper explicitly
declares the agreed Alloc effect (including shared inspection, which
does not itself allocate). The notation id, cap and P describes
non-executable snapshots, not copyable source fields.

| Helper result / input transfer | Required relational postcondition |
| --- | --- |
| make() returns Vec<u8> | A fresh logical identity distinct from all live and retired caller lineage; cap=0 and P empty. No other owner allocated or modified. |
| reserve_to(exclusive Vec, target) returns bool; requires target<=64 | Same input origin; exact old P and length on both statuses. If target<=old cap, true and same cap. On successful growth cap=target. On denial false, same old cap. All disjoint peers unchanged. |
| push_byte(exclusive Vec, byte) returns bool | Same origin and capacity. True iff old length<old cap, P'=old P ++ [byte]; otherwise false, P'=old P. No hidden reserve. |
| initialized_len(shared Vec) returns u64 | Exact old initialized length. Identity, cap and complete P unchanged; shared loan ends on return. |
| byte_at(shared Vec, index) returns u8; requires index<initialized length | Exact old P[index], not an element of spare capacity. Full owner frame. |
| pass(by-value Vec) returns Vec<u8> | Exactly the moved input origin, cap and P; no creation of a fresh replacement. The consumed caller binding is still unavailable. |

The initial profile returns scalar bool/u64/u8 or a single linear owned
value, not an owning Result wrapper. A bool reserve/push result is the
actual failure boundary. The application returns a small scalar
classification after explicitly disposing of all owners. Future richer
typed errors must not be encoded as hidden owner flags or copyable
payloads in this first profile.

A current or old initialized index requires its own definedness proof.
Old snapshots may reason about a moved owner but are not executable
loans or duplicate resource authority. Fresh/same-owner results are
proven by the checked resource signature/lineage, not a source integer
or comparison of length and bytes. A summary with no promise about
content does not permit the caller to assume content is unchanged.

## Stage A: ordinary caller composition

The first acceptance program composes the above reusable calls from a
closed entry. No nested mutable-parameter forwarding is needed. It
keeps one independently owned peer buffer live during moves and
borrowed operations to exercise cross-frame preservation.

1. Make a journal and reserve absolute cap 2. Denied initial reserve
   disposes of that still-empty owner, returning preparation denial.
2. On successful reservation call push_byte with 1 and 0x41. The two
   available slots make both pushes feasible and necessarily true;
   observe exact initialized length and the two bytes through shared
   inspectors. The two-byte complete original record is established.
3. Make the independent peer, reserve absolute cap 1, and push 0x7f.
   Denied peer reservation consumes both created owner identities before
   returning a separate preparation outcome; the already initialized
   journal is unaffected.
4. Attempt one additional push into the full journal before increasing
   capacity. The result is false, with cap 2 and length 2 unchanged;
   the attempted byte is not stored. This is full-capacity failure,
   not allocator denial.
5. Transfer the journal by value through pass, receiving it in a new
   owner binding. Observe the same origin and exact original record,
   with the unrelated peer still live and unchanged. The old journal
   name cannot read, reserve, move or drop even when the new owner has
   the same bytes. An optional second pass exercises transitive
   same-origin transfer; it does not increase global live-owner count.
6. Reserve absolute cap 5 for the entire next record. On denied growth,
   inspect the exact preserved two-byte record and peer; dispose of both
   resources and report growth denial. No new payload byte has been
   published and no attempt is silently retried.
7. On successful growth, all three record slots are now available.
   Invoke push_byte with 2, 0 and 255, check the exact five-byte
   initialized result using shared helper calls, and check the unchanged
   peer marker. Explicitly dispose of both owners and report success.

Suggested ordinary application result codes: 42 success, 20 initial
journal reserve denied, 21 peer reserve denied, 22 record growth denied.
An internal frame/contents mismatch or impossible post-reserve push
failure must be excluded by proof; it is not an allowed normal outcome
merely because the branch can clean up. Each partial preparation
failure consumes exactly the owners created on that branch. Reserve
and push helper booleans are checked in their own caller states rather
than inferred from the final application status.

The successful final bytes are a valid concatenation of the original
records under this simple format. A growth-denial exit preserves exactly
the previous valid stream before disposal. The application does not
claim a persistent journal, transactional filesystem or unbounded
variable-length record encoder.

## Stage B: reusable transactional append, when admitted

Once the necessary multiple-operation borrowed-formal proof is admitted,
factor step 6/7 into an ordinary append_pair(exclusive Vec, first:u8,
second:u8) helper returning bool. It may first call the existing reserve
and push primitives directly on its borrowed formal, which requires no
nested user-defined forwarding. Only a later separately checked
borrow-forwarding substage should implement it by calling the reusable
reserve_to and push_byte helpers on that formal.
This later source design requires prior-state length+3<=64; its full
summary is:

- Same destination identity on all returns. On true, P'=old P ++
  [2, first, second], length'=old length+3, capacity' is the maximum
  of old cap and the checked absolute target old length+3.
- On false, destination identity, old capacity, old initialized length
  and every old byte are exactly preserved. A false result can occur
  only when required growth was denied. If capacity was already
  sufficient, reserve succeeds without an allocator outcome and all
  three pushes must succeed.
- All source/peer owners and caller frames outside the exclusive
  actual remain exactly unchanged. The helper does not allocate a
  second owner or terminate the caller's owning authority.
- Reserve the complete record before publishing any of its bytes.
  A sequence that first writes the length byte and later attempts a
  fallible reservation does not establish the failure-frame contract.

The caller then chooses two record payloads or retries only if its
own explicit semantics allow it. No retry is implicit. This is a
stronger reusable abstraction than merely checking a collection of
primitive statuses in the entry. The baseline acceptance remains Stage A.
Do not require the nested-helper form before its mutable-parameter
forwarding rule is checked; the direct primitive body also needs its
actual exact multi-operation proof.
No more powerful allocator, generic sum or String contract is assumed.

## Practical acceptance matrix

| Case | Expected exact observation |
| --- | --- |
| make twice; both empty | Distinct fresh logical identities even with identical empty states; no additional live alias. |
| Shared inspector at index 0 after reserve but before push | Reject missing initialized length proof, even when cap is positive. |
| Reserve equal/smaller target on nonempty buffer | True; cap and prefix unchanged; no allocation fork. |
| Initial reserve denied | Empty owner retained until explicit disposal; no push or peer created. |
| Peer reserve denied after journal prepared | Journal still [1,0x41], peer empty, both consumed, separate status. |
| Full push on first record | False; exactly the original length/cap/prefix; no reserve or extra byte. |
| pass with an unrelated peer live | New owner place has exact moved identity/cap/prefix; old place dead; peer unchanged. |
| Record-growth denial | No byte of next record published; cap2, length2, [1,0x41] unchanged; all owners consumed. |
| Record-growth success | Cap5, exact [1,0x41,2,0,255], peer [0x7f], explicit cleanup. |
| Later append helper with spare capacity | True without allocator fork; old prefix preserved and exact new record. |
| Later append helper at old len61 and cap64 or target64 | Exactly three available slots, no write past cap; success or legal growth denial as appropriate. |
| Later helper precondition old len62 or cap target65 | Reject unsupported bound or failed precondition, not silently clamp/truncate. |
| Arbitrary payload pair (including all-zero and all-255) | Exact two initialized payload bytes appended in order independent of previous contents. |

The reference schedule should enumerate denial at each genuinely
fallible reserve site and no invented denial on non-growing reserves.
Compare every exact prefix, count, cap, logical owner origin, frame
and cleanup event at call boundaries and transfers, not only the
final integer. The proof should quantify over arbitrary permitted
entry contents and payloads, with explicit typed bounds, rather than
verify only this example's byte constants. Main fixture uses a small
number of live states and call sites. Larger capacities or deeply
nested calls stay within the separately specified proof/resource budgets;
the acceptance test is not a request to increase those budgets.

### Negative and mutation matrix

- A make helper returning an old/borrowed owner despite fresh
  provenance; pass helper returning a fresh copy or another identity
  despite equal bytes; duplicate by-value use after the transfer.
- Drop, move or return a borrowed owner; write through a shared loan;
  erase an exclusive owner from its caller frame; forgotten consuming
  drop on any ordinary early exit.
- Same origin passed to conflicting shared/exclusive or two exclusive
  actuals; use of a moved argument during evaluation of another;
  reference returned or stored as a value; copied owner-bearing result.
- A reserve summary that promises changed bytes or increased capacity
  on failure; a push summary claiming success when full, preserving
  only length but not old prefix, or returning success with wrong byte.
- Read based on capacity instead of initialized length; unguarded old
  index after a transfer; treating an old snapshot as an executable loan.
- Missing/false effect signature, recursive cycle or unsupported loop,
  bound >64, exceeding global live-owner budget in suspended frames.
- In the later append helper, write a prefix byte before fallible
  reserve; use a weakened/no-op frame to claim complete old records;
  skip failure cleanup or call an unverified summary.

The typed ownership checks and proof/refutation tests should isolate
these independently. A failed or unknown obligation is never a valid
resource summary. A malformed graph that coincidentally returns the
same scalar code does not establish the required owner identity,
sequence or exact frame.

## Later text composition, not first profile

After reusable linear owner return/move and borrowed mutation work,
the analogous text application can consume a raw field into a
String-or-original-Vec result and append a successfully validated field
to a destination String. Exact UTF-8 validity, same-origin variant
transfer and transactional append denial must remain separate
obligations. That later step should preserve both field data and the
destination's old initialized sequence on failure; it must not be
implemented with unchecked retagging or a duplicate owning payload.
This raw record-builder fixture avoids assuming any of those later
features or adding file/host behavior.


The repository fixture now passes the separate proof-only command `rable verify-resource tests/spec/resource-record-builder/future-main.rb.txt --json`. The command reports proof verification, not executable admission: `proof_verified: true`, `execution_supported: false`, `admitted: false`. All eight abstract schedules match the independent logical reference. Ordinary `build` still refuses this profile.

## Private compiled and controlled test fixture

The exact closed journal (not a general resource program) also has a
[private compiler fixture](../compiler/rable-codegen/src/closed_resource_fixture.rs).
It consumes the sealed preparation of the same proved source graph and
derives its calls, explicit moves, loans, retirement, and byte-storage
operations from that graph. A separate bounded x86 model checks the
actual call/return frame cells, opaque handle identities, live-owner
coverage and observed transfers, allocation outcomes, initialized
prefix bytes, and explicit cleanup against every event of the independent
source reference. All eight finite allocation schedules are exercised;
missing required responses, a supply beyond the schedule bound, another
proved graph, and a false contract are negative cases.

The [private physical regression](../compiler/rable-codegen/src/closed_resource_fixture_native.rs)
requires those literal/source/model comparisons on the same retained ELF
before it may start a controlled child. One Linux x86-64 run of revision
`53ab3ca` observed ordinary result 42 and allocation-denial results 20,
21 and 22; the first-positive denial (20) occurred with a child address-space
limit of 196608 bytes (192 KiB). These are actual process observations
with exact unchanged artifact, empty stdout/stderr and untouched input.
The address-space sweep is bounded and does not inject synthetic
allocation replies into a real process. The full identity, memory,
and frame event trace is model evidence, not an observed host syscall
or ownership trace.

This remains a fixed, private test-only route. It does not expose a
resource executable build command, admit other resource graphs, or prove
general compiler/runtime correspondence. The proof-only CLI continues to
report no executable admission; the ordinary build profile and public
resource limits have not changed.
