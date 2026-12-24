# Proof obligations for owning results and read-only files

Status: proof-rule design only. These are separate extensions to the existing
closed byte-buffer and stream-loop profiles. They do not admit a source
construct, open a host object, or extend a native proof token. The relevant
source ownership and ABI designs must be integrated and tested before any
of these rules can authorize a program.

## State and trusted boundary

Use a typed symbolic state

    (bindings, buffers, files, loans, trace, counters)

with unique logical identities. A live buffer records its opaque allocation
identity, owner kind (Bytes or Text), logical capacity C and exact initialized
sequence P of length L, with 0 <= L <= C <= the profile capacity bound. Text
additionally requires strict UTF-8 of P. Spare capacity is not initialized
data. A live file is a different typed resource: a fresh read-only file
identity, never a buffer identity, integer, descriptor or address. Neither
identity namespace may wrap, recycle a retired identity or be exposed as an
ordinary scalar. Physical identity and storage are stable across logical
ownership moves. Lexical scopes and live loans determine the authorized
access path.

Separate three claims:

1. Structural checking establishes live typed bindings, ownership-consuming
   edges, permission to read/mutate a place, and cleanup at every normal
   return. It is not a proof of a UTF-8 predicate, partial transfer or
   ordinary-return contract.
2. Proof checking establishes exact operation relations and frames under all
   allowed normal host outcomes. A symbolic sequence variable denotes the
   actual initialized bytes, not a length-only surrogate. An unproved
   predicate or inconclusive numeric implication is unknown, not false.
3. Native and reference-model correspondence must be checked independently.
   Private token encoding, syscall results, host object identity, stable
   namespace and non-reentrant entry are assumptions at that boundary, not
   theorems furnished by a source-level resource type.

## Consuming UTF-8 Result

The proposed immediate conversion and exhaustive match has a particularly
narrow resource invariant: both variants retain the same single preexisting
allocation. Source consumes its old Bytes binding and, conceptually, holds
that sole capability inside one linear wrapper. No ordinary operations,
borrowing, mutation or observation intervene before the consuming match.
Exactly one branch then exposes its payload; the old name and wrapper are
unavailable. The initial typed effect CFG fuses these two source operations
into a terminator:

    TryIntoText(owner, ok_block, err_block)

The lexical source checker, not a detached runtime scalar, establishes the
consumption of the wrapper and the original binding. For a live unloaned
Bytes owner with identity i, initialized prefix P and capacity C:

| Edge | Exact guard | Owner state after |
| --- | --- | --- |
| Ok | UTF8(P) | same i, Text, same C, same P |
| Err | not UTF8(P) | same i, Bytes, same C, same P |

All other buffers, file owners, loan state outside the consumed binding,
scalars, allocation freshness and external effects are framed. There is no
allocation, copy, free, host response or user-visible integer tag. Empty P
is valid. Invalid UTF-8 is an ordinary Err, not a proof failure, unlike the
proof-required infallible IntoText. A malformed owner or wrong kind is a
structural/proof rejection, not an Err conversion result.

For the existing exact closed CFG proof, independently scan the present
initialized prefix with the strict byte grammar, charge L to the existing
path-work bound, and follow exactly the selected branch. Do not consult a
prior stored validity flag. A future symbolic proof must consider both
guarded edges when validity cannot be established; eliminating a branch
requires proof of its infeasibility, not a sample result or an Unknown
solver answer. The UTF-8 predicate must be tied to the exact sequence
version after preceding writes.

On entry to each match arm only its active typed owner is available.
Native retagging keeps the exact owner token; no separately movable payload
slot exists. Normal return must consume the payload (or perform a separately
admitted ownership transfer); a branch cannot leave a hidden wrapper or
forget an owner. Exact kind joins are required even if one branch appears
unreachable syntactically under a particular sample. This rule does not
admit arbitrary generic owning sums.

### Tests required

- Empty, valid multibyte and invalid/truncated UTF-8 select the correct edge;
  inspect exact identity, capacity, initialized prefix and unaffected peers.
- A prior valid query followed by invalid raw mutation, and the converse
  repair, must select based on the new bytes.
- Successful and denied initial allocations choose validity of the *actual*
  prefix; a failed attempted append cannot insert a fictional invalid byte.
- Err retains the original byte owner and permits ordinary raw mutation;
  Ok permits only the Text operations admitted in the profile.
- Reject copy/second match/old binding reuse, invalid owner or same successor,
  wrong arm capability, omitted cleanup, owner-kind join disagreement,
  stale validity metadata and an incorrect return contract on either
  feasible branch. Exhausted scan/exploration budget is incomplete.
- Compare independent reference, decoder and native observations of both
  tags, full exact prefix and stable physical token; process exit alone
  cannot establish the frame. An unexpected native UTF-8 query status traps
  rather than fabricating a normal Err.

## First read-only file capability

This proposal concerns the **append-to-spare** reader, not the earlier hosted
Rust prototype that overwrites part of an initialized destination slice. Those
are distinct memory relations and must remain distinct IR operations.

### Open

A read-only path operation takes a valid live path owner under shared access
and copies its initialized prefix into an internal call-local path
representation. No source-visible pointer or descriptor is produced. Check
the exact path range and profile byte-length limit (initially 1..4095), and
reject embedded NUL. If the eventual source restricts paths to String,
strict UTF-8 follows from its typed content invariant; do not silently
assume that all byte paths satisfy that invariant.

For admitted path inputs, host/resource denial is always a possible normal
outcome. On successful open, create one fresh live read-only file identity
in the designated owning success arm. On failure, return a documented
ordinary error and create **no** file capability; the path owner and its
bytes, every existing resource and counter remain framed except the
specified I/O observation and result. If invalid path syntax is defined as
an ordinary error, it must have the same no-file frame and no host open
attempt. An invalid resource handle or type remains a proof rejection.

A closed-file identity is retired forever. Reopening the same name or
reusing a native descriptor value creates a different logical capability.
Opening the same name twice does not imply shared logical identity, known
file offset or immutable file content. A native slot quota is a modeled
resource denial, not a proof-engine resource limit. No implicit successful
open, library-private descriptor, permission analysis or path-confinement
theorem is supplied by the proof rule. The agreed narrow regular-file and
host namespace assumptions belong to its runtime specification.

If source exposes an owning Result, the success arm owns exactly the new file
identity; the error arm owns none. This is intentionally different from the
UTF-8 Result, whose both arms own the same existing allocation. A linear
sum checker must not assume identical owner sets in both arms. A failure
after an internal open but before source capability publication requires
runtime cleanup; it cannot grant an untracked source handle.

### Read exact initialized prefix

For file F under the appropriate exclusive synchronous read capability, and
byte owner B with exclusive spare-range access, write the pre-state as

    F live, B = (identity i, Bytes, capacity C, prefix P), L = |P|
    0 <= L <= C <= profile bound
    0 <= requested <= C-L

The arithmetic is over mathematical integers with representability checks
for executable operands and non-wrapping additions. In the first bulk
reader, a positive request is additionally constrained by the model's
per-operation transfer bound. Source cannot address uninitialized bytes by
raw pointer. No file read directly appends arbitrary bytes to a Text owner
without a separate invariant-preserving proof rule.

| Response | Numerical relation | Initialized prefix |
| --- | --- | --- |
| Positive Data | 1 <= actual <= requested; arbitrary byte sequence Q, length(Q)=actual | P followed by exactly Q |
| EOF (positive request) | actual=0 | P |
| Ordinary read error | actual=0 | P |
| Empty request | requested=0; actual=0; no host read issued | P |

The destination identity and capacity are unchanged. The source file
capability is still live on each of these ordinary responses. Other buffers
and files are unchanged. The read observation records the exact file identity,
request, status and acknowledged byte block (if any), correlated with the
actual program return value. A positive Data result grows initialized length
by exactly actual, **not requested**. Error/EOF neither initializes spare
bytes nor destroys already initialized content. Empty request is not an EOF
claim and does not consume a dynamic host-request count.

A bounded loop may use the established bulk invariant scheme: all previous
continuing responses carry at least one byte, the byte count is the actual
concatenation length, requests <= length, limit N <= C, guard length < N,
positive request <= N-length. The normal response count is independent of
the requested count. On each successful recurrence length strictly increases,
and N-length is a natural decreasing measure conditional on the host call
returning. EOF/error increments a positive request count once and must exit
through an ordinary checked cleanup path. No assumption of future EOF,
eventual progress, retry, or full reads is admitted.

The logical state need not model a raw file offset. If an offset is later
specified, advance it by the acknowledged positive actual count only under
the stated host relation. In particular do not assert that a host read error
preserves the underlying OS offset; it preserves the source buffer prefix.
Record only the acknowledged observations, not a theorem about externally
mutable file contents.

### Close

A close of a valid live read-only capability consumes that identity exactly
once on **both** ordinary results: success and a documented host close error.
Every later operation on that retired capability is invalid; a close error
does not restore it or authorize a retry. No implicit close from a dropped
scalar tag or unrelated buffer. An invalid, stale or wrong-kind capability is
a structural/proof rejection. The native runtime's impossible status, token
mismatch or process fault is abnormal, not a normal host read/close error.

On all normal returns, including open denial, EOF/error, early return and
close error, every file-local capability that was actually created and every
buffer owner must be accounted for. If returned owners are not yet admitted,
all must be consumed. A success-only precondition cannot excuse a normal
failure arm's omitted close or drop. File cleanup and buffer cleanup are
separate lifetime obligations.

### File proof-checking plan

- Introduce distinct typed file places and consuming open/match/close events,
  with structural ownership events derived from actual resolved operations.
  Compare live resource sets and kind at merges. No general file-descriptor
  integers, implicit destructor, escaping cap, or writable file feature.
- Define generated edge relations (not caller-provided frames), assign a
  fresh logical identity only on successful open, and verify exact identities
  of all unchanged resources. Carry active variant/ownership information into
  match arms; consume the wrapper before exposing its payload.
- Reuse the independently replayed arithmetic certificate infrastructure for
  positive request, spare-range bound, actual transfer count and total fit.
  Sequence append is checked against the exact shared fresh byte-block term,
  not separate unconstrained 'input' and 'buffer' terms. For symbolic traces,
  verify all response classes; do not unroll arbitrary byte counts or prune
  incomplete queries. Keep future proof-token, IR and model versions distinct.
- Require the independent interpreter to report actual response count, byte
  prefix, resource identity and normal/abnormal/incomplete exit. Compare
  correlated observations, not marginal sets. Native controlled tests use
  ordinary caller-selected local files, with no external data discovery or
  claims about concurrent namespace mutation.

| Boundary | Positive and adversarial checks |
| --- | --- |
| Open and frame | Existing regular file opens with fresh identity; host denial, invalid path, quota failure and post-open validation failure leave no new source file. Path and peer bytes unchanged. |
| Separate identities | Buffer/token confusion rejected; close + reopen is fresh even if the native OS descriptor is reused. Two readers do not alias ownership merely by choosing the same path. |
| Partial data | Exact successful count shorter than requested; append that Q once, preserve all old bytes and peers; reject requested-count increment, wrong byte order, malformed >requested count. |
| EOF, error, empty | No prefix growth or fabricated bytes; empty request has no host request, nonempty EOF/error each count once. No unwarranted file-offset frame on error. |
| Lifetime | Owner only in active success variant, no copy/re-match; reject use after close, second close after ordinary error, wrong resource kind, missing close in either normal branch, or implicit cleanup from an error scalar. |
| Proof limits | Budget/unknown solver result, missing response class, mismatched frame or typed plan, unsupported source and stale proof token never authorize native output. |

The operation and proof-rule tests belong in the resource-specific crates,
with full independent integration only after source, typed ownership,
proof, reference and native agree. These proposed rules intentionally do
not admit generic owning Result, file write, file-descriptor APIs, general
filesystem reasoning, or an end-to-end file-program theorem.
