# Proof composition for a bounded read-only file validator

Design only. The existing closed file proof enumerates a single positive
one-byte transfer and two consuming close statuses. It is not a proof of
repeated, bulk or cyclic file reads. This design specifies the next separate
proof gate that could admit the application in
[file-validator-profile.md](file-validator-profile.md) using the typed operations
in [file-capability-language.md](file-capability-language.md).

## Proof-facing graph and trust boundary

Use a distinct checked plan and a distinct opaque verification token; neither
the existing `VerifiedFileBuffer` nor `VerifiedBulkStreamLoop` token authorizes
this graph. The typed plan must come from checked source, not a match on the
function name, a substituted canned program, or unchecked assertions that the
program has the intended shape. The source subset is intentionally closed,
one entry, no parameters, one physical File slot, three distinct physical
byte-owner slots (path, main, probe), no stdin/stdout or external effects
other than the already modeled allocation and read-only file primitives.

A first implementation may restrict the *source construction* of the path to
an explicitly bounded literal sequence, with the actual checked reserve and
push operations. Distinguish that construction bound from the raw path
policy (1..4095 bytes with no NUL) and the application policy (also valid
UTF-8). No arbitrary argv path or path confinement is inferred. Keep the
actual path bytes, capacity, fallible allocation and cleanup in the proof;
a failed path reservation, or checked push failure, returns primary 5 before
opening anything. For an exact successful reservation of a known literal
length, each subsequent push is provably successful. If a checked guard is
retained, still bind its failure edge and cleanup. The path-valid query must
check the exact completed prefix immediately before the open; no preceding
mutation or stale scalar can authorize another byte sequence.

The independent Lean relation in
[FileValidatorModel.lean](../formal/lean/FileValidatorModel.lean) starts with
initialized path bytes. It independently proves the loop/terminal and cleanup
relation, but its initial state and path cleanup timing need not match a
source path allocation failure or a source program that drops the path as
soon as open returns. Those are additional explicit proof obligations in
the typed plan, not implied by the Lean application theorem.

The structural checker must bind all role IDs, typed local/scalar kinds,
initialization, exclusive call-local loans, exact File live state on every
edge, distinct successors, and resource state at each join. It must reject
additional cycles/operations, mixed effect profiles, and unsupported
invariant or contract clauses. An independent proof binding must inspect
the actual operations and successors and establish that the graph encodes
the following relation. Checking the structural shape alone never constructs
a proof token. An unexpected status, impossible host count or invalid
token belongs to the abnormal boundary, not the ordinary result relation.

## Symbolic state and invariant

At the main header, abstract state is:

- `F`: the same unique live read-only File identity from the sole successful
  open; no preexisting or subsequently escaped file token.
- `M`: unique live raw-byte owner, exact capacity `N`, initialized prefix
  `P`, length `n = |P|`, where `0 <= n <= N <= 4096`.
- `U`: a distinct live raw-byte probe owner, exact capacity one,
  initialized sequence empty. No alias with `M` or `F`.
- `P = concat(acknowledged main Data chunks)`; let `r` be the count of
  prior positive main reads, all of which returned Data, with
  `0 <= r <= n`. No EOF or error has occurred.
- All source scalar state needed to choose the terminal result is initialized:
  e.g. if using the draft `complete`/primary variables, `complete=false`
  and primary is the default ReadError (2) at the active header.
- With all prior responses Data, the abstract cursor is known to have
  advanced by `n` bytes since open. On ordinary read error the cursor becomes
  unknown. No post-error read is allowed and no property requires the host
  file contents to be an immutable snapshot.

At initialization perform successful path creation, valid application check,
open, and exact reservations (main N, probe 1). The zero-capacity main
sentinel is an ordinary success without a positive allocation. Each denied
reservation has a separate exit relation; it leaves the created owner
unchanged, consumes every created buffer and consumes the open File exactly
once for either close status, with no read. Open denial creates no File and
must not close. The application rejects invalid paths before open; a raw
invalid pathname cannot occur on the validated opening edge.

## Main transition

Reuse the replayed linear obligations from the
[bulk stream rule](bulk-stream-loop-profile.md). That local arithmetic rule
already proves positive exact remaining-byte requests, nonempty arbitrary
partial counts, prefix extension by the same fresh sequence, capacity and
request bounds, and a decreasing natural variant. Its transfer must be
explicitly bound here to the File read primitive, which adds the File
lifecycle and probe preservation frame.

For the header guard `n < N`, let `q = N - n`. Prove, before the call,
`0 < q <= capacity(M)-len(M)` and that the subtraction fits u64. No
successful transfer assumes `actual=q`. The complete ordinary host split is:

| Response | Actual/status | Exact state relation | Successor |
| --- | --- | --- | --- |
| Data(Q), 1 <= k=|Q| <= q | k / 0 | main=P++Q, trace appends the same Q; n'=n+k, r'=r+1; cap and all identities unchanged, U empty | header |
| EOF | 0 / 1 | P unchanged, r'=r+1; F remains live; U unchanged | terminal classification |
| ordinary read error | 0 / 2 | P unchanged, r'=r+1; F remains live with unknown cursor; U unchanged | terminal read error |

Checked addition proves `n+k <= N`, `r+1 <= n+k`, u64 fit, and
`N-(n+k) < N-n`. The only recurrent edge is Data. At terminal main EOF or
error the prefix length remains below N, and `r'=r+1 <= N`; no probe is
permitted there. EOF/error cannot spuriously become a new Data edge.
The frame includes all byte and file identities, initialized peer contents,
and logical capacities. The raw uninitialized tail is not an observational
frame and may have changed on a failed native read.

Use an arbitrary typed byte sequence `Q` with constrained length, not an
opaque *count* detached from its bytes. The buffer extension and the
acknowledged trace extension must use precisely the same Q. At the head the
whole prior P is arbitrary, so induction covers all finite returned schedules
without enumerating 256^N possible sequences. A failing arithmetic
certificate, unsupported relation or exhausted checker budget is Unknown.
Do not treat samples or a missing solver counterexample as a proof.

## Positive terminal probe and classification

Guard false and the header invariant give `n=N`. The distinct U still has
zero initialized bytes and capacity one, so exactly one positive request of
1 is legal. The call uses F and U, never F and M. Its entire response split is:

- Data(q), |q|=1, actual=1/status=0: U becomes q, P unchanged; primary=4.
- EOF, actual=0/status=1: U and P unchanged; classify P.
- ordinary error, actual=0/status=2: U and P unchanged; primary=2.

On this path `r <= n=N`, so `r+1 <= N+1 <= 4097` fits u64.
Replay the arithmetic certificate for this extra probe obligation separately
from the main recurrence. This proof includes N=0: the main body is
infeasible, U still requires its own reservation and the single positive
probe. In particular a zero-length read cannot stand in for EOF.

For an observed EOF on either allowed terminal edge only, the typed
`Utf8Valid` operation denotes the strict scalar grammar on the whole exact
initialized P, not on the last chunk or allocation slack. Symbolically
partition the state on the proposition ValidUtf8(P) and its negation;
derive primary 0 iff it holds, primary 1 iff it does not. This is a
relational result proof of classification, not a decision about an unknown
file's content. The accepted primitive semantics must be the same strict
UTF-8 predicate that the proof and independent grammar model define,
including NUL data bytes, shortest encoding, scalar range, no surrogate
code points or truncated final sequence. It is not legitimate to assert
that arbitrary P is valid or to trust an unchecked scalar Boolean.
An incomplete multibyte scalar within an intermediate chunk does not imply
invalidity of the final concatenated P.

Data on the probe fixes primary 4 without decoding P or q, including if
P is invalid. Ordinary read failure fixes primary 2 without a validity
claim, regardless of earlier data. No post-terminal request or retry.

## Consuming close and exact postcondition

Every ordinary path that obtained F must consume it once using FileClose,
whether the primary result is 0, 1, 2, 4 or 5. The ordinary close outputs
true/false both retire the same unique File identity; no second close or
read is permitted. Preserve the exact primary classification, full
acknowledged trace and main/probe prefixes in the observation relation
before destruction. The actual scalar result must be 7 when close reports
false, otherwise exactly the primary. Early invalid path (6), path
allocation denial (5) and open denial (3) have no live File and no close.
All logical buffer identities created on the path must be consumed
exactly once; no resource is allowed to escape a normal return.

The explicit postcondition must bind the actual exit value to that ordered
classification relation and assert the empty resource state. The proof
must inspect the actual return operands and close-dependent branches;
`result<=7` is insufficient. Unsupported postconditions, inexact role/ID
references, wrong edge assignments and missing cleanup reject the plan.
If the typed source contract uses specific ghost predicates for exact
classification, they are legal only in this separately checked profile,
with the meaning above, not magic terms that evaluate to the program's
unverified return value.

## Budgets, observations and admission

The proof certificate has a finite static number of symbolic obligations;
the size is determined by the bounded typed graph, not by N concrete
iterations. Reuse existing linear certificate bounds and the agreed
maximum N. A bounded literal-path construction has its own explicit
static size/byte-work budget. Do not silently relax the existing closed
one-byte path count, step or memory budgets to admit this cyclic graph.
All count and frame relations are checked; a symbolic arithmetic unknown,
unsupported graph or excessive source/plan/certificate size rejects
admission. There is no unbounded proof work due to a malformed plan.

A successful token binds the exact immutable typed plan, including actual
literal path bytes (and checked construction), N, distinct slot IDs, role
mapping, source effects, invariant and variant clauses, postcondition
clauses and graph operations/edges. It authorizes only this specific
lowering. The symbolic observation *relation* quantifies over all normal
host responses; it is not a finite list of all possible file contents.
An independent concrete reference can evaluate bounded provided schedules
that record exact open outcome, requests/counts/statuses, concatenated
prefix, probe contents, primary classification, close status, and final
cleanup. Compare every field on each selected schedule, not merely the
exit code. Incomplete/absent schedules, impossible count or violated
range are not ordinary accepted results. Concrete schedule comparisons
are independent checks of the rule, not a substitute for universal
induction and not a native-equivalence theorem.

The modeled host contract remains that of the private read-only runtime:
fresh, initially empty serialized/nonreentrant private table; one static
open; valid raw content can open or fail with code1, invalid raw content
returns3 only outside the successful application gate; quota or serial
exhaustion code4 is impossible in this first profile and must fail closed
if observed. File data can differ from one invocation or one read to the
next under external mutation. Positive EOF observes the current stream
position; it does not prove a stable file snapshot. Host error preserves
only the initialized logical prefix, cursor unspecified; close error
consumes the capability. No wall-clock termination, filesystem confinement,
adversarial namespace protection, totality or native compiler correctness
claim follows. Optional native file linkage and a separate decoded/reference
validation must remain explicit.

## Required adversarial proof tests

- Refute a main request of zero, off-by-one or capacity instead of remaining;
  actual update by request instead of count; wrong status branch or omitted
  EOF/error; back edge on EOF/error or nondecreasing measure.
- Reject alias between main/probe/path/File roles; probe to main or with
  capacity other than one; probe after terminal main response; extra probe
  on full; read after close; stale file from Err arm.
- Reject lost/duplicated Q to either prefix or trace; mutation of main on
  probe/error; checking partial bytes or the wrong owner for UTF-8;
  classifying an error as EOF; classifying oversize as invalid UTF-8.
- Reject missing/wrong invariant clauses; result predicate referencing
  the wrong resource; substituting result range for exact postcondition;
  close false not overriding the primary, or skipping/doubling close;
  path construction failure falling through to open.
- Check zero, one, short, maximum bound; exact fill then EOF/data/error;
  one-byte partial chunks and all chunk widths through the maximum;
  split/overlong/truncated/surrogate/out-of-range UTF-8; both close outcomes;
  denominator count cases r=0, r=n, r<n; source graph mutation with same
  marginal exit values but wrong effect order.
- Independently replay the nonvacuous general arithmetic obligations:
  feasible positive Data and terminal cases, including `N=4096`;
  a full header at `N=0` must not require an impossible positive main
  response. The generic universal implication is instantiated at N=0
  with no claim that its inactive Data premise is feasible there.

These gates establish a narrow source/application-oriented correctness
claim relative to the modeled I/O primitives. General effect loops, multiple
File objects, arbitrary contracts on arbitrary files, argv, other filesystem
operations and proof of Cranelift remain separate work.
