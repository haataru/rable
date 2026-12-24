# Application acceptance specification: bounded UTF-8 input

**Design and independent test oracle only.** This does not admit a source
program, effect loop, bulk operation, or native executable. It supplements
the [symbolic effect-loop RFC](effect-loops-rfc.md), keeping the current
closed one-byte examples and their acceptance suites unchanged.

The intended future application reads a bounded byte stream, distinguishes
a complete UTF-8 encoding from malformed or oversized input, and reports a
one-byte result. The application never stores an over-limit probe byte,
does not retry a host error silently, and releases every input buffer on
ordinary exit. A host operation may block; these bounded-request
properties are conditional on invoked operations responding.

## 1. Initial pilot, before application output

Align the first symbolic loop with its narrower proof boundary: one
Vec<u8>, capacity N in 0..64, a single pre-reserve of N, one dynamic
read loop and no writes. At positive-capacity allocation denial, return
AllocationDenied with no requests. Capacity zero uses the empty sentinel
and no allocation syscall. The loop reads at most N bytes and stops at
exactly N. EOF and read failure both increment the attempt counter;
the destination byte is canonically zero on those responses and is not
appended. The four ordinary terminal reasons are:

| Reason | Required input observation |
| --- | --- |
| BoundReached | Exactly N accepted bytes; a full buffer has not been probed again. |
| Eof | Host EOF occurred before N accepted bytes, with no appended byte. |
| ReadError | Host failure occurred before N accepted bytes, with no appended byte. |
| AllocationDenied | Initial positive reservation failed, no input requests. |

For a pilot that reaches N, even if a known fixture has no further input,
one cannot conclude EOF, overflow, or whole-input UTF-8 validity. On EOF
the oracle can classify the observed prefix with an independent strict
UTF-8 decoder; this is a reference annotation, not an additional pilot
proof obligation. Bytes of malformed UTF-8 are ordinary valid raw input.

At each loop header on the admitted reserve-success path, require:

- Initialized extent equals the number of successful data replies already
  accepted; it is at most N, and the checked capacity is N.
- The initialized bytes equal exactly the data responses in order, not
  zero-filled capacity or a prefix of assumed future data.
- The unique owner is live, with no outstanding escaping loan. The active
  loop header has accepted=counted successful reads; there has not been
  an EOF or error on a previous iteration.
- Attempts counts actual requests, including the terminal EOF/error.
  A back edge is possible only after a successful byte read and append.
  The guard accepted<N ensures initialized append fits. A failed
  capacity-only push there is an impossible ordinary response, not an
  ignored failure. At the header N-attempts is a decreasing natural for
  executed back edges; it says nothing about the time a host read waits.
- Every break/return path releases the owner. EOF/error do not update
  initialized extent and never append the canonical zero response.

## 2. Later complete-input validator, with explicit probe and output

A useful complete-input validator must distinguish **exactly N bytes then
EOF** from a longer stream. That needs a separate profile with N+1 maximum
read requests. The loop at len<N follows the pilot. At len=N, issue one
additional scalar read into a temporary (not into the full buffer):

- EOF: input is complete, validate precisely the initialized sequence.
- Byte: input exceeds the limit, return TooLong without appending it.
- Error: report ReadError, not EOF or a data byte.

N=0 still needs at most one scalar probe in this profile. Input validation
means entire-stream UTF-8 on EOF only; a read error or a proven oversize
stream is reported instead of diagnosing a truncated prefix. Allocation
denial occurs before any input. The output is a single ASCII byte after
the input owner is consumed and cleanup is complete.

| Condition | Application exit | One-byte reply |
| --- | --- | --- |
| EOF and complete valid UTF-8 | 0 | V |
| EOF and malformed/incomplete UTF-8 | 1 | I |
| Read failure (including on probe) | 2 | E |
| Extra byte beyond the limit | 4 | L |
| Initial allocation denial | 5 | M |
| Reply write fails or returns zero progress | 6 | none acknowledged |

These are application exits, not native read status or errno. Exactly one
output attempt occurs, including after an initial allocation denial.
A failed reply overrides the ordinary exit with 6, but the observation
retains the original reason, data prefix and validation result. It must not
claim successful output. No future whole-stream output behavior has been
proved by the existing one-byte scalar verifier.

The additional proof obligations are: at the full-bound probe the buffer
cannot be written, extra-byte observation does not alter initialized length,
exact EOF validity and invalidity follow the whole-sequence grammar, output
reply agrees with the terminal reason, its ownership frame excludes all
input owners, and writes<=1 covers both success and failure. Distinct from
a runtime policy/allocation observation, verify every modeled response.

## 3. Future bulk transfer and file capabilities

The first [bulk-prefix pilot](../tests/spec/bulk-stream-prefix/) is narrower than the complete validator below: exact remaining requests, N<=4096, no probe or output, actual transfer count determines the initialized prefix. The following complete-input bulk application remains a later profile.

A compatible bounded bulk version reserves once, then requests
min(chunk,N-len) positive bytes while len<N. Require a live exclusive
owner and requested<=capacity-len. A positive actual count k must
satisfy 1<=k<=requested and append exactly those k bytes. Short positive
transfers are not EOF. Count zero is EOF **only for a positive request**;
a separate zero-request primitive validates its arguments and issues no
system call, so the application never uses it to detect EOF. A reported
ordinary read error leaves the initialized prefix unchanged. No request
can read into spare bytes as though they were already initialized.

The proposed native stream ABI has private token/range validation,
returns the actual nonnegative transfer count, distinguishes host failure
from invalid token/spare/range and impossible host count, and performs no
implicit allocation or retry. A full buffer does not satisfy the spare
precondition for a positive bulk read; the EOF/overflow probe above is
still a scalar read or a separate explicitly allocated one-byte probe
owner with its own proof. With positive chunks, each normal nonterminal
read increases len by at least 1, hence at most N+1 requests even if every
transfer is short.

UTF-8 scalar encodings can span two short chunks. Store incomplete text
as bytes until complete EOF, or explicitly model a separate partial tail;
never give such a buffer the String invariant. For a future file API,
reader/writer ownership, open errors, close and offsets are additional
effects (see [hosted file specifications](hosted-file-design.md)). The
[read-only file validator application profile](file-validator-profile.md)
proposes a separate complete-input UTF-8 CLI and exact lifecycle oracle.
Do not expose OS descriptor integers or infer seekability, completion,
durability or totality.

A future bulk output operation requires start<=len and
requested<=len-start, and returns exact acknowledged count, possibly
short, without changing its source owner. For write-all, a nonzero request
returning zero is NoProgress, not successful completion. On host error,
report the previously acknowledged prefix. A fixed per-operation attempt
budget bounds retries for short positive transfers; exhaustion reports
partial progress. Invalid token/bounds and impossible host count are not
ordinary EOF or host-error responses: source admission rejects invalid
preconditions, and impossible native responses belong to an explicit
abnormal boundary.

## 4. Independent acceptance matrix

The [specification fixtures](../tests/spec/stream-validator/) contain JSON
host reply schedules and an executable Python oracle, not .rb examples.
The pilot fixtures compare exact normalized read observations
(Byte/Eof/Error, status 0/1/2, byte 0 for non-success), accepted prefix,
request count and reason. Probe, bulk and write-all cases explicitly
describe later profiles and their additional effects. The oracle also
rejects impossible schedules, checks every length-two byte pair at exact
capacity with a future EOF probe, and exhausts small pilot schedules.

Before ordinary source admission add tests for malformed loop preservation
(loss of initialized-prefix relation, unguarded full-buffer request,
wrong owner access, missing request increment on failure, error-as-zero-byte,
missing cleanup, invalid final UTF-8 claim) and force each to be rejected,
not merely fail at runtime. Compare the same named observations against
reference and native execution when the corresponding typed profile
actually supports them. Do not add failing source fixtures to current CI
or claim that this oracle establishes source/native equivalence.
