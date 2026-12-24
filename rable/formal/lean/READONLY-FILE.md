# Independent read-only file resource lifecycle

`ReadonlyFileModel.lean` defines a logical model for the first read-only
file capability. Its names and operations are independent of the runtime's
token encoding and physical storage. It checks ordinary returned effects
of opening, reading and closing; it is not a compiler or Linux theorem.

## State and observations

The buffer and file tables are mathematical functions keyed by different
types. Buffer values record the kind (Bytes/Text), capacity and exact
initialized contents; their key is the owner's logical identity. File
values record an optional known offset. Separate monotonic file identity
allocation uses natural numbers. The `Fresh` invariant says all identities
at or above the next counter are absent; retired identities below it remain
absent forever. This logical model omits finite table quota and numerical
token exhaustion: host/resource denial represents a possible result of
those constraints, rather than a guaranteed success on a valid path.

An open inspects only the initialized path (1..4095 octets without NUL).
The old buffer remains owned, and the inputs must be live and well formed.
Each valid pathname permits ordinary host denial; invalid paths produce
a distinct denial observation without an attempted host open. An accepted
open emits one fresh file at known offset zero. Opening twice is not a
claim that the underlying file content is equal or stable.

A read requires a live read-only file and Bytes destination with sufficient
reserved capacity. A positive Data response carries an arbitrary nonempty
finite list of octets whose length is at most the request. The precise
list is appended once to the initialized sequence. The request size is
not the actual count. EOF and ordinary error carry no data and are possible
only for a positive request. A zero request has its own empty response;
it does not increment the host read-request counter. All returned
observations record the correlated file, destination, request and reply.
For success with a known offset, the offset increases by exactly the
acknowledged count; once a read error makes the offset unknown, further
reads cannot manufacture a known offset. EOF/empty preserve the prior
logical offset. No assertion is made about spare physical bytes.

A close consumes a live file exactly once regardless of ordinary success
or ordinary close error. Neither outcome changes any buffer or peer file.
The trace includes the close result; the ordinary error does not restore
the capability. The logical transition relation can be iterated for an
arbitrary finite run. `closed_forever` proves that an identity closed
from a fresh state cannot be resurrected by any such run, including
reopening the same pathname.

## Checked results

The checker validates 44 theorem reports with Lean 4.19.0, including:

- Fresh allocation, peer and buffer frames, successful open, ordinary
  denial and invalid pathname denial with no host attempt.
- Exact arbitrary partial data append, initialized extent bound, read
  observation and request counting, liveness of the file, peer frames,
  and stored offset relation.
- EOF/error/empty destination frame, error offset unknown, no zero
  request EOF or empty Data, rejection of Text and over-capacity requests.
- Both ordinary close outcomes, consumption, no second close or read of
  a retired identity, freshness preservation over one and finitely many
  steps, and no resurrection. Positive admitted-step theorems prevent
  interpreting rejection-only transitions as evidence of correctness.

The independent model does not itself enforce source lexical loans,
linear Result consumption, normal-return cleanup of all owners, native
slot limits, profile-wide arithmetic limits, physical descriptors or
the translation to machine code. These are separate obligations of the
source, proof replay, independent machine model and runtime. The host
outcome is supplied as an argument and constrained by the modeled relation;
there is no filesystem snapshot, permission decision, path confinement,
filesystem sandbox, blocking termination or external host stability
guarantee. This formalizes an ordinary-return contract, not all behavior
of arbitrary host environments. See
[resource proof obligations](../../docs/resource-proof-obligations.md)
and [native capability specification](../../compiler/rable-runtime/native/READONLY-FILE.md).
Application-level bound/probe logic and UTF-8 classification are separate
from this resource model.

Run from the `rable/` workspace:

```sh
bash formal/lean/check-readonly-file.sh
```

CI checks the Lean model independently. Native runtime acceptance is
registered separately; no actual source-level file acceptance run is
claimed for this formal change.
