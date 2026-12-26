# Read-only file UTF-8 validator

**Application specification and private fixture.** The checked fixed-path
source has a typed cyclic plan, symbolic proof, independent decoded/reference
observations and a test-only compiled image with controlled scratch-file
regression. See [private bounded-validator evidence](file-capability-language.md#private-bounded-validator-regression):
45 complete model/reference cases across bounds 0, 4 and 4096 and ten
controlled Linux cases for the 4096-byte fixture. The fixture uses the fixed
relative path `input.txt`; there is no public cyclic file build, caller-selected
path interface or general filesystem API.

The independent Python oracle separately uses scripted host replies and
files it creates in its own scratch directory. It exercises application
semantics, not Rable compilation or the native file ABI. The public
acyclic one-byte [File profile](../examples/readonly-file/) remains separate.

## Application contract

Given one caller-selected trusted local regular file and a static bound
N in 0..4096, classify the entire observed stream as UTF-8, invalid UTF-8,
oversize, or read error. A positive read returning zero bytes establishes
EOF at that read's current position. Never classify a prefix as the entire
file merely because it fills the buffer. No writes or stdout operations;
report a small exit code. The external source program must not need a C
application wrapper. An initial embedded-path acceptance fixture is a
useful admission test, but arbitrary user-selected paths require a
separate verified startup argument interface before calling this a CLI.

The application adds a strict UTF-8 path policy (1..4095 initialized bytes,
no embedded NUL). Validate before open. The private file ABI may allow
raw non-UTF-8 Linux paths; this application deliberately accepts a narrower
domain and does not impose its policy on that ABI. The existing
[hosted file design](hosted-file-design.md) is a safe Rust foundation,
not this application's actual native execution.

No file write capability is needed. The initial local filesystem profile
does not claim path confinement, stable snapshot contents under external
mutation, arbitrary device handling, or general untrusted-path safety.
Admit only the agreed regular-file open policy and assume a stable trusted
namespace. File identity is an opaque unique resource, not a user-visible
file descriptor or an integer that can be forged. No metadata or length
query substitutes for the positive-request EOF observation.

| Primary condition | Exit |
| --- | ---: |
| EOF and exact initialized bytes form valid UTF-8 | 0 |
| EOF and exact initialized bytes are malformed or incomplete UTF-8 | 1 |
| Ordinary read error, including on the oversize probe | 2 |
| Ordinary failed open (incl. absent path or unsupported file kind) | 3 |
| One positively returned byte beyond N | 4 |
| Initial main or probe reserve denial | 5 |
| Invalid application path | 6 |
| Ordinary close failure of a live file capability | 7 |

An ordinary close failure takes precedence over the primary result in
the exit projection. Preserve the primary outcome, actual read transcript
and initialized prefix in the proof/model observation; do not pretend
the input classification was not computed. A close consumes the owner
even when the host reports failure: one attempt, no retry. Invalid/stale
token, impossible host count or violated range precondition are not
ordinary host failures; source/typed admission rejects those conditions
or the native abnormal boundary fails closed.

## Ownership and operational sequence

Use an exclusive file owner, not a scalar file descriptor. The private
fixture uses the typed `File` resource and an adjacent exhaustive consuming
`Result<File,u8>` match. Open's successful variant creates a distinct file
identity; a failed open creates none and issues no user-visible close.
Private path-buffer ownership is preserved through open and consumed on
every branch when no longer needed. A general reusable public File/error
interface remains outside this profile; no owner is extracted from an
unchecked status flag or used after consumption.

Steps:

1. Validate the initialized path. No open, main/probe reserve or read if
   invalid; construction of the path owner itself may require allocation.
2. Open read-only exactly once. On error, return OpenError, release any
   path state and never read or close a nonexistent file.
3. Create and pre-reserve a raw-byte main owner for N, and then a distinct
   one-byte probe owner. The zero-capacity main sentinel requires no
   positive reserve operation. On either allocation denial, close exactly
   once and release all created buffer identities; no read occurred.
4. While len(main)<N, request exactly N-len(main)>0 through an exclusive
   file/byte-buffer operation. For Data(Q), 1<=len(Q)<=requested; append
   exactly Q; the next request decreases by actual count. For positive
   request EOF, append nothing and terminate with classification of the
   initialized prefix. For ordinary read error, append nothing, preserve
   the prefix and exit without claiming UTF-8 validity.
5. At len(main)=N, make exactly one positive request of size 1 into the
   distinct empty probe owner. EOF implies completion; classify main.
   Data implies TooLong, without appending that byte to main or claiming
   anything about its encoding. Error implies ReadError. N=0 still
   requires this positive probe.
6. On EOF only, check the exact main prefix using the UTF-8 grammar.
   A multibyte scalar may be split across arbitrary positive reads. The
   bytes owner remains a byte owner until the completed encoding is
   validated. Do not validate each chunk separately. The existing
   checked UTF-8 predicate is used by the private fixture. If
   construction of String is used instead, the consuming conversion
   must transfer the same owner into the matched Ok (Text) or Err
   (Bytes) payload and explicitly consume each arm-local owner;
   there is no unchecked text coercion or duplicate payload. See the
   separate [owning Result profile](owning-result-profile.md).
7. Close the unique file once before returning, report an ordinary
   close error even if the primary result is already available,
   and release both created buffer identities. No default automatic
   retry, missing cleanup branch, or implicit external write.

The private checked fixture combines opening a fixed local file, the
bounded cyclic buffer/probe sequence, explicit close and complete UTF-8
classification. Its separate typed, proof and native/model checks do not
inherit executable admission from stdin merely by substituting a file
read operation. General public file composition and user-selected startup
paths require their own checked source and execution boundary.

## Mathematical obligations

Let F be the unique live open read-only capability, P the concatenation
of all positively acknowledged main-region chunks, B the main initialized
sequence, n=|B|, C=N the checked logical capacity, r the number of main
requests, Q the abstract fresh returned chunk. At each active header:

- F remains live and unchanged in identity or read-only mode; the path
  owner is not retained by F. Each read exclusively borrows F and B,
  neither reference escapes, and no other owner aliases either.
- B=P, 0<=r<=n<=N=C<=4096. The prior active-header trace has only positive
  main data responses; the distinct probe owner still has initialized
  length zero and capacity one.
- Guard n<N gives a positive safe spare request N-n. Data increments r
  and appends the same Q to B and P with 1<=|Q|<=N-n; checked addition fits,
  r+1<=n+|Q|<=N. N-n strictly decreases on a back edge.
- EOF or ordinary read error increments the count and exits; B and P
  exactly unchanged. EOF implies whole sequence observed at the current
  file position, not a guarantee of eternal content stability.
- At n=N there is no additional main request. One probe request uses
  disjoint spare storage, preserves B,P,F identity and cap N, and
  gives either an observed extra byte, EOF or ordinary failure.
- At most N+1 read requests occur (including an EOF/error or probe).
  All normal earlier exits satisfy the same bound. The condition assumes
  invoked host calls return; no wall-clock totality.
- The independent UTF-8 predicate must be equivalent to strict decoding
  of P on EOF, including U+0000, all scalar widths, overlong encodings,
  invalid continuation sequences, surrogate encodings, out-of-range
  scalars and incomplete final sequences.
- Exactly one consumed close for each successful open, regardless of
  close status; no capability or loan remains live after an ordinary
  return. The precise close-error precedence must be proved, not inferred
  by testing one successful path. No file write and no output events.

The existing [bulk prefix specification](bulk-stream-loop-profile.md)
covers the central byte sequence recurrence. The separate path lifetime,
capability ownership, staged open success/failure, probe and closing
transitions need explicit source roles, exact typed graph admission,
universally checked obligations and independent runtime/model rules.
A file program returning an error code must not execute a read on its
error paths simply because a lower-level helper later rejects it.

## Acceptance matrix

| Fixture or path | Required observation |
| --- | --- |
| Empty, NUL-containing, invalid-UTF-8, >4095-byte path | InvalidPath; no open, read or close. |
| Exactly 4095 bytes, nonempty valid path | Application accepts the path policy; host may reject independently. |
| Missing file / directory / final symlink in scratch | OpenError under the regular-file trusted-namespace profile; no reads/user close. |
| Open success, main reserve denied | Close once; no reads. |
| Main reserve success, probe reserve denied | Close once; both created buffers consumed; no reads. |
| Empty file, one byte, N=0, N=4096 | Actual EOF/data distinguished from empty request; exact accepted data. |
| Split multibyte code points across short chunks | Concatenated complete prefix valid at EOF; chunks themselves need not decode. |
| Truncated final scalar, overlong, surrogate, out-of-range | InvalidUtf8 on EOF, even at exactly N after the probe. |
| Partial valid or malformed prefix then host error | ReadError; same bytes, no classification, no retry. |
| Exact N then EOF / data / error | Validity / TooLong / ReadError respectively. Probe never changes main. |
| Oversize invalid prefix | TooLong (no UTF-8 claim), no read after first probe byte. |
| Read success or failure followed by close failure | CloseError, retain primary result; consumed owner, no retry. |
| Use after move/close, stale token, duplicate close, wrong mode, aliasing loan, dropped Result payload | Source/typed rejection; native invalid-token checks separate from ordinary file errors. |
| Impossible transfer count, exhausted response budget, absent response | Inconclusive or abnormal contract violation, never invented EOF. |

See the [independent oracle](../tests/spec/file-validator/oracle.py).
It enumerates partition and close schedules, checks explicit effect
ordering, prefix preservation and cleanup, and observes real unbuffered
read-only Python file operations on exclusively owned temporary regular
files. The reference adapter deliberately caps the chunk size to
exercise partition independence. It does not claim that a native kernel
read of the full requested amount actually produced that short response.
The file cursor before close and exact post-run bytes/mtime are checked.
Tests never open arbitrary user paths and do not write an observed input
file during the validator invocation (fixture creation is separate).
Actual partial-read, open failure, stale-token and close-error behavior
at the native file ABI requires its independent suite. An application
read may update host atime, which is not content mutation.

The private checked source fixture is now compared with a distinct
decoded environment and independent reference traces. Its fixed linked
image is separately run on controlled scratch files with no C application
glue, checking exit status, unchanged input contents and stdin position,
and empty stdout/stderr. These executions do not prove the actual host's
read partition, every modeled failure or general resource behavior.

Before admitting a public cyclic file route, require an exact source-bound
proof and artifact gate, relevant positive and rejected source cases,
independent modeled and controlled native observations and candidate-specific
CI. A public caller-selected path and broader File effects remain separate
work.
