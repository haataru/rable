# Typed read-only File capability

Status: the closed, acyclic, one-file/one-byte-read profile is implemented in source lowering, proof, independent reference and native code generation. Decoded validation compares isolated abstract policies without opening host files. See [native ABI](../compiler/rable-runtime/native/READONLY-FILE.md). This is not a general filesystem library, raw fd API, or sandbox. The bounded cyclic validator below has a checked typed graph and symbolic proof, with a private test-only native fixture. There is no public cyclic file build or run route.
The [file validator](file-validator-profile.md) is the intended first
application. Its reference oracle does not establish compiler correctness.

## Types, source and ownership

Use a distinct linear `File` type, meaning a read-only regular-file
capability in this profile. It is not a buffer kind, scalar, pointer,
copyable handle, or a `File<u64>`. There is no source constructor except
successful open; no integer conversion, cloning, fd extraction, generic
drop, implicit close, passing/returning File, aggregates containing File,
or other modes. The first acyclic implementation permits exactly one distinct declared
physical File slot and one static open site in the whole closed main function,
at most one static positive file-read operation, and no mixing with stdio.
Only request 1 is admitted by its exact response proof; larger requests
and unchecked dynamic counts are not yet executable. This bound
is independent of the four physical byte-buffer owner slots and the
private native table's sixteen simultaneously live file slots. These
are different bounds; the language profile does not expose sixteen files.
Every successful open creates a fresh, never-reused file identity, even
if it later uses a recycled native storage slot. A consuming source move
only relabels the same physical File local.

Supported source signatures (closed-profile builtins, not general stdlib functions):

~~~rb
fn file_path_valid(path: &Vec<u8>) -> bool
fn file_open_readonly(path: &Vec<u8>) -> Result<File, u8> effects [Io]
fn file_read_into(file: &mut File, bytes: &mut Vec<u8>,
                  requested: u64, actual: &mut u64) -> u8 effects [Io]
fn file_close(file: File) -> bool effects [Io]
~~~

The two path builtins also accept a shared `&String`, with exactly the same
initialized-byte extent; this is a narrow builtin overload, not a general
trait resolution rule. `file_path_valid` checks the application policy
(nonempty, length <=4095, no interior NUL and valid UTF-8). It makes no
host call and does not establish that the path exists. Open itself has the
ABI's raw Linux pathname policy: its exact initialized prefix must contain
1..4095 bytes with no NUL; it does not intrinsically require UTF-8.
Capacity slack is neither checked as input nor passed to the OS.
An empty logical buffer sentinel fails open with code 3 without being
passed to the native symbol. A materialized zero-length buffer is also
invalid. A source `String` already guarantees UTF-8; its NUL/length still
require checking for a path.

The immediate exhaustive consuming match rule from
[owning Result](owning-result-profile.md) applies, but this Result has
variant-dependent ownership rather than the same identity in both arms:

~~~rb
let r: Result<File, u8> = file_open_readonly(&path);
match r {
    Result::<File, u8>::Ok(f) => {
        let mut reader: File = f;
        // All reads use reader's unique live identity.
        let closed: bool = file_close(reader);
        // Observe close status; no retries, even when false.
    },
    Result::<File, u8>::Err(code) => {
        // code is an initialized u8; no file owner exists.
    }
}
~~~

This fragment illustrates supported syntax and scope; a complete program must satisfy all cleanup and contract obligations.
The path remains live, unmodified and independently owned in both arms.
The result wrapper is immutable and linear despite its scalar error
variant. Adjacent declared wrapper and match, or direct matching of the
open call, consume exactly once; no delayed matching, scalar tag query,
unchecked payload extraction, wrapper copy or escape, wildcard, guard,
omitted payload, duplicate arm, or `?`. The variant paths have the exact
generic arguments `File,u8`; the Ok binder is a fresh physical owner
capability of the declared File slot, the Err binder a scalar, not a fake
file. Match-arm names are scoped; a mutable File is obtained via an
ordinary consuming move from the immutable Ok binder. Support these exact
types without changing existing copyable scalar Result or the consuming
UTF-8 conversion. Test nested generic closers and adjacent `>=`/shift
expressions to preserve their grammar.

Read borrows the File and Bytes owner exclusively and produces two
distinct typed scalar outputs. Neither loan escapes the call; File
ownership and Bytes ownership remain live on all ordinary results.
A shared Text owner is not a writable destination (a transfer could
end inside a code point). The caller must establish
`0 < requested <= capacity(bytes)-len(bytes)`; no automatic reserve,
overwrite of initialized bytes, implicit retry or zero-request EOF.
The count output has an initialized mutable u64 local before call and
is written on every ordinary return. Request cannot be that output local.
Both read outs
and the status variable must be correctly typed and distinct where
aliasing is possible. Close is the unique explicit cleanup for File;
it consumes on success and on the ordinary host error. No generic
buffer drop can consume File or vice versa. A skipped close is not
implicitly repaired by process termination.

All operations with host interaction require the Io effect, including
open failures and close. Buffer construction/reserve/push retains
its Alloc effect. A path-valid query itself introduces no host effect.
The first closed application thus declares exactly `[Alloc, Io]`,
is `#[verified]`, and cannot be `#[total]` merely because transfer
count is bounded; host calls may block or fail.

## Typed MIR

The typed extension uses `LocalType::File` and separate file
liveness/identity flow from byte-buffer kind flow. File is never accepted
by scalar `Operand::Local`, ordinary `Assign`, owner-buffer operations,
or the old value-copy aggregate lowerer. The following variants are used (names are not
part of a public binary interface):

~~~
Exit::TryOpenReadonly {
    path: LocalId, file: LocalId, error: LocalId,
    ok_block: BlockId, err_block: BlockId
}
Op::PathValid { path: LocalId, dest: LocalId }
Op::FileReadInto {
    file: LocalId, owner: LocalId, requested: Operand,
    actual: LocalId, status: LocalId
}
Op::FileClose { file: LocalId, success: LocalId }
~~~

The immediate wrapper+match pair lowers to exactly one conditional
terminator. No detached boolean or integer owner payload in MIR can be
used to associate an error code with an unrelated resource. Preflight
checks distinct valid successor IDs (no aliased edge), exact local types
even for unreachable blocks, a live shared path owner and a vacant File
slot, and no active incompatible loan. It must explore **both** structural
edges even for statically impossible host outcomes. The File slot is
initialized/live only on Ok; the error U8 payload is initialized only on
Err (fresh local, unavailable before). The source lowering denies use of
the original wrapper after consumption and scopes each payload to its
selected edge. File local read/use is not permitted merely because an
unrelated scalar was initialized.

| Open edge | File state | Error state | Path/peers |
| --- | --- | --- | --- |
| Ok | live fresh identity, read-only, offset initially 0 | absent | exact frame |
| Err | vacant, no new identity allocated | code 1 or 3 for the exact fresh one-slot profile | exact frame |

Structural File flow is a separate linear resource map; a valid
ordinary return has no live File or buffer owners and no outstanding
loans. File scopes, physical identity bindings and ownership
availability must agree at joins, never just OR the live bits.
The initial profile forbids reopening a different file into the same
slot, live File transfer between CFG slots, and loops containing an open
or a close. It allows lexical moves within the Ok region. Repeated
ordinary reads preserve the same live capability. A File owner may not
appear in ordinary pure MIR or old acyclic/bounded stdin profiles merely
because their enum becomes exhaustive after these additions. Their
accepted graphs must remain unchanged, using explicit rejection until
a new file proof route is ready. Unknown op or unsupported graph is
an admission failure, not a silently ignored effect. Keep the existing
arithmetic and call profile restrictions.

## Native boundary and abstract state transition

Native values remain private u64 scalars used only by the lowering of
their typed resource operations. The two runtime domains are disjoint:
positive buffer tokens <= i64::MAX and File tokens with the high bit set.
File codegen must classify the open result as an **unsigned tagged word**,
not a signed negative host status. A valid success comes only from the
runtime and never from source arithmetic. For a live materialized path
token call `rable_file_open_readonly(path)` once. The empty sentinel is
handled explicitly as the invalid path case.

| Operation/native result | Ordinary typed result |
| --- | --- |
| Open, high bit set | Ok, publish a fresh File identity; offset 0 |
| Open, 1 | Err(1), host failure or unsupported policy |
| Open, 3 | Err(3), invalid pathname bytes (or empty sentinel) |
| Open, 4 | Native ABI quota/exhaustion; impossible under the fresh one-slot pilot, abnormal there |
| Open, 2 or other untagged value | abnormal/invariant rejection, never ordinary Err |
| Positive read, k in 1..requested | status 0, actual=k, append exactly Q of length k |
| Positive read, 0 | status 1 (EOF), actual=0, prefix unchanged |
| Positive read, -10 | status 2 (host error), actual=0, prefix unchanged |
| Read -2, -12, -4, -11, any other unexpected value/count | abnormal/invariant rejection |
| Close, 0 | success=true, capability irrevocably consumed |
| Close, -10 | success=false, capability irrevocably consumed |
| Close, -2 or any other value | abnormal/invariant rejection |

Open success is possible only for a valid raw pathname; invalid content
deterministically produces code 3, not a host-denial or successful branch.
Valid content permits success or host/policy denial in this profile.
Neither ordinary Err nor a failed preflight allocates a logical file
identity. The private runtime begins with empty file slots and a fresh
generation counter; exactly one static open in an acyclic program
cannot exhaust either. Code 4 is thus not an ordinary event of the
exact checked profile and must fail closed if unexpectedly observed.
This exclusion does not change the larger native ABI.
No undocumented host errno is a source-visible result.

Abstract state is a pair of separately typed resource tables: buffers
with capacity, initialized sequence and owner kind, and files with
unique identity, read-only mode, liveness and abstract host offset.
Open creates a fresh file state without retaining a reference to the
path; other resources are exactly framed. File-read preconditions require
a live File and distinct live Bytes domain, positive spare request,
checked capacity/length arithmetic and exclusive call-local loans.
For Data(Q), Q is an arbitrary finite byte sequence with
1<=len(Q)<=requested. Append only Q to the destination initialized
prefix; the File offset advances by exactly len(Q) if previously known.
For EOF preserve offset and prefix. For ordinary host error preserve
the **logical initialized** prefix and capacity, and mark offset
unspecified (not necessarily unchanged) as permitted by the kernel;
the uninitialized spare region is not an observational frame. Other
buffer/file identities, all unrelated initialized bytes and ownership
states remain unchanged. Close retires the identity on either ordinary
status; no subsequent ordinary retry can succeed.

Do not reduce host response to a fixed file-content constant on opening:
external mutation is allowed. Proof covers every response permitted by
the abstract relation for actual requested capacity, regardless of
which bytes the chosen fixture contains. Missing/unknown modeled response
is inconclusive, not EOF, and impossible counts fail the contract.
Positive-request EOF is an observed terminal result at that position,
not a stable-snapshot guarantee. Native lowering must check each boundary
tag/status; invalid tokens are never treated as missing files or read
errors. Native process abandonment/contract-violating host behavior is
outside the ordinary-return theorem, not automatically a valid result.

Assumptions are precisely those in the native ABI: trusted Linux kernel
and standard process procfs, existing credentials, supported regular
local filesystem and serialized/non-reentrant private runtime ownership.
There is no arbitrary descriptor import, write mode, directory, device,
socket, path containment, snapshot, hostile namespace guarantee or
untrusted-input deployment claim. Intermediate path components and
permissions remain host behavior; ordinary access-time updates are
possible. A source type is not a replacement for these assumptions.

## Initial closed validator and proof obligations

Start from the independent [application spec](file-validator-profile.md)
and [bulk stream profile](bulk-stream-loop-profile.md). Use one File
slot and three distinct physical buffer places (path, main, probe);
no repeated open, general loops, arbitrary argv or generalized user
defined File function yet. Initial acceptance fixture constructs its
embedded temporary-file pathname using the supported initialized Vec
operations (or a proved constant-path facility added separately).
Any failure during that path construction must have an explicit return
and exact cleanup; distinguish construction failure from classification
of an already initialized path. No invented C application wrapper or
unchecked literal-to-native-token conversion.

A separate candidate typed cyclic plan can combine existing exact
`BulkStreamOp` numeric/sequence primitives with the above resource ops;
define actual CFG blocks, header, back edge, invariant and postcondition
clauses checked from parsed AST and role-resolved LocalIds. Do not select
an application based on a function name or substitute a canned graph
for unchecked source statements. An initial one-shot open/read/close
structural/proof fixture may precede the cyclic pilot; its evidence
does not admit the validator's loop or arbitrary file code.

At each positive-read header let B be main initialized bytes, P the
concatenation of acknowledged Data chunks, n=|B|, C=N<=4096,
r the number of main read attempts previously completed normally with
positive data, F the unique live File, and U the distinct empty probe
with capacity one. Establish:

- Path-valid check precedes open; invalid returns 6 without open/read/close.
  Ordinary denied valid open returns 3 without a File. Every created path
  buffer is consumed when no longer needed, on both match arms.
- Reserve exactly N main and 1 probe, before reads. Denial yields primary
  5; close once and consume both created buffer identities. N=0 still
  creates a logical empty main and reserves the probe.
- B=P, 0<=r<=n<=N=C, F remains live/read-only with the same identity, U
  remains empty and separate. The main header has no preceding EOF/error.
- Guard n<N gives exact requested=N-n>0. Data of actual k extends both
  B and P, checked n+k<=N, r+1<=n+k; back-edge variant N-n strictly
  decreases by k. EOF/error leaves B/P unchanged and terminates the
  main loop. Unknown/non-returning host call proves no ordinary transition.
- At n=N issue one positive probe of 1 into U, not a zero-size main
  read. Probe Data yields 4 (oversize), EOF permits main classification,
  error yields 2. B/P and main capacity remain unchanged on every probe
  outcome. At most N+1 read calls; no post-terminal read.
- Main EOF and probe EOF alone permit the exact full-prefix strict UTF-8
  predicate, returning primary 0 or 1. Read error returns 2, no encoding
  claim. Split multibyte code points across successful chunks are legal.
- On every successful open path, close exactly once before ordinary
  return and consume path/main/probe buffers on every path where created.
  Close false yields final 7 regardless of the computed primary outcome.
  Preserve the primary outcome, exact read transcript and cleanup record
  separately in reference/proof observations. Open failure has no close.
- Postconditions bind the actual numeric exit projection to this ordered
  classification relation and resource cleanup, not just
  `result <= 7`. Exact finite proof clauses must be checked, unknown
  clauses rejected, no implicit theorem from structural admission.

Use a linear symbolic inductive rule: prove invariant initialization,
each permitted branch transfer, exact sequence preservation/extension,
measure decrease and exit projection. Treat arbitrary Q as an opaque
sequence with constrained length, not exponentially enumerate every
possible byte vector; strict UTF-8 checks establish a predicate on the
completed sequence and both sound branches. Preserve exact identities,
frame and scalar initialization when joining control flow. Return Unknown
on exceeded proof/checker budgets or unsupported proof obligations.
A finite number of returned read attempts does not establish wall-clock
termination, guaranteed close success or filesystem stability.

## Implementation and acceptance gates

1. Shared resource-kind/local/branch-edge representation and strict source
   lowering, retaining explicit fail-closed arms in proof/reference/native
   consumers; exact shape and typed clauses for the new plan. Check source
   and raw MIR negative cases, no CLI admission.
2. Independent transition and proof rules for open, read, close, path
   validity and the bounded loop; bind successful verification token to
   the complete checked graph, effects, identities, typed clauses and
   actual host-response relation. Reference exploration must distinguish
   unknown from rejected and compare exact prefix, count, state and
   trace, independent of emitted native calls.
3. Native File lowering only behind that exact token. Preserve private
   token domain, import only the agreed file ABI where needed, do not
   silently activate optional runtime in a pure binary. Reference/decoded
   ELF and independent native observations on controlled local fixtures;
   actual program compiled from Rable source with no C application glue.
4. Integration + pinned CI, docs updated only for the admitted subset.
   Argv, general user-defined File values, multiple files, richer typed
   errors, writing/sync and general effect loops need further design.
   No claimed verified backend theorem from native fixture execution.

| Test | Required outcome |
| --- | --- |
| Empty sentinel, byte or String empty, NUL or >4095 path | Raw invalid path code 3; app policy rejects before open with 6; source unchanged |
| Non-UTF8 raw pathname with no NUL, length allowed | Raw policy permits host outcome; UTF8 application policy rejects |
| Missing file, final symlink, directory, unsupported object | Ordinary host/policy denial 1, no published File/close |
| Valid open, fresh owner; independent live peer buffers | Exact file identity created only on Ok and path/peers framed |
| Drop path after open; File move | File still live, no retained path loan or duplicate File |
| Err payload used as File, missing/duplicate match arm, wrapper reused/escaped | Source reject |
| Forged scalar owner, stale/closed File, File used as buffer, mis-typed/aliased count outputs, same successor, skipped cleanup | Typed rejection even if another branch appears successful |
| Read 0 request, request exceeds spare, Text destination | Source/obligation rejection; no ordinary EOF conflation |
| Positive short reads, EOF, host read error and offset unspecified | Exact append/status/count, framed prior prefix/peers, no retries |
| N=0, exact N, >N, arbitrary split/truncated UTF8 | Positive probe, exact classification per spec, main untouched by probe |
| Main/probe reserve denied | No reads, all created buffers consumed; one close |
| Read outcome then close fails | Primary outcome preserved, final 7, File consumed; no second close |
| Private runtime invalid tag/count/handle | Abnormal rejection, not ordinary host result |
| Unsupported raw loop, missing invariant, wrong variant or postcondition | Reject or Unknown, no native artifact |
| Ordinary native ELF on trusted scratch files | Compare exact allowed transfer and cleanup observations; no content write or stdout, atime may change |

The structural checking entry points are `byte_buffer::check_file` and
`byte_buffer::lower_source_file`; legacy check/check_multi and source
routes reject this profile. Passing the structural gate alone does not
establish any File proof obligation or native behavior. The cyclic
validator has no public executable admission.

## Private bounded-validator regression

The compiler's test-only fixture lowers the actual checked canonical source
with the fixed relative path `input.txt`. Its separate decoded environment
models repeated positive reads into the exact remaining initialized-byte
range and one distinct one-byte probe after the bound is filled. The
independent reference comparison covers 45 complete cases across bounds
0, 4 and 4096, including short reads, all abstract open-denial stages,
maximum one-byte progress, exact-full/oversize probes and both close outcomes.
Missing, malformed and unsupported schedules reject without a normal
observation. These are finite observations, not an unrestricted filesystem
API or a proof of all emitted machine code.

For the 4096-byte fixture, a separate physical regression retains the exact
original linked image and repeats its model/reference gate before executing
only scratch-directory files. Ten controlled host cases have passed with
ordinary exit bytes: missing input (3), empty (0), ASCII (0), valid multibyte
UTF-8 including NUL data (0), an invalid surrogate (1), a truncated scalar
(1), exact-bound valid (0), exact-bound invalid (1), one-byte oversize valid
(4), and one-byte oversize malformed (4). Contents and standard-input
position are unchanged and there is no stdout/stderr output. The host
observations do not establish its exact read partition, resource-owner trace,
or every modeled allocation/read/close error. The fixture has no public
artifact publication, user-supplied path, general file effect, or native
admission; the existing one-byte File and ordinary build modes are unchanged.

The executable [marker example](../examples/readonly-file/) demonstrates the
admitted one-byte File profile through `verify`, `build`, and `run`.
Verification compares exact correlated ordinary host-response observations
with an independent reference model. Native acceptance tests use private
scratch files. `validate` compares decoded ordinary host observations over
bounded abstract policies; no native execution is performed by that command
and no general backend theorem is claimed.
