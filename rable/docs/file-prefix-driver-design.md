# Staged bounded file-prefix acquisition

**Staged source-bound symbolic acquisition only.**
`rable_mir::file_prefix::FilePrefixPlan` is a separate structural candidate.
The concrete [source fixture](../compiler/rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt)
is recognized by `lower_file_prefix_source`, which returns only the exact
staged graph. `check_file_prefix_source` instead retains the actual parsed
source and its immutable checked graph. The separate
`rable_logic::verify_file_prefix` checker rechecks that binding and the
symbolic acquisition/cleanup, arbitrary-octet packing and typed outcome
obligations. Its witness is not an ordinary, native or public CLI admission.
The conceptual `file_prefix_snapshot` intrinsic is recognized only at the
exact EOF-guarded site; it is not implemented as ordinary syntax lowering or
a host operation.
The existing [bounded UTF-8 validator](file-capability-language.md#private-bounded-validator-regression)
and its admission boundary remain unchanged.

## Acquisition and return boundary

A future checked driver may acquire one fixed literal trusted scratch file
`input.txt` with a literal limit N in 0..16. It uses the existing bounded
read/probe acquisition skeleton: validate the initialized path, open once,
reserve main and disjoint one-byte probe owners, read exactly remaining
positive spare capacity, and observe actual EOF or an ordinary error. At
exactly N it performs a positive probe, even for N=0; a positively returned
probe byte means oversize, not a complete prefix.

On observed EOF only, a new staged `SnapshotPrefix` operation copies the
initialized main prefix into three independent ordinary u64 lanes:

- `used = |prefix| <= N <= 16`.
- `lo` and `hi` contain bytes 0..7 and 8..15, respectively, in little-endian
  order; every inactive byte is zero.
- The snapshot preserves the file and main/probe resources. It is not a
  borrowed pointer, descriptor, owner token or UTF-8 classification.
- Close once, consume the file on either ordinary close result, and drop all
  created owners. Only successful close and exact completed acquisition
  publish the Copy snapshot; otherwise it is discarded.

The staged typed return is a disjoint `Ready { lo, hi, used }` or
`Failed { code }` (the intended source return is `Result<FilePrefix,u8>`).
Codes are 2 read error, 3 open denial, 4 oversize, 5 allocation denial,
6 invalid path, 7 close failure. A successful observed EOF followed by a
close failure returns 7, never Ready. Close failure also takes precedence
over any other primary result for a successfully opened file. No consumer
function is called in this acquisition graph, including on failure.

The shared acquisition roles and invariants are constructed from the existing
compiler-owned bounded file-validator skeleton. Its old UTF-8 finisher is
replaced by the separate EOF-guarded snapshot and post-close result branch.
The structural check reconstructs the exact new graph and compares typed
locals, operations, edges, invariants, variant, effects and postconditions.
No caller-supplied path, shape, snapshot or proof is accepted. Structural
tests exercise each limit, the disjoint positive probe, exact cleanup and
mutation rejection.

The dedicated staged source check matches the exact record declaration,
result construction, snapshot assignment, failure branches and clauses,
using the shared acquisition/loop role matcher rather than accepting the
old validator's UTF-8 finisher. It rejects extra statements, wrong roles,
arbitrary path construction, incorrect snapshot guards and any consumer
call. Its tests are structural, not execution evidence.

## Local relation and schedule reference

The independent `rable_logic::file_prefix_rule` checks the local transport,
positive probe, lifecycle and consuming-close relation without an application
classifier. `rable_semantics::file_prefix_reference` rechecks and follows the
actual staged graph with supplied abstract replies, typed scalar operands and
independent `FileFrame` buffer/descriptor state. It records exact initialized
prefixes and evaluates a byte snapshot only after observed EOF; Ready requires
successful close and all drops. Separate differential regressions compare
reachable ordinary outcomes and packed lanes to the local transport rule;
missing, malformed or incomplete replies never enter that terminal projection.
The local rule includes structurally required but infeasible fixed-path edges;
its symbolic reason is not evidence that the actual graph reached that edge.
These finite reference observations do not construct a source-bound proof
witness or admit a public or native file effect.

## Separate symbolic proof boundary

The checker accepts only the sealed parsed-source binding, not a
caller-supplied raw graph, rule or snapshot. It first rechecks structural
identity, then independently binds each actual block, distinct typed role,
effect and clause to the local FilePrefixRule. It replays the bulk induction
over arbitrary acknowledged blocks, including the zero-bound positive
probe, and audits each finite terminal *family* by traversing the actual
acyclic graph with symbolic prefix contents. The one recurrent Data edge is
covered by the inductive rule; the terminal audit allocates no concrete
input bytes. Syntactically infeasible fixed-path denial and zero-bound main
read edges are also checked for structure and cleanup, but are not reported
as possible ordinary outcomes.

For the abstract snapshot operation, each extent in 0..N is checked with
independent symbolic octets, not sample bytes. The two affine lane
expressions are derived by base-256 recursion. Coefficient-wise Euclidean
decomposition for each digit and checked range bounds establish the exact
little-endian representation, zero inactive digits and fit in u64 for
arbitrary octets. This is a proof of the staged mathematical representation,
not of native loads or machine-code execution.

The independent terminal audit tracks created and consumed roles, exact
snapshot provenance, observed EOF versus read/probe failure, close
precedence and the published Ready/Failed shape. EOF permits a copy of the
same acknowledged symbolic prefix, but only successful close and all drops
permit that Copy result to escape. Unknown, incomplete, abnormal or
non-returning host responses do not establish ordinary return. The
condition on ordinary host return is not a wall-clock guarantee.

Independent schedule interpretation and differential observations are
separate evidence, not ingredients that construct the proof witness.

## Standalone composite source projection (not a composed proof)

The [entry fixture](../compiler/rable-mir/tests/fixtures/file-prefix/composite-entry-draft.rb.txt)
is appended to the acquisition fixture as one standalone parsed source.
`check_file_prefix_composite_source` checks precisely its one record and
three declarations: `acquire_prefix`, ordinary `analyze` and effectful
`main`. Imports, unrelated declarations and extra effectful operations are
outside this initial profile. The acquisition declaration and record become
the existing checked source partition. The actual analyzed declaration,
including its body and contracts, lowers through the same ordinary
prefix-continuation projection; its wrapper requires only arbitrary words
with `used <= N`. Both partitions share the
bound extracted from acquisition, not supplied by a caller.

The exact main AST evaluates the acquisition once and matches its immutable
typed Result. Only Ok returns `analyze(prefix.lo,prefix.hi,prefix.used)`,
using the actual snapshot fields in order. Only Err returns the exact
expression `128 + code`. Neither branch performs another operation, calls
an extra helper, or accepts a caller-selected payload. Both partitions and
the entry are reconstructed from the entire retained source, not from
separately supplied graph identities. This checks source shape, not the
truth of the helper or entry clauses.

## Required next layers (not implemented)

1. Independently prove both exact partitions, then bind the actual main
   call and error expression to their symbolic guarantees. The ordinary
   continuation must prove its helper preconditions and result <= 127 over
   the entire input domain; the acquisition proof must establish normal
   successful cleanup and the exact Copy payload before the helper call.
   Its transport failure codes 2..7 must make the u8 addition defined and
   produce distinct high statuses 130..135 without any helper invocation.
   No consumer may run while any acquisition resource remains live.
2. Before considering a public executable route, establish separate native
   lowering, artifact correspondence, independent decoded and controlled
   host validation and explicit bounded failure behavior. User-selected file
   paths, an unrestricted file API or a generic native effectful calling
   convention are outside this staged profile.

Nothing in this note permits building or running the fixture, publishing a
file artifact, loading caller-selected files, or treating interpreter budgets
as isolation.