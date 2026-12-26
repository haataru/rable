# Staged bounded file-prefix acquisition

**Staged typed-source, graph and local reference checks only.**
`rable_mir::file_prefix::FilePrefixPlan` is a separate structural candidate.
The concrete [source fixture](../compiler/rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt)
is recognized by the dedicated parsed-source checker
`lower_file_prefix_source`, which returns only the exact staged graph. It
does not establish a source proof or admit native effects or a public command.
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
These checks establish neither a source-bound proof token nor a public or
native file effect.

## Required next layers (not implemented)

1. Bind the local acquisition relation and exact snapshot/cleanup obligations
   to the checked source graph: exact observed length and bytes, error
   precedence, initialized Copy lanes, and no live owner/file when a success
   consumer becomes callable. An incomplete or abnormal modeled schedule is
   not an ordinary return, and abstract proof is not native admission.
2. Add a separate source-bound proof token and connect it to the independent
   staged reference before considering any controlled machine observations. The eventual
   ordinary pure consumer receives only a checked Copy snapshot after
   acquisition. User-selected file paths, an unrestricted file API or a
   generic native effectful calling convention are outside this staged
   profile.

Nothing in this note permits building or running the draft, publishing a
file artifact, loading caller-selected files, or treating interpreter budgets
as isolation.