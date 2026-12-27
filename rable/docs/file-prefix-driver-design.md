# Bounded fixed-file prefix composition

**Explicit bounded build profile.** The source-bound symbolic acquisition remains a distinct checked component.
`rable_mir::file_prefix::FilePrefixPlan` is a separate structural candidate.
The concrete [source fixture](../compiler/rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt)
is recognized by `lower_file_prefix_source`, which returns only the exact
staged graph. `check_file_prefix_source` instead retains the actual parsed
source and its immutable checked graph. The separate
`rable_logic::verify_file_prefix` checker rechecks that binding and the
symbolic acquisition/cleanup, arbitrary-octet packing and typed outcome
obligations. Its witness is not an ordinary, native or public CLI admission.
The conceptual `file_prefix_snapshot` intrinsic is recognized only at the
exact EOF-guarded site. It is not ordinary syntax lowering or a public host
operation; the separate private composite model lowers it as described below.
The existing [bounded UTF-8 validator](file-capability-language.md#private-bounded-validator-regression)
and its admission boundary remain unchanged.

## Acquisition and return boundary

The staged checked driver may acquire one fixed literal trusted scratch file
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

## Standalone composite source projection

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

## Sealed composed proof and private scalar boundary

`verify_file_prefix_composite` independently verifies both exact partitions,
then binds the actual main dispatch to their guarantees. The ordinary
continuation proves its helper's preconditions and result <= 127 over
arbitrary input lane values with `used <= N`. The acquisition proof
establishes exact Copy snapshot provenance and successful consuming cleanup
before the helper can run. The defined transport failure codes map to
130..135 without a helper call. The `VerifiedFilePrefixComposite` retains
that exact source and its checked plan. Its borrowed `PrivatePrefixAbi`
exposes only the exact verified ordinary wrapper and helper graph, bound
and reachable proof checks to the compiler's internal caller. This does not
weaken the public ordinary scalar-entry selection rules or create a public
native admission token.

## Private decoded machine regression

The private model-only fixture lowers the exact composite acquisition plan using the
existing bounded buffer and file runtime. At observed EOF it reads only
the initialized prefix, packs the lanes and extent, closes and drops the
resources, and invokes the scalar wrapper only on Ready. Its privately
linked image is retained nonexecutable, with exact object/text binding;
the independent x86 model observes the actual descriptor operations,
allocation roles, initialized bytes, scalar call arguments and return, and
process status. Transport failure takes the high status branch without a
scalar invocation. Incomplete, malformed or changed inputs and images
are rejected rather than projected to an ordinary result.

The private regression compares **57 complete abstract schedules** for two
distinct analyzers (including asymmetric high-lane bytes), all 18 open-denial
stages, allocation/read/close outcomes and a zero-bound positive probe with
both the exact source reference and independent literal expectations. It
observes **15 actual decoded helper calls and 42 terminal no-call outcomes**.
These are decoded model observations of machine code, not host file
execution, physical cleanup traces, or proof of arbitrary machine behavior.

## Controlled private physical Linux regression

For the exact two benign N=16 analyzer fixtures, the physical regression
separately links executable images (the model-only images remain
nonexecutable). Each held image passes the complete success and transport
corpora, nonordinary and source-rejection controls, and independent literal
predictions for the physical cases before either child runs. Observed
**20 normal Linux exits** match the literal source classifications across
empty, missing, ASCII, non-UTF-8, exact-bound and oversized scratch inputs.
The private input file, unused stdin and empty stdout/stderr remain
unchanged. This is ordinary exit and fixture-integrity evidence, not proof
of host read partitions, memory cleanup or universal machine refinement.

## Explicit native build and limits

```sh
scratch=$(mktemp -d)
target/debug/rable build examples/closed-file-prefix/main.rb --profile file-prefix -o "$scratch/prefix"
printf '7' > "$scratch/input.txt"
(cd "$scratch" && ./prefix)
# exit 3; no stdout
```

The separate `build --profile file-prefix` requires an unused explicit
output path, Linux x86-64, trusted source, and the exact standalone source
shape above. Ordinary `build`, `run`, `validate`, `verify-resource`, and
other explicit profiles do not fall back to it. The source loader reads
only the specified source snapshot, rejects module/import/visibility
markers, and never opens a caller-supplied runtime input file at build time.

The build checks representative abstract schedules on the exact retained
machine image before any controlled process: all reachable transport
families and returned close outcomes, every modeled open-denial stage,
positive reservation denial, main/probe terminal responses, each extent
0..N with selected literal byte patterns and whole/fragmented reads.
These are finite representatives, not an exhaustive enumeration of all
byte values or host behavior. Exact designated incomplete/malformed/invalid
policy negatives must reject; unrelated errors cannot satisfy a negative
control. The complete model corpus (including physical-row rechecks) is
bounded by 96 cases, 7 negative checks (at most 8), 5,000,000 instructions
per case and a 32,000,000-instruction aggregate complete-case guard. A proof
or reference/model exhaustion is non-admission.

Only after all applicable model and negative checks succeed, the build
executes the original retained candidate on at most six generated private
scratch cases (missing/empty, varied bounded bytes, and overlong input).
The expected exit is determined from the independent source/model for each
exact fixture. Each child has a five-second timeout and the corpus a
twenty-second bound; fixture bytes and stdio must remain unchanged, and the
process must return normally. These host observations check exit status and
scratch contents/stdio, not physical allocation/read/cleanup trace or every
modeled error. The original exact image is checked again before atomic
same-filesystem no-clobber publication.

When a user later launches the emitted ELF, it opens fixed relative
`input.txt` in the chosen trusted working directory, read-only, with a
literal bound N <= 16 and one positive probe. It does not choose arbitrary
paths or provide a general filesystem API. No independent security audit,
adversarial sandbox, namespace confinement, arbitrary host guarantee or
universal backend refinement follows from these checks. Use trusted code,
binaries, tools, working directories and file data.
