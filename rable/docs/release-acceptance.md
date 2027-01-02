# Research release acceptance checklist

Use this sheet for **one immutable candidate commit**, not a moving branch.
The gates below are ordered: if a required behavior is absent, record the
gap before packaging. A checked box refers to evidence for that commit,
not to the existence of a test script.

## 1. Can a new user verify and run ordinary source?

From the repository root, enter `rable/` on x86-64 Linux with the toolchain
and host dependencies from [CI](../../.github/workflows/ci.yml). These are
the user-facing smoke checks, not a substitute for the full CI jobs:

```sh
cargo build --locked -p rable-cli
target/debug/rable verify --json examples/verified_calls.rb
bash tests/integration/check-measurement-report.sh target/debug/rable
bash tests/integration/check-bulk-stream-source.sh target/debug/rable validate
python3 -B tests/integration/check-line-report-entry.py target/debug/rable
python3 -B tests/integration/check-stream-report-entry.py target/debug/rable
```

| Gate | What is already exercised | Accept this candidate only when |
| --- | --- | --- |
| [ ] Contract checking | [Verified calls](../examples/verified_calls.rb) and [the measurement harness](../tests/integration/check-measurement-report.sh) | The valid program is admitted. Each of the harness's three wrong assertions is **refuted in the intended function**, not merely rejected by parsing. Attempting to build each into a fresh output path leaves it absent. |
| [ ] Modules, collections and native output | [Measurement source](../library/measurement_report.rb) imports the sorted collection. Its independent oracle also covers absent and repeated values. | From a fresh checkout, the ELF exits with **7** and the MIR and decoded model both return **0xffff8000800a0207**. Retain the native and modeled results separately: Linux exit status exposes only the low byte. |
| [ ] Real input and output | [Bulk stream](../tests/integration/check-bulk-stream-source.sh) and the [public line report](../tests/integration/check-line-report-entry.py), including actual imported temperature parser and formatter. | Run native and decoded checks for both profiles. Require one built ELF on different benign inputs; exact stdout bytes, status, consumed input and controlled failure; record single-line/bulk bounds and distinguish model-only cases. |
| [ ] Reusable bounded stream state | [Public stream acceptance](../tests/integration/check-stream-report-entry.py), including the temperature and generic binary report projects. | Build each ordinary checked source once. Compare the 17 literal native observations, source/decoded gate accounting, precise output/status/input position and unchanged artifact, plus false-proof rejection. Distinguish model-only failure schedules from controlled Linux errors. |
| [ ] Explicit closed allocation profiles | [Resource byte owners](bounded-resource-build-profile.md) and [typed Copy elements](bounded-typed-sequence-build-profile.md). | The exact explicit builds pass their complete bounded source/role or byte-model/decoded histories and no-clobber publication. Resource build is model-only; run the fixed native resource regressions separately. The original typed-sequence route also performs one controlled ordinary process check. Proof-only, unsupported graph/element and false proof cases emit no artifact; ordinary default and I/O routes remain unchanged. |
| [ ] Nested typed outcomes | [Direct nested Copy sum acceptance](nested-copy-sum-acceptance.md) exercises guarded `Result<Option<...>,...>` and nested private calls. | Ordinary native/model observations agree; forbidden indirect ownership/aggregate forms, incorrect guards and excess depth or word limits are rejected without an ELF. |

The full [CLI contract](cli.md) matters: an unknown obligation is neither a
counterexample nor a successful proof. Abstract typed-sequence commands can
succeed without executable admission. Do not list these programs as examples
that a user can build.

## 2. Can one program combine the pieces?

**Bounded one-line and repeated-line reports are supported; the broader
functional gate remains open.**
The native [line-report profile](bounded-line-output.md#bounded-report-executable)
combines real stdin/stdout with an ordinary pure continuation. Its public build
checks the exact continuation, extent and private calling convention, then
validates the candidate on a fixed corpus of decoded and controlled native
observations. The [temperature example](../library/temperature_line_output_example.rb)
uses reusable modules for numeric parsing, typed failure and output formatting.
It is not a general effectful ordinary entry: one attempt stores at most 16 input
bytes, observes at most 17 completed reads, and writes at most 16 output bytes.

```sh
target/debug/rable build-line-report library/temperature_line_output_example.rb -o /tmp/temperature-report
printf '91 92\n' | /tmp/temperature-report  # above 0 (exit 2)
printf '20 80\n' | /tmp/temperature-report  # clear (exit 0)
```

Use a fresh output path; the second input uses the same artifact. The public
[acceptance harness](../tests/integration/check-line-report-entry.py) also checks
raw binary prefixes, empty/partial EOF, overflow, initial read and write errors,
exact consumed offsets and no-clobber publication. The build corpus distinguishes
modeled prefix-read errors, partial/failed writes and incomplete observations
from cases actually controlled on Linux. For a research candidate, record its
own completed build and independent oracle results rather than inferring a run
from the existence of this harness.

The separate [bounded repeated-line profile](bounded-stream-public-acceptance.md)
combines the ordinary [stateful temperature library](temperature-stream-step.md)
with real stdin/stdout. Its pure [initializer and transition](temperature-stream-profile-example.md)
carry the alarm streak across completed lines and compose the same parser,
typed nested outcomes and report formatter without implementing host operations
in those ordinary functions. The checked public route supplies the bounded
transport; one actual native ELF handles multiple lines. At most 32 line
attempts, 16 stored input bytes and 16 output bytes per line are admitted;
state commits only after a complete report.

```sh
target/debug/rable verify-stream-transition library/temperature_stream_profile_example.rb
target/debug/rable build-stream-report library/temperature_stream_profile_example.rb -o /tmp/temp-stream
printf '91\n92\n93\n70\n' | /tmp/temp-stream
```

The expected output is `no new alarm`, `open above 0`, `no new alarm`,
`no new alarm` on four lines, followed by process stop 0 at empty EOF.
The [independent acceptance harness](../tests/integration/check-stream-report-entry.py)
also checks the generic binary report, actual initial descriptor errors,
terminal precedence, output bounds, artifact identity and unread suffixes.
The source status remains application data; only the transport stop determines
the process exit. Failed writes after accepted bytes and incomplete schedules
remain model-only cases, not simulated physical observations.

The larger systems-language milestone still requires general reusable
heap-backed typed collections and file-processing composition.
The [closed typed-sequence build](bounded-typed-sequence-build-profile.md)
adds native storage for a narrower one-frame Copy-scalar or flat-record
representation. The [closed resource build](bounded-resource-build-profile.md)
separately admits bounded compositional `Vec<u8>` helpers and ownership. These
are not general heap-backed typed collections or unrestricted lifetimes.
The [private cyclic file validator](file-capability-language.md#private-bounded-validator-regression)
has 45 complete decoded/reference cases and ten controlled scratch-file
Linux cases; it has no public cyclic file build route. Record these
private/model-only checks separately from the already admitted bounded public
profiles, and do not list them as user-buildable applications.

- [ ] Specify the input format, resource bound, observable outputs and failure
  outcomes before comparing implementations.
- [ ] Build **one** native artifact for each stated configuration. Feed it
  different inputs without changing or recompiling its source. Cover empty,
  typical, exactly-full and over-limit inputs plus typed failures. Compare
  precise output, status and preservation of unread input where promised.
- [ ] Compare the reference/decoded observations on the same fixtures, and
  distinguish physically controlled Linux outcomes from modeled ones. Record
  every unsupported path. No application-specific compiler rule or host
  implementation substitutes for missing language functionality.

The one-byte, bounded byte-loop and bulk-loop profiles remain intentionally
restricted to their own typed operation and control-flow models. They do not
admit arbitrary reusable numerical aggregation in an effectful loop. The
ordinary [active-time report](../library/active_time_report.rb) composes verified
collection modules over a fixed trace. These examples are complementary,
not evidence of unrestricted I/O or native ownership.

## 3. Can someone reproduce what is being released?

- [ ] Record the candidate SHA, clean source checkout, target triple,
  tool versions and lockfiles. Link the completed CI run **for that SHA**,
  including the compiler, standalone Tessera and standalone x86-model jobs.
  A passing parent commit is not evidence for the candidate.
- [ ] Build the documented artifact twice from clean inputs in separate
  environments. Record exact commands and SHA-256 digests. If the outputs
  differ, investigate and describe the difference; don't claim
  byte-for-byte reproducibility based on successful builds alone.
- [ ] Test installation and the smoke workflow using the packaged artifact,
  outside the developer checkout. Specify which tools/libraries are needed
  by the compiler and which are needed by its output. Include the
  [license](../../LICENSE) and [limitations](../../.github/SECURITY.md).
  Include any notices and license texts required by distributed third-party dependencies.
- [ ] Record open correctness issues, unsupported profiles, skipped checks
  and the owner's release decision. A research release does not certify
  the full [systems-language MVP](mvp-acceptance.md).

See the [local clean-build reproducibility runbook](local-release-reproduction.md)
for the capped workstation procedure that produces and compares two clean
local compilations without claiming independent-host evidence.

### Package and compare the candidate

On x86-64 Linux, use Python 3.11+ and Git in a checkout containing the
candidate commit. The [local package tool](../tools/research-package.py)
takes **already-built** binaries. It neither compiles nor downloads anything.
For example, after building the same candidate in two independent environments:

```sh
candidate=$(git rev-parse HEAD)
tool=rable/tools/research-package.py
python3 "$tool" create /tmp/rable-candidate.tar --candidate-sha "$candidate" \
  --rable /path/to/build-A/rable --tessera /path/to/build-A/tessera
python3 "$tool" check /tmp/rable-candidate.tar --candidate-sha "$candidate" \
  --rable /path/to/build-B/rable --tessera /path/to/build-B/tessera
```

The uncompressed tar contains `bin/{rable,tessera}`, the license,
security limitations, both Cargo lockfiles, four smoke fixtures, and a
JSON manifest under `rable-linux-x86_64/`. Candidate text and package
versions come from the specified Git commit, not local file changes.
The manifest records the byte count and SHA-256 of every payload member.
Names, timestamps, order, owner and file modes are normalized. Creation
does not overwrite existing output; the output filesystem must support
hard links. The check regenerates the expected archive digest in memory
as a stream and compares all bytes via SHA-256, including tar metadata
and padding, without unpacking or executing the archive. A mismatch exits 1.

Checking against build A tests packaging only. To establish independent
build reproducibility, record how build B was produced and pass its actual
binaries to the check. Neither the manifest nor its checksum authenticates
the publisher, derives the target or source revision from the binaries,
or shows that they work. Run the separate smoke below against the unpacked
`bin/` files from the locally created archive. The packaging regression
checks use inert input bytes: `python3 rable/tests/integration/test-research-package.py`.

### Runnable artifact smoke

From a clean checkout of the candidate, use Python 3.11+ on x86-64 Linux
(including WSL2). Supply the already-built, unpacked executables and the
candidate's full Git SHA and versions; the script never invokes Cargo,
downloads dependencies, installs tools or publishes anything:

```sh
python3 rable/tests/integration/research-release-smoke.py \
  --candidate-sha "$(git rev-parse HEAD)" \
  --rable-version 0.1.0 --tessera-version 0.1.0 \
  --rable /path/to/unpacked/rable --tessera /path/to/unpacked/tessera \
  > smoke.json
```

Replace the example versions with those of the candidate. The temporary
directory (honoring `TMPDIR`) must be outside the checkout. The smoke copies
only the two binaries and four versioned fixtures into that directory and
runs the copies from there; it does not rely on an installed CLI or the
current directory of the caller. The compiler still needs its documented
Linux tools and solver library. No additional compiler is needed to run the
resulting ELF.

The JSON evidence (schema version 1) contains hashes and ELF header
observations for both executable tools, hashes of the fixtures, the observed
generated ELF hash, host information, commands, actual and expected process
exit codes, output and pass/fail for each check. It requires the standalone
answer process to return **42**, and `validate` to report both the same
native exit and the full modeled 64-bit return. A false Rable contract and
an invalid Tessera proof must be rejected, not merely fail to open a file.
The script exits 0 only when all checks pass; any missing artifact,
unsupported host or failed check produces failure evidence and exit 1.

For a candidate that supports [typed pure byte stdio](typed-pure-byte-stdio.md),
append `--typed-byte-stdio` to the same smoke command. This adds seven checks
to the seven baseline checks without changing the research archive layout:
copy the standalone source from this checkout, verify it without executable
admission, perform one dedicated checked native build, and run the very same
ELF with inputs `a`, `z`, and EOF. The runtime checks use an empty `PATH`,
exact output bytes `A`, `Z`, and no output, and unchanged ELF hashes. The
derived false helper must be refuted and leave no output file when built.
This opt-in profile requires the compiler's pinned Rust toolchain as well as
the documented Linux host tools; the generated executable needs none of them.
As with baseline smoke, the source fixture comes from the checked-out
candidate, not from an externally supplied program or an unpacked archive.

For a candidate that supports [bounded native line reports](bounded-line-output.md#bounded-report-executable),
append `--line-report`. This adds eleven checks independently of the byte-stdio
option, without changing the research archive layout. The smoke copies the
self-contained `raw_echo.rb` fixture from the same checkout, verifies its
proof-only output continuation, and builds one executable through the public
checked `build-line-report` command. The full fixed translation-validation
corpus must complete before the local output is published. The proof, build,
six controlled runtime observations, no-clobber check,
and two false-contract checks are recorded individually (eleven additional
checks in total). The same immutable ELF is exercised with LF and an unread suffix,
partial and empty EOF, a full 16-byte binary prefix and LF, an overlong line
that stops at byte 17, and an initial stdout error. Each runtime observation records exact
stdout bytes, process status, consumed input offset, empty `PATH` and unchanged
ELF digest. The initial write failure returns 255. Rebuilding to the existing
output must fail without modifying it. A deliberately false status contract
must be refuted by verify and build and must not emit any artifact.

This is one-line bounded I/O, not repeated input, arbitrary descriptors,
general host progress, a native multi-line program or a security audit. It uses
its existing controlled validation, including model-only cases; the six package
runtime observations are genuinely native. If both optional profiles are enabled,
the smoke has 25 checks (7 baseline, 7 byte-stdio, 11 line-report). The dedicated
line-report compiler build may take several minutes; no proof budget is changed.

For a candidate exposing the [bounded native stream-report command](bounded-stream-public-acceptance.md),
append `--stream-report`. This adds thirteen independent checks: copy the
ordinary two-module `examples/stream-report` project into the external smoke
directory (including its imported `support.rb`), verify its pure transition,
and build one ELF through the public checked `build-stream-report` command.
The build's source-derived modeled and controlled native validation must pass;
its counts must partition correctly, with at most twelve internal controlled
native cases. The smoke separately runs the same immutable ELF eight times:
multiple complete lines, empty EOF, binary input followed by partial EOF,
application stop with unread suffix, overlong input, the 32-line cap,
initial read error, and initial write error. It checks exact bytes, process
stop, consumed input offset, empty stderr, empty runtime `PATH` and unchanged
ELF hash. Source status 255 remains application data; an unsuccessful output
write is process stop 6, not 255. Rebuilding to the existing path must fail
unchanged. A concretely false initializer must be refuted by verify and build,
without an output artifact.

The three optional I/O profiles give 38 checks (7 baseline, 7 byte-stdio,
11 line-report and 13 stream-report). For candidates exposing the explicit
[closed resource build](bounded-resource-build-profile.md) and
[closed typed-sequence build](bounded-typed-sequence-build-profile.md), also
append `--resource-profile` and `--typed-sequence-profile`. They add 13 and 25
checks respectively, using fixed fixtures copied from the exact checkout
with no change to the binary archive layout: proof-only reports, exact
complete modeled counts,
controlled ordinary expected exits and unchanged published ELFs, rejected
false contracts and unsupported bounded shapes, and no-clobber. All five
optional switches together give 76 expected checks. Record actual observed
results for both unpacked canonical-path local compilations; registration
alone is not evidence that an archive passed. Older candidates without an
executable profile may retain the corresponding earlier smoke.
The stream command is restricted to at most 32 line attempts, 16 stored
input bytes and 16 output bytes per line; it is not unrestricted I/O or a
general host-progress or backend refinement theorem. Python drives the smoke
only; the resulting Linux program needs neither Python nor C application
glue. This is a rehearsal of unpacked release tools, not an official release.

For candidates exposing `build --profile file-prefix`, append
`--file-prefix-profile`. This adds nine checks independently of the five
previous opt-ins (85 in total when all six are enabled). Copy the standalone
`examples/closed-file-prefix/main.rb` source into the external smoke workspace
and perform one checked native build. Check the source-derived representative
partition, seven negative controls and the six internal controlled ordinary
exits. The compile-directory `input.txt` is a distinct overlong sentinel and
must remain unchanged. The five further native observations reuse exactly one
published ELF in separate trusted scratch directories: missing input (131),
empty (0), one byte (3), a full 16-byte prefix (2), and a 17-byte overlong
file (132). Each records the literal expected exit, exact unchanged scratch
file or preserved absence, empty stdout/stderr, untouched stdin and unchanged
ELF digest. A duplicate output and dangling output link are rejected unchanged;
a false ordinary helper contract must be refuted without producing an ELF.
These are finite file-prefix profile observations in controlled directories,
not exhaustive input bytes, physical resource traces, arbitrary file paths,
filesystem confinement or a security audit. The executable opens only the
fixed relative `input.txt` at runtime; the profile requires a trusted working
directory. No archive layout changes or packaged source discovery are needed.

For candidates exposing composed owner calls, add `--composed-typed-sequence-profile`
for 13 more checks. The fixed `take-return.rb` and `fresh-owner.rb` examples
verify the closed-main owner-transfer relation, build through the same explicit
typed-sequence profile, and report four full modeled histories and ordinary
exits 173 and 181. Each unchanged published ELF is observed once again with
unused input in the temporary workspace. A false source contract and a proved
but outside-native helper reserve are denied; existing and dangling outputs
remain unchanged. The separate `--whole-owner-loan-proof` adds two checks:
the documented shared/exclusive source and a refuted return contract both
report proof-only JSON, never building or running a loan executable.
All eight opt-ins therefore specify 100 checks. For a candidate exposing the
explicit `closed-utf8-owner-sequence-proof-only` profile, `--utf8-owner-proof`
adds two more verification-only checks (102 total). The fixed
`utf8-owner-roundtrip.rb` source combines the independently checked truncated
UTF-8 repair and String-return relations: `E2 82` rejects and preserves its raw
owner, then an appended `AC` completes the character, a consuming helper
returns the same String and `string_into_bytes` recovers the raw owner.
The positive JSON must show two modeled paths and three conversions, the
negative helper capacity contract a refuted old/actual `utf8-text` snapshot
with identical capacity and initialized bytes. No String executable is
built or run. Registration alone is not evidence of successful unpacked
acceptance on any candidate.

For a candidate exposing the four newer public model-only build routes, the
independent additive switches are:

| Opt-in | Fixed profile and source | Checks |
| --- | --- | ---: |
| `--text-profile` | `build --profile text`, `text-status.rb` | 4 |
| `--mixed-typed-sequence-profile` | one-frame `build --profile typed-sequence` with both Pop and Replace, `mixed-status.rb` | 4 |
| `--scoped-loan-profile` | `build --profile scoped-loan`, direct exclusive loan to a Unit helper, `scoped-loan-status.rb` | 4 |
| `--file-fold-profile` | `build --profile file-fold`, ordinary verified fixed-file checksum roots at 4096 bytes | 4 |

Each copies its fixed source to a private smoke working directory, invokes
only the supplied compiler for the new checks, and requires the profile's
model-only summary, exact modeled corpus counts/outcomes, ELF64 x86-64 ET_EXEC
metadata, single-link mode 0500 artifact and unchanged source. Existing
output and dangling output links must be refused without clobbering;
a well-typed false contract must be refuted without producing an artifact.
The file-fold smoke leaves the fixed runtime input as a dangling link and
requires it to remain untouched, while checking the independently calculated
modeled checksum/status set. The smoke never starts these four generated
executables; separate fixed native tests and actual candidate acceptance
remain required to claim physical execution. The model-only extensions add
16 checks (118 with all thirteen opt-ins), without changing the prior 102.

For a candidate exposing the public heap-map capacity tiers, the additional
`--heap-map-profile` switch adds 16 compiler-only checks (134 with all
fourteen opt-ins). It copies four separately named fixed sources outside the
checkout: narrow collision/move and retry (tier 8, modeled ordinary
statuses 37 and 11), plus the tier-16 and tier-64 sources (61 and 107).
Each requires the exact two-line model-only report, selected tier, complete
and shorter allocation-history counts, and modeled exit set. The four
ELFs must be regular singly linked mode-0500 x86-64 ET_EXEC files with
unchanged identities, modes and SHA-256 across the refusal checks
(existing output, false contract, dangling output). No generated map ELF
is executed by this smoke; separately controlled native fixtures are
distinct evidence. Registration of this switch does not establish that a
packaged candidate has passed it.

For a candidate exposing the public 256-slot tier, the separate
`--heap-map-256-profile` switch adds four checks (138 with all fifteen
opt-ins). Its fixed source reserves 128 slots, inserts the two colliding
keys, replaces/removes one, then reserves 256 and transfers ownership.
The literal compiler report selects tier256 with four full modeled
allocation histories (modeled returns 0,0,113,113 in D/A order), zero
shorter complete and three shorter incomplete histories, and modeled
ordinary exit113. The same ELF metadata, source/hash, no-clobber,
false-contract and dangling-output refusal checks apply; this generated
ELF is not executed by the smoke. This candidate's compiler report also
lists all supported capacities through 256 for the four earlier
heap-map fixtures; their selected tiers, counts and outcomes do not
change.

For a candidate exposing the public typed Slots8 map dialect,
`--typed-heap-map-profile` adds eight compiler-only checks (146 with all
sixteen opt-ins). The bool/i16 fixture reserves two slots, inserts and
replaces a negative i16 payload at key false and returns lookup status
(complete returns 0,1; one shorter incomplete history; normal status1).
The i16/u8 fixture inserts value91 at signed key −1, reserves four
slots, transfers ownership and returns the payload (complete returns
0,0,91,91; three shorter incomplete histories; normal status91).
Both have zero shorter complete histories. The exact two-line compiler
summary selects typed bool/u8/i16/u64 Copy keys/values, tier8 and capacities
0/2/4/8, not the legacy wider u64/u64 dialect. Both unchanged fixed source
files and the same exact ELF metadata, hash, false-contract/no-clobber
and dangling-output checks are required. No typed map ELF is launched
by this smoke; fixed physical regression and explicit candidate
acceptance remain separate evidence.

For a candidate exposing the public sparse 4096-slot profile,
`--heap-map-4096-profile` adds four compiler-only checks (142 with the
fifteen earlier opt-ins, or 150 with both typed and sparse map extensions
and all seventeen opt-ins). The fixed source reserves 512 slots, inserts
colliding keys 511 and 4607, removes the first and replaces the second
with value89, attempts reserve4096 and returns the retained payload.
The complete DD,DA,AD,AA exits are 0,0,89,89; zero shorter complete and
three shorter incomplete histories. The exact two-line report must select
4096 slots in the u64/u64 dialect and state both sparse work limits:
16 stored operations and two positive reserve sites. The earlier smaller
legacy reports still list only capacities through 256; typed reports
remain Slots8. The same source bytes/hash, fresh mode-0500 singly linked
x86-64 ET_EXEC hash and identity, refuted contract, no-clobber and dangling
output refusals are required. No generated map ELF is launched by this
smoke. This is sparse capacity support, not unrestricted 4096-element
membership or a general heap/I/O profile.

For a candidate exposing the public heap-set profile, `--heap-set-profile`
adds eight compiler-only checks (158 with all eighteen opt-ins). The
u8-key fixture reserves four slots, inserts the same key twice, attempts
reserve2 and returns duplicate status. Complete DD,DA,AD,AA results are
2,2,1,1; shorter [A] completes with status1, [] and [D] are incomplete.
The bool-key fixture reserves two slots, inserts/removes false, moves and
drops the owner and returns removed presence; complete D/A results are
0,1, and its sole shorter prefix is incomplete. Both modeled normal
statuses are 1. The exact two-line report must select heap-set, bool/u8/
i16/u64 Copy keys, capacities 0/2/4/8, Slots8, its exact full/short counts
and exit set, and state that duplicate insertion is read-only. The same
source bytes/hash, mode-0500 singly linked x86-64 ET_EXEC hash and identity,
refuted contract, no-clobber and dangling-output refusal checks apply.
Neither generated Set ELF is executed by this smoke; fixed physical
observations and candidate acceptance remain distinct.

Package assembly itself remains offline and never invokes the packaged tools.

The SHA, version and target triple are packager assertions, not extracted
from executable version metadata. The ELF header checks only establish the
recorded ISA, class and byte order; binary hashes identify the supplied
artifacts, not their correspondence to source. This is a package smoke,
not the twice-built reproducibility test, dependency inventory, complete
CI, application composition gate or release approval. Record those
separately for the same immutable candidate.

For each candidate, keep one short evidence record: **commit and platform;
tool versions; commands and exit statuses; native vs. modeled observations;
artifact name and digest; CI run; unresolved gates**. Leave unsupported or
untested entries explicitly marked; do not infer them from test counts.
