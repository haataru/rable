# First research release: scope and remaining work

This is a release-readiness inventory of the source tree, not a certificate,
test-run report or release approval. The existing [functional MVP acceptance
gate](mvp-acceptance.md) is the broader goal: a language suitable for a real
systems project. A first, explicitly limited research release is a separate
decision. The project is not yet a complete general-purpose systems language.

## What the repository currently provides

| Profile | Evidence and boundary |
| --- | --- |
| Ordinary executable language | Typed explicit-local MIR, checked fixed-width words, contracts, finite arrays, nominal records and [direct nested Copy sums](nested-copy-sum-acceptance.md), type/const specializations, local modules, nonrecursive calls, bounded slices and scoped loans. The [CLI](cli.md) checks functions and supplies private admission to Cranelift for supported source. Linux ELF and the restricted freestanding scalar object ABI are separate targets; neither is a general OS target. |
| Closed executable effects | Restricted dynamic byte/String owners, explicit reservation denial and cleanup, one-byte standard I/O, [bounded line reports](bounded-line-output.md#bounded-report-executable), [bounded repeated stream reports](bounded-stream-public-acceptance.md), bounded scalar and bulk input loops, and an acyclic one-byte read-only file profile. These are deliberately restricted source profiles, not an unrestricted heap or effectful-call ABI. Host responses and blocking are not universally verified. |
| Pure stateful composition | [Measurement steps](temperature-stream-step.md) validate typed nested results, a persistent tracker and exact packed output over supplied completed lines. The ordinary initializer and transition are checked pure functions. `verify-stream-transition` and supplied-schedule interpretation remain proof/reference-only; the separate `build-stream-report` route admits the bounded Linux stdin/stdout profile only after its decoded and controlled native validation. |
| Abstract byte-owner proofs and closed executable graphs | `verify-resource` checks compositional bounded byte-owner contracts and has an independent reference/structural execution-plan layer; it remains proof-only. The separate explicit [`build --profile resource`](bounded-resource-build-profile.md) admits the closed bounded `Vec<u8>` graph only after complete modeled histories, without generated application execution during compilation. |
| Abstract typed sequences | `verify-sequence` checks one closed acyclic frame; `verify-sequence-module` checks complete modeled paths from a closed main through actual reached helpers. Concrete initialized scalar/record/array elements, reserve choices, immediate pop/replace outcomes, exact owner transfer/return and direct record field projection are supported within finite bounds. Uncalled helper contracts are not universally proved by module replay. Both commands keep `admitted` and `execution_supported` false even on completed proof. |
| Checked typed byte graph and closed executable sequences | A narrower one-frame graph covers nonempty scalar and flat scalar-field record elements, with an ordinary `u8` result. Its exact source-bound plan preserves nominal types, initialized prefixes, explicit owner transfers and little-endian extents; independent typed-source and byte-model observations are compared at operation and return sites. Missing responses or byte-work limits are non-admission. The explicit [`build --profile typed-sequence`](bounded-typed-sequence-build-profile.md) selects the original one-frame gate or the separate bounded acyclic owner-only multi-function gate (fresh owner return or same-origin Take/return). This remains a closed subset, not general `Vec<T>`, unrestricted cross-function ownership or loan support. |
| Private typed sequence fixture | One exact `Vec<Sample>` program and a distinct `Vec<u16>` peer have a test-only compiled Linux image. All eight allocation choices are compared across typed-source, byte and decoded machine observations; a separate controlled Linux regression checks normal completion and actual reservation denial on the same model-gated image. These earlier private fixtures are separate from the restricted public typed-sequence gate and do not establish a general native heap theorem. See [private closed Sample observation](generic-owned-sequence-design.md#private-closed-sample-machine-observation). |
| Explicit bounded file-prefix build | `build --profile file-prefix` checks actual standalone acquisition and ordinary helper composition. Fixed relative read-only `input.txt`, literal 0..16-byte prefix plus positive probe, cleanup before the selected verified helper. Representative model cases and controlled scratch exits gate the exact original before atomic no-clobber publication. No caller-selected file path, general file/ownership admission or host-safety claim. See [file-prefix limits](file-prefix-driver-design.md). |
| Private bounded cyclic file fixture | The checked fixed-path source has a test-only compiled image, an independent decoded environment and controlled scratch-file regression. The reference corpus covers 45 complete cases across bounds 0, 4 and 4096; ten controlled Linux cases cover the 4096-byte fixture. These are private observations, not a public cyclic file build, general filesystem API or native admission. See [file validator regression](file-capability-language.md#private-bounded-validator-regression). |
| Mathematical and machine evidence | Tessera checks explicit dependent proofs independently. Portable linear certificates replay a restricted fragment; ordinary SMT admission still relies on the implemented semantics and solver. Lean establishes theorems about its own models. MIR/model/native validation establishes concrete observations, not a general refinement theorem for Cranelift. |

See the [source library](../library/README.md), [ownership roadmap](core-stdlib-rfc.md)
and [CLI formats](cli.md) for individual limits. A parsed feature, isolated
transition rule, checked abstract plan and executable admission are different
levels of implementation.

## Representative programs already in the tree

- The [bounded line report](bounded-line-output.md#bounded-report-executable)
  builds a public, standalone Linux ELF from the actual checked source.
  [Raw echo](../examples/line-report/raw_echo.rb) preserves binary inputs;
  [temperature output](../library/temperature_line_output_example.rb)
  composes the existing numerical parser, typed failures and formatter.
  It observes one line at a time (16 stored input bytes, 17 completed reads,
  up to 16 output bytes). The exact executable is gated by independent decoded
  and controlled native observations, including output failures and consumed
  input positions. The resulting program needs no host application adapter,
  compiler or solver. This is finite evidence, not a proof of arbitrary I/O.
- The [stateful temperature library](temperature-stream-step.md) keeps the
  previous tracker state across completed lines, distinguishes
  `Result<Option<BatchTransition>,u8>` outcomes and rejects overlong input
  without interpreting the truncated prefix. Its ordinary root pair in
  [the stream example](temperature-stream-profile-example.md) can be built
  through the separate public `build-stream-report` command, as can the
  [generic binary stream example](../examples/stream-report/main.rb). Each
  resulting Linux ELF handles multiple real input lines without a C or Python
  application adapter. The profile admits at most 32 line attempts, 16 stored
  input bytes and 16 output bytes per line; commits next state only on a
  complete report; and keeps source status distinct from process stop. Exact
  finite decoded and controlled native observations are not a general machine
  or host-I/O correctness theorem.
- The [closed resource examples](bounded-resource-build-profile.md) exercise
  standalone compositional byte owners with verified helper calls, explicit
  moves, loans and returned owners. The [closed typed-sequence examples](bounded-typed-sequence-build-profile.md)
  exercise signed scalar and distinct nominal flat-record elements and a
  zero-growth path. Both explicit build profiles validate all bounded
  allocation histories before publication. Resource build is model-only;
  the original typed-sequence build also checks one controlled ordinary
  process. Separate fixed native resource regressions remain. Neither is
  general heap or I/O composition.
- The [measurement report](guide.md#measurement-report-a-composed-executable)
  composes reusable bounded sorted collection functions, nested const-bearing
  record results and exact statistics. It is an ordinary verified executable
  with independently compared full modeled result `0xffff8000800a0207` and
  Linux exit 7. Its batches are fixed: it is not an external data reader.
- The [bounded record journal](cli.md#bounded-in-memory-record-journal) combines
  reusable format decoding, range iteration, owned records, bounded storage,
  exact state updates and typed outcomes. Its integration harness checks
  native/model observations and a full-width scalar object caller. It is an
  in-memory collection, not persistent storage.
- The [workspace command](../examples/workspace-command/) is a standalone
  resource-availability probe with real stdin/stdout, allocation and cleanup.
  [Bulk stream](../examples/bulk-stream/) and [read-only file](../examples/readonly-file/)
  demonstrate distinct restricted Linux input profiles. None is a general
  command-line file-processing application.
- The [exclusive subslice example](../examples/exclusive-subslices/) and the
  library's decimal/UTF-8 examples exercise ordinary source composition.
  Other library examples are checked by proof-only harnesses, even if they
  use ordinary syntax and the ordinary verifier; a successful contract
  report alone is not evidence that a particular example was executed.
- The [owner-transfer teaching modules](../tests/spec/owned-sequence-owner-transfer/)
  and [bounded record builder](resource-record-builder-acceptance.md) have
  abstract contract/reference evidence. The record builder additionally has
  a fixed private compiled/model fixture and controlled Linux regression;
  it is not a publicly admitted native application. The
  [record-builder proof test](../compiler/rable-logic/tests/resource_record_builder_proof.rs)
  is active despite the historical design fixture name.
  The [file validator](../tests/spec/file-validator/) has a checked typed
  cyclic plan, independent decoded/reference observations and a fixed
  private compiled fixture with controlled scratch-file evidence. Its ten
  Linux cases exercise missing input, empty and ordinary contents, UTF-8
  validity, exact capacity and oversize. This is not a publicly buildable
  cyclic-file application; the existing acyclic one-byte file route is
  unchanged. Abstract allocation, read and close failures do not all have
  corresponding physically controlled host observations.

The existing [CI workflow](../../.github/workflows/ci.yml) registers compiler,
standalone proof/model, formal and integration checks. Their registration
does not establish that a given revision passed CI.

## Before publishing a research version

Use the [candidate acceptance checklist](release-acceptance.md) to record
user-facing results and reproducibility evidence for one exact revision.

1. **Freeze the supported subset.** List the exact executable versus
   proof-only entry points, resource ceilings and unsupported forms in the
   language guide, CLI help and release notes. Keep the existing research
   warning and [security boundary](../../.github/SECURITY.md). Do not advertise
   unsupported syntax, target capabilities or universal correctness.
2. **Demonstrate a coherent executable application.** Reuse the one-line
   measurement executable, bounded multi-line temperature report, fixed-batch
   report and record journal as bounded baselines, with independent oracle
   comparisons. The public bounded stream example demonstrates reusable
   state, real input and typed failures; general file processing and
   heap-backed typed collection composition remain outside this executable
   subset. The private cyclic file-validator fixture is not a publicly
   admitted application. Record exact native scope and distinguish model-only
   cases from observed execution.
3. **Complete verification of the chosen revision.** Record the release
   candidate commit, pinned tools, clean-source build and complete CI
   outcomes; repeat the project-owned regression and integration checks and
   review the relevant proof/implementation boundaries. Document open
   correctness issues, unsupported features and unresolved findings instead
   of treating an inconclusive obligation as success.
4. **Publish reproducibly.** Prepare versioned source and an explicitly
   supported target artifact with reproducible installation/build steps,
   license/notice, artifact checksums, examples, compatibility policy and
   known limitations. Test the documented steps in a fresh environment.
   The [unpacked-artifact smoke](release-acceptance.md#runnable-artifact-smoke)
   provides 38 checks with `--typed-byte-stdio --line-report --stream-report`;
   `--resource-profile` and `--typed-sequence-profile` add 13 and 25 checks
   respectively (76 together). The `--file-prefix-profile` extension adds nine
   checks (85 with all six original optional profiles). The additional
   `--composed-typed-sequence-profile` and `--whole-owner-loan-proof` switches
   add 13 and two checks (100 with all eight); the loan extension is
   verification-only. The optional `--utf8-owner-proof` adds two further
   verification-only checks (102) only for candidates exposing the explicit
   UTF-8 owner proof profile. Four further independent model-only build
   opt-ins (`--text-profile`, `--mixed-typed-sequence-profile`,
   `--scoped-loan-profile` and `--file-fold-profile`) add four compile/metadata
   and refusal checks each, for 118 when all thirteen are enabled; those
   generated artifacts are not executed in the smoke. The additional
   `--heap-map-profile` opt-in adds 16 compile/inspection/refusal checks for
   four fixed model-only programs across tiers 8, 16 and 64 (134 with all
   fourteen opt-ins); none of those four generated ELFs is executed.
   The independent `--heap-map-256-profile` opt-in adds four more
   compile/metadata/refusal checks for one fixed 256-slot source (138
   with all fifteen opt-ins), also without executing the generated ELF.
   The separate `--typed-heap-map-profile` opt-in adds eight checks
   (146 with all sixteen opt-ins) for the two fixed bool/i16 and i16/u8
   typed Slots8 sources; compile, inspect and refuse only, never execute
   their generated programs.
   The independent `--heap-map-4096-profile` opt-in adds four checks
   (142 with the fifteen earlier opt-ins, or 150 with both typed and
   sparse map extensions and all seventeen opt-ins) for the fixed sparse
   reserve512→4096 source. Its exact report selects the 4096 tier with
   16-operation/two-positive-reserve limits; its ELF is never executed
   by this smoke.
   The independent `--heap-set-profile` opt-in adds eight compile/inspect/
   refusal checks (158 with all eighteen opt-ins) for fixed public
   u8 status and bool presence Set sources. Both normal modeled exits
   are 1, with exact finite histories and a read-only duplicate rule.
   Neither generated Set ELF is launched by this smoke.
   Registration is not evidence that a specific candidate's packaged tools have passed;
   retain the actual smoke report and separate reproducibility evidence.
   Publish only the reviewed revision after approval.

The larger MVP still needs general ownership/lifetimes and compositional
heap-backed collection execution, richer reusable APIs and ordinary source
I/O, deeper type/control-flow/module support, independently justified
MIR/backend correspondence, tooling and a demonstrated nontrivial systems
project. Bare-metal support, general raw memory, concurrency and an OS are
further work; relocatable computation objects are not a bootable system.
Use the separate [hardening gate](mvp-hardening-plan.md) after functional
acceptance. Neither a version tag nor a line or test count satisfies that
gate.
