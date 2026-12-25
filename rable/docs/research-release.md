# First research release: scope and remaining work

This is a release-readiness inventory of the source tree, not a certificate,
test-run report or release approval. The existing [functional MVP acceptance
gate](mvp-acceptance.md) is the broader goal: a language suitable for a real
systems project. A first, explicitly limited research release is a separate
decision. The project is not yet a complete general-purpose systems language.

## What the repository currently provides

| Profile | Evidence and boundary |
| --- | --- |
| Ordinary executable language | Typed explicit-local MIR, checked fixed-width words, contracts, finite arrays, nominal records and sums, type/const specializations, local modules, nonrecursive calls, bounded slices and scoped loans. The [CLI](cli.md) checks functions and supplies private admission to Cranelift for supported source. Linux ELF and the restricted freestanding scalar object ABI are separate targets; neither is a general OS target. |
| Closed executable effects | Restricted dynamic byte/String owners, explicit reservation denial and cleanup, one-byte standard I/O, bounded scalar and bulk input loops, and an acyclic one-byte read-only file profile. These are deliberately restricted source profiles, not an unrestricted heap or effectful-call ABI. Host responses and blocking are not universally verified. |
| Abstract byte-owner proofs | `verify-resource` checks compositional bounded byte-owner contracts and has an independent reference/structural execution-plan layer. It does not emit a native executable. |
| Abstract typed sequences | `verify-sequence` checks one closed acyclic frame; `verify-sequence-module` checks complete modeled paths from a closed main through actual reached helpers. Concrete initialized scalar/record/array elements, reserve choices, immediate pop/replace outcomes, exact owner transfer/return and direct record field projection are supported within finite bounds. Uncalled helper contracts are not universally proved by module replay. Both commands keep `admitted` and `execution_supported` false even on completed proof. |
| Mathematical and machine evidence | Tessera checks explicit dependent proofs independently. Portable linear certificates replay a restricted fragment; ordinary SMT admission still relies on the implemented semantics and solver. Lean establishes theorems about its own models. MIR/model/native validation establishes concrete observations, not a general refinement theorem for Cranelift. |

See the [source library](../library/README.md), [ownership roadmap](core-stdlib-rfc.md)
and [CLI formats](cli.md) for individual limits. A parsed feature, isolated
transition rule, checked abstract plan and executable admission are different
levels of implementation.

## Representative programs already in the tree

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
  abstract contract/reference evidence, not native application evidence. The
  [record-builder proof test](../compiler/rable-logic/tests/resource_record_builder_proof.rs)
  is active despite the historical design fixture name.
  The [file validator](../tests/spec/file-validator/) is a staged application
  with a typed plan, proof/reference foundation and independent oracle;
  its future source fixture is not an admitted executable.

The existing [CI workflow](../../.github/workflows/ci.yml) registers compiler,
standalone proof/model, formal and integration checks. Their registration
does not establish that a given revision passed CI.

## Before publishing a research version

Use the [candidate acceptance checklist](release-acceptance.md) to record
user-facing results and reproducibility evidence for one exact revision.

1. **Freeze the supported subset.** List the exact executable versus
   proof-only entry points, resource ceilings and unsupported forms in the
   language guide, CLI help and release notes. Keep the existing research
   warning and [security boundary](../../SECURITY.md). Do not advertise
   unsupported syntax, target capabilities or universal correctness.
2. **Demonstrate a coherent executable application.** Reuse the current
   measurement report and record journal as bounded executable baselines.
   The next functional target is an ordinary Rable program with reusable modules,
   meaningful input, checked collections and typed failure handling, with
   actual native results compared to an independent oracle. The staged
   bounded file validator is a concrete future candidate, not an existing
   application. Report its exact implemented scope and build instructions
   only after source, proof, reference and execution agree.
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
