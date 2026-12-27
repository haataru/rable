# Functional MVP acceptance gate

The project's owner explicitly defines MVP as a genuinely working general-purpose systems language, not an isolated syntax demo or a small arithmetic compiler. Development speed is not an acceptance criterion; prioritize genuine functionality, clean architecture, and verified quality over hitting a clock or counting generated lines. The implemented subset must support writing, compiling, verifying, linking and running a nontrivial systems project in a readable Rust-like language. An unsupported capability is documented as incomplete, not counted as working. There is no claim of support for every feature of every other language.

## Required foundations to reach the intended MVP

- Stable source syntax, diagnostics, module separation/imports, core visibility and deterministic build/link behavior; real functions, structs, enums, generic specialization, ordinary expressions/control flow and error handling.
- Checked fixed-width arithmetic, arrays, dynamic borrowed slices, ownership and reference escape/alias checks, mutable state with explicit proof contracts, useful memory/collection primitives and low-level data representation. Memory management must actually work in the supported runtime and freestanding target; not merely be a syntax design.
- Contracts with real proof checking, failure diagnostics/counterexamples, independently checked certificates for supported proof fragments, honest treatment of unsupported verification, totality where claimed, reproducible native/reference semantics comparisons.
- Linux native and freestanding x86-64 ABI, object/linking and a documented low-level memory/target interface. Hardware/interrupt/concurrent guarantees require evidence rather than assuming ordinary sequential verification implies them. If claiming bare-metal boot, demonstrate an actual boot test in an emulator or hardware environment.
- Core standard-library functionality needed for a systems project, including memory/collections, checked views and result/error handling. Demonstrate a representative real system artifact (for example a verified bounded-memory allocator/arena plus ring buffer or protocol/data processing subsystem with real native execution and freestanding integration). This is separate from individual syntax examples; include actual build instructions and tests against its real API.

## Evidence required

- Project compiles cleanly from source, standard verification/build pathways reject invalid contracts and compile valid programs, test suite passes in an isolated fresh integration build.
- Representative system artifact must use the language features in combination, execute real behavior and provide reproducible positive, negative and boundary fixtures. The system artifact's scope, runtime assumptions and platform limitations must be explicit.
- Scope and missing capabilities are reported plainly. Do not identify a target relocatable object, toy fixture, a proof model or a large test count as an entire operating system.
- Only after functional acceptance switch to [the separate hardening gate](mvp-hardening-plan.md). Report real functional vs test code counts without inflating them, all verified observations, limitations and any unresolved critical defects; publish the reviewed stable revision only after the actual access is available.

## Concrete freestanding component milestone (not full MVP acceptance)

The [fixed journal guest observation](freestanding-guest-observation.md)
records an actual QEMU x86-64 boot on 2026-12-27: an external assembly
bootstrap calls a verified bounded Rable record journal without a guest
operating system, producing exact full 64-bit result pairs (0, 1192965) and
(1, 0). This meets a narrow representative component/target observation,
not general bare-metal boot, an OS port, or the remaining memory and
platform-interface requirements listed above. Existing mandatory hosted
freestanding acceptance remains in place. The separate guest test is opt-in.
