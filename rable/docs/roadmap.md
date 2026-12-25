# Rable engineering roadmap

Rable is an original Rust implementation inspired by the public architectural concept of Rattle and its proof layer. Work is organized as reviewable milestones, not a byte-for-byte reconstruction. The long-term target is a substantial language with independently checkable proof artifacts and a native backend. Source volume is a progress metric, not a guarantee of functionality or correctness.

## Stable milestones

- Six-crate compiler, contract parser, typed explicit-local CFG, exact checked arithmetic and fixed arrays.
- SMT admission with genuine replay-refuted witnesses, inductive invariant and termination obligations, auditable SMT-LIB query logs, fail-closed unknown results.
- Native Cranelift ELF, independent reference and decoded x86 models, concrete validation on real Linux.
- Modular verified acyclic total calls, immutable fixed arrays and flat nominal record arguments and aggregate value results (including explicitly monomorphized scalar generic records and functions), unit enums and payload sums with exhaustive matching, checked integer conversions, zero-copy lexical slice views and shared and exclusive internal array reference ABI with verified mutation effects, verified collection examples.
- Dynamic shared and exclusive scalar slice helper parameters with a bounded exact pointer/length ABI, independent relative-bound and extent checking, and precise mutation frames. Modular page-buffer initialization and full-capacity boundary cases execute natively.
- Explicit local multi-file modules, visible imports and generic binder hygiene, deterministic symbols and file-local diagnostics.
- Explicit scalar generic sums and standard Option/Result library examples with typed failure branches, checked contracts and distinct nominal instantiation identities.
- Bounded compositional owned records with exact nominal identities, recursive field projections, precisely typed mutable field paths, scalar-array fields and checked indexed places, and flattened private ABI. A bounded FIFO artifact verifies and executes wrap-around/full/empty behavior with exact frame and order.
- Checked external scalar freestanding ABI with actual hosted C/assembly full-word arguments, separate status/value return convention, canonical validation and unchanged closed-entry mode.
- Independent Lean 4 model and original theorem cross-checks (formal artifacts are separate from implementation proofs).
- Explicit dependent Pi/Sigma/Nat, Bool/Unit/Empty and equality/transport proof kernel and sequential named modules. Independent Lean/Rable theorem counterparts are checked by both engines, separately from executable MIR.
- Canonical typed MIR identity artifacts, and independent portable linear proof replay of the exact ordered regenerated queries including complete SAT witnesses and checked UNSAT certificates. This is a bounded fragment, not general proof of the compiler.
- Explicit finite-width word operations and checked shift counts, with native/model/C metadata codec observations. Ordinary checked arithmetic remains unchanged.
- Typed immutable compile-time constants and const-generic record capacities, normalized aliases and exact bounded layouts; owned arrays of nominal records, aggregate payload sums and explicit aggregate Option/Result specializations.
- Verified in-memory owned resource arena with explicit local identity, nonwrapping generation, initializedness and state-transition frames; not a heap allocator or global capability guarantee.
- Explicit half-open range loops with one-time ordered endpoint captures, exact checked increments and well-founded proof measures. A bounded record codec verifies ordinary format checks, checksum, roundtrip and copy frames in actual native execution.
- Native emission preserves independent evidence for genuinely unreachable control-flow blocks: trap at such blocks and never manufacture a proof for an absent check. Missing proof in a visited block denies emission.
- Closed bounded dynamic byte owners with explicit fallible allocation, exact initialized prefixes, up to four owners, consuming moves, bulk append, typed UTF-8 `String` and a consuming `Result<String, Vec<u8>>` conversion. This remains separate from pure MIR and does not implement a general heap type.
- Closed fallible stdin/stdout with bounded symbolic scalar and bulk reads; source, proof, reference, decoded policies and controlled Linux observations are integrated. Bounds are finite and host blocking is not a totality guarantee.
- Linear read-only local `File` resource in the acyclic one-byte profile, exact ordinary host-response relations with independent reference, explicit close and controlled native source tests. No general file system, raw descriptor API or snapshot guarantee.

## Functional expansion (each stage needs documentation, negative tests, review, and passing CI)

| Milestone | Work and exit criterion |
| --- | --- |
| Explicit proof calculus | Predicative dependent Pi/Sigma, Nat induction, equality transport, capture-avoiding normalization and resource limits; closed proof checker rejects invalid terms, with independent Lean examples. |
| Proof elaboration | Named variables and declarations, explicit universe/type constraints, importable theorem modules, instantiation and scoped metavariables with no unresolved metavariable admission. |
| Refinement integration | A precisely specified translation from MIR formula judgments to proof obligations; separately checked certificates for a small fragment, with clear distinction from solver-trusted admission. |
| Type and module system | Structured symbol resolution, modules, imports, struct and enum layout, pattern exhaustiveness, generic substitution/monomorphization, and type-specific APIs. |
| Ownership | Move/initializedness analysis across CFG, affine values, lexical then explicit lifetimes, disjoint borrowing, reference escape rules; executable tests must distinguish rejected/unsupported/accepted programs. |
| MIR formalization | Stable typed IR serialization, verifier for IR well-formedness, explicit memory state, SSA conversion and refinement checks for each lowering phase. |
| Numeric model | Additional width/signedness, explicit casts, bit operations, arithmetic with checked / explicitly wrapping semantics, machine-logic correspondence. |
| Collections | Fixed then heap-owned Vec/Slice, capacity and initialization invariants, allocator contract and memory ownership; verified algorithms and compositional call contracts. |
| Control flow | Structured iteration, verified terminating recursive functions, recursion measures, match lowering and control-effect model. |
| Backend | Typed aggregate ABI, local calls and data layout, object linking and relocation model, stack/fault/resource handling, independently checked transformations for bounded instruction subset. |
| Execution semantics | Expand independent x86 instruction semantics, memory model, process observations and narrowly defined ordinary Linux ABI; no universal backend claim without proof. |
| Standard library | Safe integer primitives, ranges, Option/Result, arrays/slices, verified search/sort and text utilities, examples with explicit contracts. |
| Tooling | Stable machine diagnostics, totality and proof reports, deterministic builds, incremental caching with exact semantic keys, package/module resolution and documentation generation. |
| Verification matrix | Source-to-MIR, proof-negative tests, property/differential tests, Lean correspondence, actual Linux native binaries, reproducible benchmarks and continuous integration. |

For every milestone, freeze a tested commit, preserve earlier working features, verify failing contracts do not produce native output, record unsupported parts and the trusted computing base. A large numerical line target is never satisfied by vendoring dependencies, duplicating code, generated filler, or counting build artifacts.

## General-purpose systems-language direction

Rable's source remains a readable Rust-like language for humans and agents. Contracts and proof features are part of the language, not an agent-only syntax or an obligation to express ordinary programs as proof-term S-expressions. The explicit proof/module syntax is an independent research layer; its eventual integrated surface should use ordinary named, structured syntax.

A long-term target is writing ordinary applications and freestanding system software, including an operating system, without depending on Linux or a garbage collector. This requires a separate target design rather than pretending the current Linux process-entry ABI suffices:

1. Freestanding x86-64 object emission and explicit platform-independent ABI, with a no-runtime/no-libc profile; separate host and target entry conventions, actual native object/link tests and a bootable test environment before claiming bare-metal support.
2. Typed memory model (allocation, initialization, alignment, provenance and lifetime), explicit references and controlled raw memory boundaries; precise ownership and aliasing checks, allocator interfaces and resource contracts. Hardware-facing operations such as volatile access have explicitly modeled preconditions and effects, not automatic universal proofs.
3. Static data, layouts and explicit memory/address representation; structured unsafe/platform boundary with documented trusted assumptions and no unchecked admission through it.
4. Atomics, concurrency, interrupts and memory-order semantics: extend the proof model before claiming guarantees for concurrent kernels. Native hardware behavior and interrupt/scheduler correctness require independent evidence, not merely a proof that a sequential program returns.
5. A freestanding standard library (integer primitives, collections, checked slices, synchronization, memory utilities) and ordinary userspace APIs. Preserve a clear distinction between verified safe code and the target-specific trusted computing base.

These are staged requirements, not implemented capabilities of the current Linux prototype. No operational claims about a kernel are made before the relevant code is built and validated in a real test environment.

## First research release

The [release-readiness inventory](research-release.md) distinguishes current executable programs, abstract proof-only profiles and the remaining work before a scoped research version. It does not replace the functional MVP acceptance gate.

## Final MVP hardening

After the functional MVP stabilizes, switch to the [dedicated hardening gate](mvp-hardening-plan.md): six parallel critical-subsystem workstreams, bounded chaos and seeded generated tests, exact regressions, independent review and fresh integration CI before release. Ordinary modules retain the standard suite.

The functional threshold is explicit in the [MVP acceptance gate](mvp-acceptance.md). The hardening gate follows it rather than substituting for it.
