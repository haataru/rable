# Rable engineering roadmap

Rable is an original Rust implementation inspired by the public architectural concept of Rattle and its proof layer. Work is organized as reviewable milestones, not a byte-for-byte reconstruction. The long-term target is a substantial language with independently checkable proof artifacts and a native backend. Source volume is a progress metric, not a guarantee of functionality or correctness.

## Stable milestones

- Six-crate compiler, contract parser, typed explicit-local CFG, exact checked arithmetic and fixed arrays.
- SMT admission with genuine replay-refuted witnesses, inductive invariant and termination obligations, auditable SMT-LIB query logs, fail-closed unknown results.
- Native Cranelift ELF, independent reference and decoded x86 models, concrete validation on real Linux.
- Modular verified acyclic total calls, immutable fixed arrays and flat nominal record arguments and aggregate value results, unit enums and payload sums with exhaustive matching, checked integer conversions, verified collection examples.
- Independent Lean 4 model and original theorem cross-checks (formal artifacts are separate from implementation proofs).
- Explicit dependent Pi/Sigma/Nat/transport proof kernel and sequential named modules; independent linear arithmetic certificates on actual UNSAT scripts, with a stricter native build mode.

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
