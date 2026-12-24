# Rable compiler architecture

Rable is an independently developed research prototype, not a reconstruction of another language or an assertion of production security. It adopts a contract-first design: explicit source specifications become obligations over an intermediate language, and only successfully admitted programs reach native compilation.

## Pipeline

1. **Syntax** produces an AST with source byte ranges. Unsupported grammar is a diagnostic.
2. **MIR** typechecks, resolves lexical scopes and nonescaping loans, and lowers statements into an explicit-local control flow graph (CFG). It inserts named obligations for bounds, integer overflow, division and assertions; boolean short circuit is represented by branches. It rejects forms it cannot model rather than erasing behavior.
3. **Logic** translates each function into SMT obligations. Preconditions constrain initial inputs, while postconditions relate the final result to the entry snapshot. Loops use inductive cutpoints and a measure for total functions rather than pretending finite unrolling is a proof. The solver must establish every required obligation; a counterexample is distinguished from an inconclusive obligation. For exact implementation and trusted base see [PROOFS.md](../compiler/rable-logic/PROOFS.md).
4. **Admission** is a private Rust type that binds an exact admitted MIR value to the checks the verifier proved. A consumer cannot supply an arbitrary public boolean or reuse proof IDs for an unrelated MIR. This is a process-local admission mechanism, not a separately certified proof object.
5. **Code generation** translates supported typed CFG into Cranelift IR, emits a Linux x86-64 object, and links a static ELF with a minimal process entry stub. The closed main entry and its reachable, verified, nonrecursive helper functions are emitted; helpers use restricted scalar and flattened immutable aggregate System V signatures, with a private hidden caller-owned result buffer for aggregate results. Proof-based bounds-check elimination is conservative; a check without admission is not treated as proved. The Cranelift compiler, linker and the lowering implementation remain trusted.
6. **Semantics** interprets checked MIR with a step budget. The separate [x86-model](../../x86-model/) decodes and interprets a restricted subset of x86-64 machine code. A translation validation run compares the complete modeled exit argument with the MIR result and the actual Linux exit byte. A timeout, unknown instruction or unsupported program is inconclusive rather than proof of equivalence.

## Formal obligations (overview)

A reference MIR state consists of the current function, block and instruction index, typed local environment, entry snapshots for old expressions, and remaining fuel. A normal assignment evaluates a finite-width value and writes one local or array cell; an invalid index, overflow or false check traps. Branch conditions select one successor; a return evaluates its expression and establishes the postcondition. Logical expressions are interpreted over mathematical integers with explicit definedness, distinct from executable finite-width arithmetic.

For a straight-line assignment, the conceptual weakest precondition is substitution of its value into the successor predicate, conjoined with expression definedness. A check requires its predicate to hold before continuing. A conditional requires the corresponding successor predicate under each branch condition. The implementation uses symbolic state and path predicates to form equivalent obligations. For a loop with invariant I and integer measure M, obligations separately establish entry, inductive preservation, exit, and (for totality) a nonnegative measure that strictly decreases along returning iterations. Inadequate invariants and unsupported cases are not accepted as proofs.

These properties are relative to the written specifications and the implementation of the VC generator. They do not prove that the specification captures the user's intent or that the compiler is formally verified in a proof assistant.

## Contract and supported subset

- Checked 8/16/32/64-bit signed and unsigned integers, explicit range-checked integer conversions, booleans, fixed arrays, typed local storage, branches and loops.
- Explicit requires/ensures/invariant/decreases, old/result, bounded quantified logical expressions.
- Nonrecursive calls to verified explicitly total pure helpers, with immutable scalar, small fixed-array or nominal flat record arguments by value and scalar or flat aggregate results; callee-first admission, call-site checks and imported postconditions.
- Flat immutable-field nominal structures, explicitly monomorphized scalar generic records and functions, typed construction, value copying, field projections, and whole-value replacement. Nominal unit enums and flat payload sums have exact finite discriminants, typed equality and exhaustive match branches; payload access is partial and retains a native tag guard. Lexical shared/exclusive borrowing of supported nonescaping locals and zero-copy checked slice views over owned fixed arrays; immutable and exclusive internal array references use a one-word native pointer ABI with closed-call provenance, independent entry snapshots, exact mutable writeback and loop effect tracking; no heap, general reference ABI or unrestricted aliasing.
- SMT proof admission for modeled arithmetic, fixed arrays and inductive loops. Solver unavailable, timeout or unknown results fail closed.
- Independent concrete translation validation, not a universally quantified machine-level refinement theorem.

## Freestanding object target

The separate freestanding object mode selects an explicitly verified, total, parameterless scalar entry with no nontrivial preconditions. It emits a relocatable x86-64 ELF object, exports only `rable_entry` and includes its reachable internal helpers, without a Linux process wrapper or host runtime. The caller must provide suitable stack and platform state. Hosted test harnesses check object linking and return values; this is not yet a bootable kernel or a proof of interrupt, concurrency or hardware semantics.

## Independent dependent proof layer

The standalone [Tessera](../../tessera/) proof kernel checks `Pi`, `Sigma`, natural-number induction, equality and transport. Named modules elaborate transparent declarations to closed kernel terms and admit only previously checked definitions. This layer is separate from SMT admission and not yet a proof-certificate format for MIR. The independent Lean models cross-check concrete mathematical statements and compiler examples, not the implementation as a whole.

## Independent linear certificate path

The strict linear arithmetic subsystem parses exact UNSAT query scripts into disjunctive normal form. It generates positive integer multiplier witnesses, then checks each branch using independent checked arithmetic. The `build-linear` path requires ordinary admission and certificates for every recorded UNSAT query, with no fallback. This reduces trust in Z3 UNSAT answers for the supported fragment but not in the VC translation, the normalizer, direct syntactic simplifications or SAT feasibility answers. It is not a general MIR proof or AnTT.

## Research roadmap

1. Extend proof coverage and connect the checked dependent language to a precisely specified MIR proof-certificate fragment.
2. Extend the restricted scalar and fixed-array call ABI to general aggregate types, monomorphization, and independently specified ownership transitions.
3. SSA conversion with a separately specified equivalence relation; prove backend refinement for a carefully bounded instruction set instead of relying solely on concrete validation.
4. Heap/allocator model and verified collection APIs with precise resource invariants; extend operating-system observation semantics only after defining the corresponding trusted boundary.
5. Reduce the trusted computing base by replacing assumed steps with independently checkable proof artifacts.

The project does not claim to implement AnTT or reproduce proofs from any other compiler. The baseline prototype is built and tested in native Linux; WSL2 requires a separate environment check.
