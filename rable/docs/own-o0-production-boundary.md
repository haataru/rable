# Own O0 production boundary: proposed non-default migration

Status: design only, based on the integrated b330efda (current main
bd3e99f8 included) and the independently modeled typed mutation candidate
585374c7. The existing private evidence is not a shipping compiler feature.
No change to the default backend, CLI, runtime, proof limits or publication
policy is part of this design. See own-o0-cranelift-parity.md for the full
replacement acceptance matrix. This is the implementation path, not a
substitute for that matrix.

## Neutral linkage boundary (source-only refactor)

The normal opt-in FilePrefix producer is independent of the legacy
byte-buffer lowering module. Its source admission, exact text/readback
checks, independent comparator and finite corpus are shared neutral modules.
The fixed startup and external assembler/linker support now also reside
in a neutral private module, reusing the original commands, object
inventory, staging and separate stdio/file-helper checks unchanged.
This is not a standalone linker or permission to launch an ELF.

The default and normal library still declare the four pinned Cranelift
dependencies (`cranelift-codegen`, `cranelift-frontend`,
`cranelift-module`, `cranelift-object`). The fixed resource runtime still
uses the existing Rust object compiler where required, and the linked
route still uses external assembler/linker tools. The neutral-module
work is preparation for optional legacy backend dependency separation,
not evidence of an own-only release or complete backend parity.
Keep the legacy default and full functional acceptance matrix until
the independently selected own-only compiler admits and validates the
same verified programs, with no silent fallback.

## 1. Why the current boundary cannot simply be turned on

rable-codegen/src/lib.rs currently declares o0 only under
cfg(all(test, target_os = "linux", target_arch = "x86_64")). There are
several different things inside it:

- A reusable clean-room assembler, typed frame and source adapters, machine
  byte producers, ELF/ET_REL writers and independent validators. They are
  algorithms, not inherently test-only.
- Immutable private artifacts in mod.rs, width.rs, direct.rs,
  loop_artifact.rs, copy_artifact.rs, advanced_artifact.rs, selected-object
  modules and backend.rs. They retain source identity, actual output and
  independent observations. backend.rs selects one explicit route and
  rejects a mismatched proof or route.
- The fixed resource helper modules and source-specific model/physical
  fixtures. Some use crate modules/exports available only under cfg(test),
  or contain exact fixture source equality checks by design. They must not
  be promoted into a general production source route merely because the
  same encoder is used.
- Test-only differential comparisons with existing crate::emit_elf,
  Cranelift objects, and the physical fixed-image smoke harnesses. The
  old backend is a comparison oracle only; no own route calls it to
  salvage unsupported code.

The Cargo package has direct dependencies on cranelift-codegen, frontend,
module and object 0.116.1, and rable-mir, rable-logic, rable-semantics,
tempfile. rable-syntax is a dev dependency. A switch of cfg alone would
not work: ordinary route validation is model based, but the fixed effects
and some object/link validators still borrow test-only adapters and the
Cranelift object-reader reexport. More importantly, compiling code that
relies on fixed test source and finite input samples would not make it
a general verified backend.

## 2. First non-default production vertical slice

Proposed Cargo feature own-o0-experimental (empty default feature set;
no CLI flag or change to a shipped route in this first change). For Linux
x86-64, compile a narrow own O0 implementation in the normal library
build with this feature or with unit tests. Do not blanket-enable every
o0 module for the feature.

Start with closed parameterless scalar code: exact verified original
MIR, closed scalar/width subset, canonical full words, exact proved
arithmetic checks, actual source vs own x86 model and ELF envelope. Add
an explicit normal library entry (provisional name
compile_experimental_own_o0) accepting a sealed VerifiedProgram and an
explicit target/route, returning a read-only model-validated artifact,
or a typed unsupported/rejected/model-inconclusive diagnostic. This
entry is feature-gated. In the first slice it does not write a file,
launch a process, accept arbitrary bytes, retry another route, call the
legacy compiler, or auto-discover a profile. Its caller cannot supply
metadata, machine observations, frames, or a proof bypass. Keep the
original verified MIR/proof identity, source-derived artifact metadata,
full source/machine observation and exact bytes sealed together.
The validated artifact owns at least the same immutable provenance as
the current private artifact; check_binding is available internally.

The public library seam is experimental, not a CLI/default switch.
Ordinary deterministic parameterless execution can be cross-checked as a
whole closed program; an external checked scalar object's one modeled
input does not prove its arbitrary future call behavior. Do not promote
that interface from a sample. Later output/publication is a different
gate and uses the existing no-clobber installation policy only after the
route has general admitted coverage and integrity checks.

### Dependency split

| Group | Move/keep |
| --- | --- |
| Pure assembly and ELF | asm.rs core, asm/widths.rs, pure fixed Copy stack operations, elf.rs, Text/envelope/Artifact constructor in o0/mod.rs. Promote only methods actually reachable from the first feature route; resource child declarations and optional encoder families remain test-only until their own stage. No generic raw machine-byte injection. |
| Source lowering and scalar ABI | abi.rs, lower.rs, word_width.rs, width_lower.rs, width_abi.rs, width_emit.rs, width.rs. width_emit shares Copy and loop abstractions, so factor an immutable scalar slot map and exact source/guard checks rather than duplicate emitter logic; or promote the required pure planners if genuinely used. Do not drop ranked-loop or selected-entry guards. |
| Validation | validate.rs and width_validate.rs independent source/model/actual image checks. Keep unit-level baseline calls under cfg(test). Observation is not executable authorization. All unknown or unsupported model outcomes fail closed with the current resource limits. |
| Next pure route bundle | direct_abi.rs, call_lower.rs, direct.rs, direct_validate.rs, wide_call_catalog.rs, wide_direct.rs, wide_validate.rs; loop_flow/loop_artifact/loop_validate; copy_abi/copy_lower/copy_emit/copy_validate, copy_artifact/advanced_artifact. Promote on separate exact slices with explicit existing routes. No narrowing old acceptance through hidden fallback. |
| Objects | object.rs, reloc_object.rs, freestanding_object.rs, scalar_object.rs, scalar_wide_object.rs. Keep the selected original source ID, local function extents and actual decoded calls; structural ET_REL is not a process. Old checked scalar ABI has up to eight words and a status/value pair; general input proof and actual machine agreement precede public object swap. |
| Effectful emitters | resource_abi/lower/emit and asm/resource; mixed_lower, asm/mixed, selected_companion, mixed_resource_reloc/mixed_companion_reloc, verified_link; typed_resource_abi/lower and asm/typed_resource, typed_vector_emit/typed_mutation_emit and their reloc adapters. Move source semantics only as soon as the corresponding proof-bound generic producer can be compiled without fixed source/test helpers. |
| Effectful validation. | resource_reloc, mixed_own_validate, typed_vector_reloc, typed_mutation_reloc, composed_typed_compare and composed_mutation_compare use source-role and linked-image binders. Extract the existing pure comparators/descriptor derivation and reader utilities from fixtures into narrowly typed non-test modules. Do not replace them with a compiler-emitted manifest check: decode the actual bytes and compare complete original proof schedules. Do not broaden primitive or import inventories. |
| Keep test-only | *fixed_smoke.rs, direct_smoke.rs, fixed_smoke.rs, typed_vector_fixed_smoke.rs, fixed fixture source literals, known literal oracles, trusted one-run harnesses, Retained mode/permission process gates, fixed resource model interfaces tied to source fixtures, and old differential build commands. Current backend.rs has both pure artifact routes and fixed resource wrappers; split into normal pure route dispatcher and separate tests/fixed_effect_evidence adapter, not one cfg!(test) branch in the producer. |

Dependencies in the first production slice should be std, existing sealed
MIR/logic, independent rable-semantics and x86 model only. An O0 module
must not use cranelift-codegen/frontend/module/object; no construction of
ObjectModule, FunctionBuilder or legacy CompiledCode. The package still
contains its legacy path and Cranelift dependencies temporarily; feature
build success does not imply the package tree is Cranelift-free.

Reader migration is a separately reviewed slice. Current effect linked
binders explicitly import cranelift_object::object; the lockfile already
contains object 0.36.7. Evaluate a direct, read-only standalone dependency
with the same exact parser/ABI semantics (or own reader). Do not use its
writer as an undisclosed replacement for the existing owned writers, do
not remove relocation/section/symbol negatives, and do not accept unknown
imports. Record Cargo feature/lock tree before and after. The final package
must remove the four Cranelift direct dependencies and every transitive
Cranelift codegen/reader dependency, not just hide usage behind cfg(test).

A stronger later boundary is a dedicated rable-own-o0 crate with pure
producer/validator interfaces and no Cranelift dependency, if that helps
make the invariant mechanically checkable. Keep exact source/ABI types
and private proof constructors; do not make formerly internal unsafe
operations public merely to cross the crate boundary.

### Acceptance for phase one

- cargo check/build --locked -p rable-codegen --lib
  (normal legacy default remains identical).
- cargo check/build --locked -p rable-codegen --lib --features
  own-o0-experimental, both dev/release; this must compile with cfg(test)
  false. Strict Clippy and fmt on both configurations; do not hide unused
  algorithms behind sweeping allow(dead_code).
- A feature-gated integration test (not a unit test) links the real
  feature-enabled library and invokes its explicit source-proof entry.
  It checks exact full scalar return, canonical narrow signed/unsigned
  value, original image identity, different original proof rejection,
  unsupported operation/route rejection with no retry. It never writes
  an executable or invokes a generated process. Source MIR fixtures
  come from already accepted generic scalar tests, not a result constant.
- Preserve all current private actual-vs-reference and differential baseline
  tests; keep the required isolated bootstrap proof corpus and stack-depth
  regression. Run the normal no-feature CI and the feature build job as
  required gates, no budget/coverage reductions. Physical smoke remains
  separately ignored and subject to existing explicit exact acceptance;
  no routine rerun of already observed binaries.

After this acceptance, the own backend is a real compiled algorithm in an
ordinary library build, not a production-default replacement yet.

## 3. From experimental route to complete public parity

Each existing source classifier and sealed proof type remains the authority
for admission. An explicit backend selection (eventually CLI/library target
backend own-o0, no implicit auto mode) selects once, before emission.
Unsupported own code returns its precise diagnosis; no fallback to another
own specialized route or legacy backend. The existing default is legacy
until the final cutover, not a fallback. Once all routes have parity,
switch default once and remove the old backend rather than keep a
permanent dual compiler. No ordinary public command signatures need to
change merely to replace its internal producer.

The current 23 native emission APIs to account for are:

* Ordinary and objects: emit_elf, emit_freestanding_object,
  build_scalar_object.
* Implicit effects (normal build/run/validate interceptors):
  emit_byte_buffer_elf, emit_file_buffer_elf, emit_stream_loop_elf,
  emit_bulk_stream_loop_elf.
* Explicit pure I/O: build_pure_byte_stdio_elf, build_line_stdio_elf,
  build_line_report_elf, build_stream_report_elf.
* Resource and typed graph profiles: build_closed_resource_elf,
  build_typed_sequence_elf, build_typed_mutation_elf,
  build_mixed_mutation_elf, build_composed_mixed_mutation_elf,
  build_text_elf, build_scoped_loan_elf.
* Associative: build_heap_map_elf, build_heap_set_elf.
* File profiles: build_file_prefix_elf, build_file_fold_elf,
  build_file_report_elf.

Retain four implicit classifier modules, all nine explicit profile
choices and their subroutes, selected objects, native validators,
freestanding/linear variants, the internal mixed/nested and Mini/path
compiler acceptance. Verification and interpreter-only commands do not
depend on backend selection. Do not quietly redefine the scopes of
emit_elf or other APIs to match the currently accepted limited O0
fixtures.

Recommended ordering after the first actual feature build:

1. Finish general ordinary MIR and checked object parity: full eight
   integer widths/Bool/Unit, acyclic call graphs and ranked loops,
   flattened Copy arrays/records/sums, dynamic indexed places,
   aggregate argument/result ABI incl hidden result and stack words,
   slices and borrows. Preserve exact existing proof limits and
   diagnostics; if a narrow experimental subroute is necessary,
   document it explicitly and do not replace the ordinary API yet.
2. Generalize the existing owned-resource and typed sequence emitter
   layers into production algorithms driven by the original sealed
   plans. Fixed byte and canonical mixed, Vector and mutation model
   witnesses are milestones only. Finish loans/pairs/String/append,
   associative maps/set/iterator, nested ownership and typed identities;
   preserve actual complete/short schedules and denial rollback.
3. For each file/stdio/stream route, separate runtime calling convention,
   proof-derived frame/effect roles, actual callbacks/linked image
   binding. Reuse normal own ordinary code for original verified
   callbacks instead of fabricating their results or reusing Cranelift.
   Verify read/write/EOF/error/cleanup and acquisition/no callback.
4. Production linker/artifact/publish parity: keep deterministic fixed
   startup, checked object ABI, exact imports/symbols/relocations,
   existing runtime behavior and no-clobber. The current trusted as/ld
   plus Rust-built runtime can temporarily remain, but are dependencies
   distinct from Cranelift. The owned linker/runtime and freestanding
   path are separate self-hosting milestones.
5. Existing public acceptance on both backends in an explicit differential
   CI migration period, test valid/error/unsupported source and exact
   model chronology. No result or output substituted from the baseline.
   Make the old backend unavailable under the new-selection build once
   all APIs, fixtures and private/public paths are covered. Verify the
   actual compiler build and release package no longer reach
   Cranelift in normal, test or feature dependency trees. Cutover after
   full required CI, controlled real native/freestanding regression and
   reproducible unpacked release package. Remove old source and
   dependencies, then repeat whole acceptance.

Only after these gates can we call the own O0 backend a complete
Cranelift replacement. Rable-written stage1 and stage2 source-to-ELF
bootstrap, dependency closure and deterministic self-compilation are
additional separate milestones. O1-O3 are subsequent optional optimizations
of this same owned backend, not prerequisites for self-hosting.

## Implemented non-default library seam

The signed closed-scalar feature slice `51267eb8` was built with
cfg(test) false, passed both feature integration cases and strict normal
library/default Clippy checks, and retained the existing private O0
regressions. The feature name is own-o0-experimental; the explicit
compile_experimental_own_o0 function returns immutable bytes plus modeled
full return and proof identity. No launcher, output publisher, default
switch or legacy fallback was added.

The next feature slice promotes the original independently verified
ClosedScalarDirect, WideDirect and RankedScalarLoop routes. Their
artifact retains the complete independent actual call/argument/return/
destination or loop edge observations, in addition to the full modeled
return and exact original bytes. Separate route selection and the same
original proof-instance check remain mandatory. Existing effectful,
selected-object, aggregate Copy and fixed physical fixture modules stay
test-only until their own production acceptance. The ordinary source
model and machine decoder are unchanged; no legacy call is part of
these feature producer/validator paths. Exact non-test compilation and
no-launch integration/regression acceptance are required before
publishing this slice.

The expanded five-route non-default feature at `47609b88` passed the
three normal cfg(test)-false integration tests, feature library and
integration-test strict Clippy, no-feature library check, 228 private
O0 no-launch tests, exact original mixed/nested retained-image checks,
109 x86, 19 semantics and 73 old debug2 reference tests. No generated
process was repeated. The required compiler_own_o0_experimental CI
job checks the normal library in feature-off/dev-feature/release-feature
configurations, strict Clippy, and all three explicitly listed,
nonignored integration cases. It is included in the final mandatory
gate alongside the unchanged default and isolated bootstrap corpus
checks. It is not a switch of the default backend.

### Copy source and machine chronology

The next explicit normal-library routes are FixedCopy and DynamicCopy.
They retain the current original typed acyclic Copy MIR, bounded nominal
records and arrays, and the same independent full stage/lane comparator.
Dynamic selection uses only the existing finite arms with exact original
bounds checks, canonical i64/u64 indices and no raw pointer/address path.
The immutable artifact retains the complete matched machine observation,
including full pre/RHS/post lane snapshots and each selected dynamic arm.
An explicit route or original proof-token mismatch rejects; there is no
implicit retry against another producer. This does not admit aggregate
calls, loops over Copy, heap effects or general code generation. The
normal-library integration test and mandatory experimental feature CI
exercise both routes without installing or launching a generated image.

### Explicit unlinked ownership object feature

own-o0-effects-experimental depends on own-o0-experimental but exposes
a separate sealed proof API. The initial typed Vector ET_REL route reuses
the exact generic prepared typed machine plan, own typed ABI/emitters,
own relocation serializer, independent source descriptor reconstruction
and the existing exact unlinked ELF reader. It returns immutable caller
object bytes and a source-bound descriptor, not linked machine history
observations. The API does not link, call external tools, write a file
or execute a generated program. Existing fixed linked complete/short
history gates and literal negative oracles remain separate and unchanged.
No runtime replacement, public build selection or default-backend
change is implied.


### Explicit sealed ordinary publication (source candidate)

The normal opt-in `own-o0-experimental` feature has a distinct
`publish_experimental_own_o0(artifact, proof, route, output)` boundary for
the nine existing ordinary model-admitted routes. It cannot consume raw
ELF bytes or a detached proof. The caller must pass the same immutable
artifact produced by the route-specific independent machine comparison,
the identical original verification instance and exact selected route.
Binding rejection precedes filesystem operations. Installation uses the
same-parent private temporary directory and atomic hard-link policy of
the existing ordinary CLI, preserving existing files and symlinks.
The fresh regular file is read back in full and its extent, identity and
executable permissions checked before installation; staging never runs a
generated process or invokes a linker or alternate backend.

This adds no source or machine admission, selected-object publication,
effectful linked route, CLI selector or default backend switch. The new
mandatory feature tests use temporary outputs only, compare all nine
retained images byte-for-byte, check executable mode and no-clobber
(including detached proof/route, dangling symlink, non-UTF-8 path and
missing parent), and never execute a generated child. The combined
candidate remains source-only until the guarded tests pass.


### Explicit ordinary CLI selection (source candidate)

With the non-default CLI Cargo feature `own-o0-experimental` enabled,
the ordinary build command may select exactly one own route:

```text
rable build FILE.rb --backend own-o0 --o0-route closed-width -o OUTPUT
```

The supported explicit route names are `closed-scalar`, `closed-width`,
`closed-scalar-direct`, `wide-direct`, `ranked-scalar-loop`,
`fixed-copy`, `dynamic-copy`, `nominal-sum-copy`, and
`fixed-shared-array`. The two options are required together.
The original file/bulk-stream/scalar-stream/byte-buffer precedence and
verification diagnostics remain unchanged. A source admitted by one of
these implicit effect profiles is rejected by an own ordinary selection,
not retried by a different producer. After ordinary source verification and
the original main entry check, the selected own route independently models
its exact image and uses the sealed publication API above. No generated
process executes during the build. With flags absent, the old compiler
and its output behavior remain unchanged; with the feature disabled or
on an unavailable host, the explicit own selection returns an error.
This does not enable own object/effect profiles, portable or linear build,
run or validate. The guarded feature-on/off CLI tests inspect the bytes and
filesystem outcomes of compilation only, not generated native execution.
