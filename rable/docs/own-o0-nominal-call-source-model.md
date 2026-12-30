# Original nominal call source-model prerequisite

The existing ordinary Copy call ABI and independent machine observer do not
accept sum/enum packets. The existing local `NominalSumCopy` machine model
only accepts a single acyclic function with direct scalar payloads (or unit
enums). Do not reinterpret a tag as an arbitrary integer lane, or call the
existing aggregate emitter based on a matching word count alone.

This separate `own-o0-nominal-source-model` normal library exposes
`model_experimental_own_o0_nominal_call_source(&VerifiedProgram)`. It returns
`OwnO0NominalCallSourceModel`, containing **source-only** call/enter/return/
destination chronology and exact declaration-order required words. It has no
bytes, machine route, path or publication authority. Rebinding the same
original proof independently re-interprets the complete source history and
checks all retained data, not a result table.

The original independent `selected_copy_trace` had a source type gate that
excluded enum/sum even though the same original reference `Data::import`,
`Data::export`, contract checks and `Frame` expression/assignment semantics
already support nominal values. A separate named source trace enables
exactly direct scalar-payload sum/unit enum types alongside the original Copy
values; the ordinary and ranked Copy entries keep their original type policy,
limits and behavior. The old local sum observer's existing independent
source-value/tag/inactive-zero encoding is shared directly; it is not
reimplemented by the code generator or inferred from a machine result.

The compiler adapter independently checks the original verified closed scalar
entry, acyclic stored CFG/call graph, total functions, exact stored call
operand/formal/destination types and bounded original word counts (including
the existing private aggregate result reservation). Each actual original
source call binds exactly to its callee ingress, matching return and caller
destination; other locals must remain unchanged. Argument/result values carry
original type identity and exact source words. The required words include
zeroed inactive lanes, including on retag, and canonical signed/Bool payloads.
A same-layout differently named nominal is not interchangeable. This is
strictly source evidence: no actual hidden-result pointer, source call ABI,
register/stack transfer, physical frame, machine instruction, or native
execution is established. Aggregate payloads, references, nominal array/record
nesting and ranked/recursive CFG remain rejected. Existing ordinary FixedCopy,
legacy native build and local sum emitters are unchanged.

## Remaining machine prerequisites

1. `copy_call_abi.rs::ReturnKind` and `copy_abi.rs::CopyShape` still reject
   direct nominal sum/enum boundaries. Design a dedicated exact nominal lane
   descriptor: tag (valid variant index, not unrestricted `u64`), full scalar
   variant ranges, zero inactive lanes, nominal identity and hidden result
   packet for sums. Preserve current ordinary Copy shape semantics and limits.
2. `copy_lower/selected/ordinary.rs` and selected body staging reject the
   new nominal operations. A separate admitted plan needs original source
   variants, guards and active payload projections along the acyclic CFG,
   exact whole stages/copy/retag and original call argument/return buffers.
   Do not repurpose the local sum machine observer as ordinary call evidence.
3. The independent ordinary x86 watcher currently sees only canonical
   scalar `O0WordKind` lanes and exact register/hidden/stack packets. Add a
   **separate** nominal watcher for source-bound guard/active payload, zero
   inactive lane writes/reads, exact argument/return chronology and full
   peer preservation. Compare its *actual* decoded words to the source
   facts in this prerequisite. Only then consider an admitted immutable
   machine-data route; no CLI, publication or native authority now.

## Compiler-only guard plan (not yet run)

From the exact candidate's `rable` in the pinned guarded Linux x86-64 lane.

```sh
set -euo pipefail
f=own-o0-nominal-source-model
triple=x86_64-unknown-linux-gnu
graph=$(cargo tree --locked --offline --target "$triple" -p rable-codegen -e normal,build --no-default-features --features "$f" --prefix none --format '{p}')
if grep -E '^cranelift-' <<< "$graph"; then exit 1; fi
cargo test --locked --offline -p rable-codegen --no-default-features --features "$f" --test own_o0_nominal_source_model
cargo test --locked --offline -p rable-codegen --no-default-features --features "$f" --lib o0::ordinary_nominal_source_model::tests::
cargo test --locked --offline -p rable-codegen --no-default-features --features "$f" --lib o0::sum_copy::tests::
cargo test --locked --offline -p rable-codegen --no-default-features --features "$f" --test own_o0_feature
cargo test --locked --offline -p rable-codegen --no-default-features --features "$f" --doc OwnO0NominalCallSourceModel
cargo test --locked --offline -p rable-semantics --test generic_sum_semantics
cargo check --locked --offline -p rable-codegen --no-default-features --features "$f" --release --lib
cargo clippy --locked --offline -p rable-codegen --no-default-features --features "$f" --all-targets -- -D warnings
cargo clippy --locked --offline -p rable-semantics --all-targets -- -D warnings
cargo fmt --all -- --check
```

The normal integration uses original verified sum construction, identity and
retag across functions, distinct equal-layout nominal types, unit enum,
ordinary record caller, conditional source CFG and signed boundary value.
It checks old trace/emitters still reject nominal calls, detached proof,
aggregate payload/loop and local-only nominal negatives. The internal source
word negative changes type, tag, payload kind and the retained inactive lane;
fresh replay rejects. No generated process or ignored host selector is part
of the guard. This source prerequisite is not evidence that nominal machine
code compilation or general original route parity is complete.


## Normal opt-in machine-model data

With `own-o0-nominal-call-model` (which includes the source and private
ABI prerequisites), `model_experimental_own_o0_nominal_call(&proof)`
accepts the existing original closed verified scalar-return direct-call graph
with direct scalar or scalar-payload nominal locals and at most 13 wire words
per stored call, including the hidden result pointer. The independent source
model and independent x86 observer must match the complete selected activation,
block, branch, assignment, call/return, local and hidden-result store chronology
and exact stack words on the same held original emitted image.

The report exposes only typed source call/result value words and matching
machine event counts; the immutable model retains its private candidate and
original proof token. Its binding check independently replays that same held
image, not a relinked replacement. No publication, executable bytes, implicit
route selection, native authority or fallback are exposed. The existing source
model remains the broader source-only diagnostic, not machine readiness;
nested aggregate payloads, record/array locals, ranked loops, and larger
packets are not admitted by this machine-model API.


The separate test-only `own-o0-nominal-call-wide-private` capability
requires an actually reached original nominal call wider than 13 words.
It independently compares original legacy signature width with own source
packet geometry, including the hidden result pointer, and preserves the 32
word ceiling. Actual incoming/outgoing stack words and source/CPU chronology
are observed on the same held emitted image. The normal opt-in model remains
unchanged at 13 words; the private wider check creates no normal/public route.


The separate normal feature `own-o0-nominal-call-wide-model` exposes
`model_experimental_own_o0_wide_nominal_call(&proof)` and its own immutable
model-data type. It still requires a live original nominal boundary of 14–32
words; ordinary narrow model remains separate, and no retry is attempted.
The normal build derives source signature words from the original MIR scalar
and nominal types; test and dual/legacy builds additionally compare the
existing legacy signature-width function. The report contains matched
typed source-call/result data, machine counts, number of executed wide
nominal boundaries and the largest executed nominal packet. Detached proof,
same-output corrupt retained machine data, and changed reports are rejected.
No generated bytes, path, installer, native entry or CLI are exposed.


The separate test-only feature `own-o0-nominal-copy-locals-private`
composes original nonempty fixed Copy records/arrays (original 32-word
shape and scalar leaves) with existing nominal call bodies. Exact whole
local initialization/copy/assignment and materialized static field/index
reads use the existing Copy descriptor and exact original adjacent Bounds
predicate checker. The model additionally binds all source-local banks and
independently flattened aggregate source snapshots on the same held CPU
image. No aggregate call ABI, nested nominal payloads, uninitialized roots,
dynamic index, partial-write or borrowed/runtime value widening is admitted.
The narrow and wide normal model interfaces retain their original
scalar/direct-nominal local envelope; this is a private compiler/model test.


The separate test-only feature `own-o0-nominal-register-private` binds
every original function signature and call packet to the six-register cap
(including hidden result pointer), requires a live original nominal call
and explicitly refuses stack ingress/install. Both direct nominal bodies
and the private mixed Copy-local bodies use the existing independent
ordinary register CPU observer on their same held images, including full
source words and local snapshots, not a Stack32 result with fabricated
empty traffic. Wrong register-stage and aggregate peer-slot substitutions
are rejected even with the same full scalar result. Earlier stack-only
normal APIs continue to refuse register-only graphs, and no new normal,
native, publication or implicit route is exposed.


The separate normal feature `own-o0-nominal-copy-locals-model` exposes
`model_experimental_own_o0_nominal_copy_locals(&proof)` and its own summary
type. It chooses one exact Register6, Stack13 or Stack32 envelope from
original source signatures and an actually reached matching nominal
boundary, with a live original nonempty fixed Copy-local assignment.
Dead-only larger signatures fail closed; no other mode is retried.
The model replays one held actual image with the selected independent
register or stack CPU observer and complete original version of the
source chronology. Its summary returns typed source calls/results, counts,
and typed original aggregate-local assignment values/identities checked
against full machine snapshots. Old source-only, narrow/wide and standalone
Copy/sum APIs stay separate; the mixed local-only shape restrictions remain.
No executable bytes, path, native or publication authority are exposed.


Two separate normal opt-ins extend model-data selection without native
authority. `own-o0-nominal-register-model` exposes the pure original nominal
register-only model, with the six-register cap and no Copy-local/wide feature
dependency. `own-o0-nominal-unified-model` instead classifies *all* stored
original local declarations and source signatures, requires an actually
reached matching live nominal boundary, and chooses exactly one pure nominal
or mixed Copy-local Register6/Stack13/Stack32 route before emission. A
dead-only larger shape or missing live local family rejects, and no retry is
made. It replays the selected same held image with the applicable independent
register or stack CPU observer, returning typed call/result words and (only
for the mixed route) checked original aggregate local assignment summaries.
The earlier explicit narrow, wide, and Copy-local APIs remain separate.
Neither opt-in returns bytes, a path, native or publication authority.


The separate test-only `own-o0-nominal-unified-held-private` retains one
original emitted image and proof identity with the full source trace,
expected source-derived events and ordered traffic, actual independent
register-or-stack observation (including full ELF result and instruction
metadata), complete frame/site/probe geometry and existing typed summary.
Replay reconstructs the original source facts/geometry and checks the exact
retained image seal before the independent CPU sees those same bytes; no
new body emitter, candidate or linker runs. Changes to source/probe/CPU/
summary evidence or detached bytes/proof are rejected. Even paired changes
to candidate text, image and seal that preserve the full scalar result
are independently rejected by the source/CPU gate. The private held type
has no normal byte/path or publication/native authority.
