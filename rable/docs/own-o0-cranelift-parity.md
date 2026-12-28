# Complete replacement of Cranelift: O0 parity gate

**Inventory baseline:** published `c5b07d43` (`rable-codegen` and CLI).
**Objective:** replace every existing native emission path with one Rable-owned
x86-64 backend and remove the Cranelift dependency. The initial private O0
scalar executable is only the first implementation step; it is not acceptance
of this objective. The fixed Rable-written mini-language compiler is a separate
end-to-end milestone and does not replace the backend for Rable itself.
This inventory is source-only; it does not assert an unbuilt feature works.

## Non-negotiable end state

- All source/verified-MIR/admitted-effect routes listed below use the owned
  backend, including paths selected implicitly by the existing CLI dispatcher
  and paths used only by the library, tests or private compiler fixtures.
  Preserve their independent admission tokens, exact effect/ABI contracts,
  diagnostics, resource limits and negative tests; do not make unsupported
  source legal merely by broadening an emitter.
- There is no `try our backend -> fall back to Cranelift`, even for one
  helper or specialized profile. A temporary dual-backend differential test
  can aid migration, but the final mandatory workspace and shipped compiler
  have no Cranelift code-generation or reader dependency, no runtime fallback,
  and no feature flag selecting the old route.
- The current `cranelift_object::object` reader reexport is also a dependency.
  Move metadata validation to a standalone independent ELF/object reader or
  clean-room reader; preserve all symbol/section/relocation negatives. Using
  an independent non-codegen parser/decoder is not a hidden codegen fallback.
- Functional O0 parity precedes optimizations. O1/O2/O3 are later optional
  transformations preserving the same observable semantics and proof evidence.
  A fully self-hosted compiler additionally needs Rable-written stage1 and
  stage2 and the runtime/packaging work below; deleting Cranelift alone does
  not prove self-hosting or complete the language MVP.

## A. Existing native command/API coverage (mandatory)

CLI `main.rs` dispatches `file_buffer_cli`, `bulk_stream_cli`, `stream_loop_cli`,
`byte_buffer_cli` before its main action match. Those modules intercept normal
`build`, `run`, `validate` according to the existing source classifier; they are
not merely explicit `--profile` actions. Preserve dispatch order and fail-closed
classification (no profile retry). Verification/interpreter-only commands do
not create machine code and must continue to be independent of backend choice.

| Current surface | Native API / source route | Required replacement |
| --- | --- | --- |
| Default `build`, `build-linear`, `build-portable`, ordinary `run`, `validate` | `emit_elf`, `lib.rs::object_for_graph`, `lower.rs` | Own ordinary MIR graph, checked lowering, calls, stack, startup, Linux ET_EXEC; exact proof/certificate route and source binding. |
| `build-object`, `build-linear-object` | `emit_freestanding_object`, `object_for_graph(NativeTarget::Freestanding)`, `freestanding.rs` | Own static ET_REL export `rable_entry`, closed parameterless selected function, local reachable helpers; no process wrapper/runtime/unresolved/weak/dynamic artifacts. |
| `build-scalar-object`, `build-linear-scalar-object` | `build_scalar_object`, `NativeTarget::ScalarFreestanding`, `scalar_entry.rs` | External SysV word ABI with up to 8 scalar words, exact canonical validation before ordinary body, two normal result registers `(status,value)`; invalid `(1,0)`, valid `(0,value)` including Unit zero. No hidden pointer/public aggregate ABI. |
| Implicit closed byte/owner/UTF-8 profile `build/run/validate` | `emit_byte_buffer_elf`, `byte_buffer.rs`, `buffer_link.rs`, `io_link.rs`; `constant_stdout.rs` is a distinct proof-bound literal source transform, not runtime call | Separate admitted owner CFG; exact allocation/initializedness, transfer, append, UTF-8 conversion and error/cleanup, bounded stdio. Keep documented literal transform separate, never use it to counterfeit backend operations. |
| Implicit closed read-only file profile | `emit_file_buffer_elf`, `byte_buffer.rs::emit_file`, `file_acquisition_lower.rs` | Explicit file/buffer ownership, bounded read, return/error/close/path policy, no arbitrary descriptor API. |
| Implicit bounded scalar stream loop | `emit_stream_loop_elf`, `byte_buffer/stream_lower.rs` | Real native backedge, read/EOF/error/bounds/state and outcome semantics conditional on host return. |
| Implicit bounded bulk stream loop | `emit_bulk_stream_loop_elf`, `byte_buffer/bulk_stream_lower.rs` | Exact chunk/init prefix, bounded completed calls and source contract, partial/error schedules and cleanup. |
| `build-byte-stdio` | `build_pure_byte_stdio_elf`, `pure_byte_io.rs` | Real runtime byte to ordinary verified helper, exact call/return, typed byte/EOF/error + output. Existing decoder and controlled native checks retained. |
| `build-line-stdio` | `build_line_stdio_elf`, `pure_line_exit.rs` | LF framed line (16 stored bytes/17 completed reads), compiler-owned packed ABI and source exit, no output. |
| `build-line-report` | `build_line_report_elf`, `pure_line_report.rs` | Bounded line/length/report data, exact bytes and partial write/error, no duplicated host formatter. |
| `build-stream-report` | `build_stream_report_elf`, `private_stream_candidate.rs` (and private precursor `private_stream_fixture.rs`) | Bounded 32 attempts, persistent Copy state, 16 input/output bytes per line; exact rollback/stop/read/write and ordinary callback ABI. |
| `build --profile resource` | `build_closed_resource_elf`, `closed_resource_fixture.rs`, `closed_resource_graph_fixture.rs`, `closed_resource_graph_build.rs` | One explicit bounded byte-owner graph with direct helpers, Fresh/Transfer, shared/exclusive loans, allocation denial, explicit drops, complete finite source/reference/machine histories, model-only publication. |
| `build --profile typed-sequence` | `build_typed_sequence_elf` (`typed_sequence.rs`), `build_typed_mutation_elf`, `build_mixed_mutation_elf`, `build_composed_mixed_mutation_elf` (`typed_mutation_*`, `composed_mutation_*`); `sequence_module_cli` classifies the exact subroute | Exact typed Vector Copy element/nominal layout, typed reserve/push/read/Len, pop/replace one-frame and mixed/composed, Fresh/Take/return, owner identities and old-value return. All existing finite allocation histories/model-only publication. |
| `build --profile text` | `build_text_elf`, `typed_sequence_kernel.rs`, `composed_text_fixture.rs`, `composed_text_build.rs` | Closed String/Vec<u8>/Vec<u16>, UTF-8 validation/recovery, checked distinct-owner string append, explicit owner lifetime and complete histories. |
| `build --profile scoped-loan` | `build_scoped_loan_elf`, `scoped_loan_fixture.rs`, `scoped_pair_fixture.rs`, `scoped_loan_publication.rs` | Direct shared/exclusive loans, one or uniform two arguments, pair disjointness/identity, growth and restoration, fail on escape/alias. |
| `build --profile heap-map` | `build_heap_map_elf`, `heap_map_gate.rs`, `typed_heap_map_gate.rs`, `heap_map_fixture.rs` | Legacy u64/u64 8/16/64/256/4096 tier selection, larger sparse profile, typed bool/u8/i16/u64 through 8, exact collision/search/mutation/rehash/denial/ownership/two-live-owner bounds. Distinct nominal profiles and no fallback. |
| `build --profile heap-set` | `build_heap_set_elf`, `heap_set_gate.rs`, shared heap object emitter | Same typed key restrictions, max8 slots, duplicate insert read-only, exact table mutations, ownership and finite histories. Separate set identity not inferred from map imports. |
| `build --profile file-prefix` | `build_file_prefix_elf`, `byte_buffer/file_prefix_composite_fixture.rs`, `file_prefix_composite_build.rs` | Fixed input.txt 0..16 bytes, read+close then proved ordinary helper, complete errors and no callback when acquisition fails. |
| `build --profile file-fold` | `build_file_fold_elf`, `byte_buffer/file_fold_object.rs`, `file_fold_build.rs` | Fixed input.txt up to 4096 bytes; exact acquired prefix, 16-byte chunks and verified ordinary init/step/finish. |
| `build --profile file-report` | `build_file_report_elf`, `file_fold_report_build.rs`, `file_fold_object.rs` | Same file semantics plus ordinary proved formatter, bounded actual output and exact partial write/error. Existing model-only build preserved. |
| Private reference/mixed/mini paths | `canonical_mixed_native.rs`, `closed_resource_mixed_fixture.rs`, `closed_resource_nested_mixed_fixture.rs`, `heap_map_iterator_fixture.rs`, `mini_compiler_fixture.rs`, `path_pair_start_fixture.rs`, `typed_sample_fixture.rs`, `byte_buffer/file_validator_fixture.rs`, `buffer_link/file_preparation.rs` | Retain exact finite histories, call/return/owner/argument role observability and no-launch/physical separation; mixed canonical owned+ordinary calls, borrowed iterator, mini compiler aggregate output, file validators. Private gate is not public profile admission. Any later merged PathImage route becomes an additional required row. |

This covers all exported emission entrypoints in `rable-codegen/src/lib.rs`
(ordinary, two object ABIs, four old effect APIs, 16 specialized build APIs).
`typed_mutation_profile` and `composed_mixed_mutation_profile` classify and do
not emit; preserve their closed decisions. `run` must preserve normal Linux
low-byte vs full model return distinctions; signal/timeout/model unknown is
not a successful comparison. No changes to relative operator semantics,
verified source admission or proof replay are required merely to change
backend.

## B. Code-generation and observer migration inventory

The direct Cranelift dependency is four pinned crates in
`rable/compiler/rable-codegen/Cargo.toml` (`codegen`, `frontend`, `module`,
`object`, all 0.116.1) plus their workspace lockfile dependency graph.
The following families instantiate ObjectModule/FunctionBuilder or inspect
Cranelift-specific compiled relocation/frame metadata. Each must migrate;
submodules inheriting `super::*` also need checking, not only direct imports.

| Family | Current codegen/metadata sites |
| --- | --- |
| Ordinary | `lib.rs::{object_for_graph,object_for_graph_impl}`, `lower.rs`, `scalar_entry.rs`; test-only `object`, `object_program`, `FrameObserver` / CLIF and compiled-frame observations in `tests.rs`. |
| Byte/file/stream | `byte_buffer.rs`, `byte_buffer/{stream_lower,bulk_stream_lower,file_acquisition_lower,file_prefix_composite_fixture,file_fold_object,file_validator_fixture}.rs`; `buffer_link.rs` and `io_link.rs` test fixtures, `buffer_link/file_preparation.rs`; file-fold/report capture and link checks. |
| Pure byte/line/stream | `pure_byte_io.rs`, `pure_line_exit.rs`, `pure_line_report.rs`, `private_stream_candidate.rs`, `private_stream_fixture.rs`. |
| Resource/mixed callers | `closed_resource_fixture.rs`, `closed_resource_graph_fixture.rs`, `closed_resource_mixed_fixture.rs`, `closed_resource_nested_mixed_fixture.rs`, `canonical_mixed_native.rs`, private bridges. |
| Typed and text | `typed_sequence_kernel.rs`, `typed_mutation_fixture.rs`, `composed_typed_fixture.rs`, `composed_text_fixture.rs`, `scoped_loan_fixture.rs`, `scoped_pair_fixture.rs`, composed mutation and publication adapters. |
| Associative | `heap_map_fixture.rs`, `heap_map_iterator_fixture.rs`; typed/set gate wrappers share these compiled/linked object paths. |
| Mini compiler | `mini_compiler_fixture.rs` uses ordinary graph emission and binds exact compiled call relocation/site metadata. Later fixed PathImage code likewise needs the new ordinary backend to preserve helper ABI. |
| Readers/validators | `freestanding.rs`, `buffer_link.rs`, all fixture link/metadata captures using `cranelift_object::object::{Object,ObjectSection,ObjectSymbol,ElfFile64,RelocationKind,...}`. Remove the reexport dependency as well as native codegen. |

Existing specialized emitters obtain `CompiledCode` and `FinalizedRelocTarget`
for frame, instruction-site and exact import-call capture, with `X86CallPCRel4`
and sometimes `X86CallPLTRel4`. Serialized metadata checks use Relative /
PltRelative direct call records. The owned emitter must expose its exact
semantic code/frame/symbol/relocation manifest, but independent readers must
still validate actual bytes, not accept that manifest as evidence by itself.
Never silently substitute fabricated event markers or omit a caller/return
trace because the new instruction sequence differs from the old backend.

## C. Core machine capability / ABI checklist

1. **Typed scalar/evaluation semantics:** canonical 64-bit register/slot
   representation for signed and unsigned 8/16/32/64, bool and Unit return;
   exact source-width overflow, division/remainder including min/-1 and zero,
   signed/unsigned comparison, casts/Fits, bitwise/shift and Boolean
   short-circuit semantics. Distinguish fallback machine guards from exact
   same-check proof elimination; never invent evidence for absent checks.
2. **Control flow and resource limits:** verified CFG entries/edges,
   initialized inputs/local assignment/merge, loop invariants and real
   backedges, unreachable traps, deterministic label/fixup layout. Respect
   existing frame (256 KiB for ordinary aggregate slots) and 2 MiB reachable
   native call-chain bound, check alignment and temporary evaluation spills.
   Future stronger bounds need separate explicit admission, not narrower
   parity hidden behind fallback. No branch into header, padding or middle of
   instruction; reject invalid displacement/label and unsupported opcodes.
3. **Calls and stack ABI:** closed verified reachable acyclic helper graph,
   caller/callee-save registers, stack alignment/spills, return addresses,
   up to 32 canonical argument words (including hidden result pointer),
   register then ordered stack argument words, scalar RAX, zero Unit.
   Preserve stable declaration identity and local helper symbols, export
   only target's fixed entry. External scalar transport remains separate:
   up to 8 raw full words, exact validation, RAX status and RDX value,
   no implicit sret/LLVM extension or raw reference transport.
4. **Owned Copy layouts:** local scalar arrays and nominal records with
   recursive declaration-order layout, bounded fields/subarrays, whole-value
   snapshot, exact indexed/field-place bounds including zero length, mutation
   isolation; exact nominal enums/sums, active-tag projection guard and
   zero inactive slots; aggregate call arguments flatten in exact order;
   aggregate result hidden caller-owned scratch (minimum aligned 8 bytes
   even zero words) and zero sentinel. Exact generic specialization identity
   is already present in MIR; no source name-based approximation.
5. **Borrowed values:** immutable borrowed fixed arrays and dynamic slices
   with shared/exclusive rules; pass pointer+extent only in admitted internal
   ABI, reconstruct initialized aliases and exact relative bounds; windows,
   mutation frames and nonescape. Separate scoped owning sequence loans,
   nested owner restoration and distinct peer mappings.
6. **Effectful graph lowering:** resource/sequence/file/stream/map/set
   operations keep actual initialized bytes, logical token/descriptor
   identity and finite allocation/read/write response histories. Distinct
   verified representation/contract gates can be bridged to one native
   assembler/ABI, not collapsed into a proof-free generic CFG.
7. **Independent verification:** model supports every new emitted instruction
   variant with exact register widths, flags, stack/memory effects, address
   bounds and traps, syscall/runtime effect observations. Compare actual
   machine bytes against original verified MIR/reference, full return before
   low projection, exact event sequence, pointer/byte/owner restoration and
   failure behavior where applicable. Independent model unknown means
   inconclusive/fail closed. Don't constrain the emitted code to a single
   old instruction sequence if alternate correct O0 lowering is valid.

## D. Object, relocation, link, freestanding and runtime work

**Current packaging:** `lib.rs::link_parts_inner` writes fixed `START`, emits
`main.o`, invokes GNU `as --64`, GNU `ld` for static Linux ET_EXEC, and adds
optional fixed runtime/stdio/ordinary helper objects. `link_file_prefix_parts`
uses separate exact file/helper linkage. Many private wrappers inspect actual
linked symbols and call displacements; `freestanding::publish` publishes ET_REL
without invoking assembler/linker, no overwrite. Runtime code generation uses
pinned Rust `rustc --target x86_64-unknown-linux-gnu --emit=obj`, not Cranelift:
`buffer_link::{compile_support_object_configured,compile_collection_runtime_object}`
and other fixed buffer variants, `io_link::compile_runtime`, typed mutation
runtime compilation. Runtime source files are `rable-runtime/native/linux-buffer.rs`
and `linux-byte-io.rs`; current fixed ABI validation rejects wrong imports,
exports, weak/dynamic symbols and mismatched map/static markers. This source
inventory is not a claim that the current generated runtime is self-hosted.

**Migration stages:**

- **ET_EXEC v0:** sectionless deterministic header, fixed startup, RX code,
  non-executable stack; exact extent/entry/code bytes, no external symbols.
  Suitable for first closed scalar O0, not enough for full old parity.
- **Own relocatable object v1:** independent ELF64 ET_REL writer/reader with
  canonical `.text`, `.symtab`, `.strtab`, `.shstrtab`, `.rela.text`, empty
  non-executable stack note, alignment/offset/size checks; fixed exported
  `rable_entry` or `rable_entry_scalar` only and local reachable functions.
  Object ABI may retain defined local relocations but never unresolved
  freestanding imports, dynamic/weak/unexpected symbols. Link harness and
  freestanding guest/ABI tests must still work in actual normal Linux and
  the specifically scoped no-OS guest test where applicable.
- **Closed multi-object linker:** explicit exact import/export catalog,
  deterministic layout of object sections/functions/data and stable symbols,
  allowlisted relocation kinds from actual audited object producers. Direct
  call PC-relative fields must resolve exactly by target declaration, return
  address/ABI and signed-width bounds. No duplicate/overlap, missing target,
  ambiguous symbol, unexpected relocation/addend, branch to data/padding or
  relocation outside owned extent. Reject external PLT/GOT/dynamic resolution;
  if old PLT-relative call records are statically resolved, define the exact
  local-symbol semantics independently. Runtime compiled object relocation
  kinds need an explicit inventory and parser before accepting them, not a
  guessed list or `ld` fallback.
- **Static data and final image:** include separate readonly data and RW
  initialized/zero-fill regions only for admitted runtime/layout objects,
  never W+X, explicit load offsets/alignments/file+memory bounds, no dynamic
  interpreter, exact nonexec stack note, code ranges and entry. Support exact
  descriptor data/marker sizes, alignments and initialization (e.g. current
  `rable_map_state` 520-byte state, iterator 184-byte sidecar, tier/mode marker
  readonly word); no generic writable-pointer exposure. Preserve exact
  independent decoder runtime memory boundaries and relocation effects.
- **Runtime strategy:** first full-Cranelift removal may retain these fixed
  Rust-compiled, independently checked support objects as explicitly trusted
  ABI companions (not a fallback for Rable-generated code). For a backend
  with no external compiler/assembler/linker on native builds, replace that
  packaging with own audited runtime emission or Rable-compiled support
  objects; all configurations (plain, UTF-8, bulk append, stream, file,
  path-valid, map tiers, set, iterator, typed mutation) require exact matching
  ownership/initializedness, syscall/error and no-clobber behavior. Include
  later path writer/open-create-new, startup argv and no-follow logic once
  integrated. Do not equate removing Cranelift with replacing the support
  runtime, host Rust stage0 or verified-source solver.
- **Installation:** no public writes before exact proof/ABI/format/model
  admission; atomically publish to fixed caller-selected path with existing
  no-clobber protections and no partial artifact on error. Keep build-time
  model-only routes free of generated host launches; retain only separately
  authorized/bounded native observations required by each current gate.

## E. Milestone acceptance plan and definition of done

| Gate | Exit criterion |
| --- | --- |
| O0-0 private scalar | First admitted closed ordinary scalar source, original proof binding, independently decoded exact ELF/full return vs old oracle, distinct equal-result programs produce different code, mutation/false contract negatives. No default/public switch. |
| O0-1 ordinary parity | All scalar widths/operators, CFG/call/stack, records/arrays/sums, lexical/owned and borrowed slices, modules/generics and proof replay accepted to same semantics. Every ordinary native corpus passes with owned backend, including aggregate result ABI and negative guards. |
| O0-2 object/ABI parity | Both exported freestanding APIs, linear variants and external full-word input/status pair, internal helpers and no-clobber objects; external linker ABI/C harness and scoped guest observation. |
| O0-3 effect/collections parity | All four implicit effect routes, all nine explicit profiles, all byte/line/stream report routes and private mixed/composed fixture families produce independently validated owned machine code and keep the original schedule/ownership/byte/status coverage. No fallback or reduced admission masquerading as parity. |
| O0-4 integration and dependency elimination | Replace every invocation in A/B, remove all four Cranelift crates and their transitive lockfile graph (including metadata reexport/test-only CLIF), preserve migrated tests/CI matrix, independent object/decoder gates and deterministic package. Fresh locked/offline full workspace and standalone model/Lean/native profiles, exact source and proof artifacts, both positive and negative fixtures; no fallback dependency hidden behind unsupported profile. |
| O0-5 standalone native toolchain (distinct) | Own closed static linker/object packaging and runtime companion strategy accepted; no GNU as/ld or rustc subprocess needed for normal Rable-to-native emission. External tools allowed only as independently identified test harness, not actual codegen fallback. |
| Bootstrap (distinct) | Existing stage0 builds actual Rable-written backend/compiler subset; stage1 compiles actual same source to stage2; compare independent semantic corpus and reproducible equivalent bytes under pinned environment. No claim that bootstrap proves compiler correctness, arbitrary language coverage, or the full systems-language MVP. |

**Final proof of absence:** after migration, source search for Cranelift
symbols/imports and normal/native emitter subprocess calls, inspect dependency
resolution and lockfile, fresh offline build with no Cranelift packages
available, run all production and migrated mandatory test paths using only
owned backend. Historical docs may mention old backend but must label it
historical. Transitional comparison data/tests may live in a separately
frozen baseline workspace; none can be a dependency of the shipped/mandatory
owned route. The release acceptance requires actual command/profile behavior,
not just `cargo tree` absence or a handful of successful demos.

Test corpus anchors include all existing `rable-codegen/tests` native/object
families: aggregate/owned generic sums, const generics/constants, modules,
canonical/portable replay, signed range/structured loops, record tables,
field/slice loops and cursors, scalar ABI/freestanding/linker harness,
associative reference, line ABI/output object, mini AST, nested mixed ABI,
byte/file/UTF-8/append/owning result/string, scalar/bulk stream. Unit fixtures
and isolated proof/stream/collection CI shards are additional mandatory
coverage. Remap Cranelift-specific frame/reloc assertions to owned emitted
frame/reloc facts plus independent actual-byte decoding, not test deletion.

The first executable and subsequent parity milestones remain explicitly
private until their independent gates are accepted. Full replacement is
complete only after O0-4, regardless of partial private successes. O0-5 and
bootstrap are separately tracked goals rather than hidden claims about O0-4.

### Further retained model and fixed native evidence

The tiered and typed heap Map caller (27d5bb4b) retains the original
source/proof/runtime catalogs and exact sparsity-bound rejection.
The independently accepted normal Linux smoke at 202e3ddb checked 111
retained model histories before a single controlled run of nine images.
Observed normal low statuses: 116, 211, 77, 105, 77, 1, 77, 1, 73.
No physical allocation-denial sweep or arbitrary-source capability
is inferred. Borrowed iterator caller f41dfc7c similarly retains the
original model gate; it is not a generally admitted cursor interface.

The exact byte-stdio source-bound model and retained smoke gate at
5ebf8afa compare both original images against 516 cases each (514
distinct, 512 callback cases), including all source bytes, EOF and
explicit I/O errors. The accepted fixed physical suite separately
observed the eight fixed input/output cases on each of the two images.
No new physical launch is performed by this integration; those harnesses
remain explicitly ignored opt-in gates. These are additions to private
evidence and do not change the default backend, public build selection,
or the scope of the real experimental ordinary library.

Borrowed iterator normal native acceptance at 48a135f4 separately retained
the two original images, 3 and 15 model histories (18 total), and observed
the normal statuses 73 and 1. The original source/proof/owner/event
comparison and exact retained image checks are prerequisites to that
one fixed smoke. It remains ignored; this integration never repeats it.

### Isolated linked file and line evidence; normal unlinked effect feature

The exact retained file-prefix caller/conditional companion and
LineExit checked scalar callback linked-model and fixed native gates
(fd64d2a1 and 81d0870e) remain private and explicitly ignored for native
execution. Their original model/no-launch tests remain mandatory. The
selected aggregate caller and checked ingress/hidden-result emitter
2dc25672 is an unlinked source-bound emission/relocation candidate only;
no aggregate linked report, actual machine history or physical acceptance
is inferred. No other source route or default is selected automatically.

A separate actual normal-library own-o0-effects-experimental feature
retains a generic sealed typed Vector proof as an unlinked ET_REL data
artifact with exact source-bound descriptor, not linked machine history
acceptance. Its mandatory integration test enables the feature in the
normal library without cfg(test), compares two distinct original proof
tokens (including a changed nominal input), and never writes an image or
invokes a generated process. The direct read-only object-reader dependency
is pinned at existing object v0.36.7; the independently reviewed own
linked metadata binder namespaces no longer rely on a Cranelift reexport.
Legacy runtime/linker and shared existing object validation remain until
their own separately verified migration.

The accepted LineExit normal observations used two original source images,
each compared across 1,863 independent actual-model histories before its
eight fixed physical cases (3,726 model rows and 16 normal native cases
total). In each fixed run, expected status and exact consumed input
offset agreed and stdout/stderr were empty; the retained image remained
unchanged. This is bounded input evidence, not a general line-driver
claim.

The raw selected aggregate observer at 04901987 binds original source
call chronology, concrete hidden result pointer homes and actual retained
raw machine observations; this is not yet a Report ET_REL or linked
runtime admission. The implicit byte-owner threshold fixed candidate
(a6e609f3, original model b03e5fcb) matched 546 independent model rows,
then seven normal fixed Linux cases [42, 11, 66, 65, 1, 1, 0]. The last
verified stdin byte 42 appeared as stdout byte 42. The normal native
test remains ignored and this integration has not repeated it. Its
distinct implicit relocation wire IDs and source site budget are not
extended to the typed Vector, heap-map, cursor, or mixed profiles.
