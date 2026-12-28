# Own O0 parity checkpoint: 23 native APIs and nine profiles

**Inventory and published integration baseline:** `22dd21e1`. Independent signed
worktrees beyond that baseline are recorded separately below. This is a
capability ledger, not a percent-complete estimate; the default compiler is
still Cranelift. All 23 original native emission APIs remain obligations, not
just the nine explicit `build --profile` choices. The two newer own-O0
experimental library APIs on 22dd and the separate accepted typed-object
feature do not reduce that inventory.

Evidence labels:

- **Feature**: accepted normal (non-test) explicitly selected own library
  artifact, within its documented subspace. No path publication or implicit
  dispatch. Does not mean the corresponding old API is fully replaced.
- **Model**: accepted actual own instructions/object/linked image compared
  with original proof/source and independent model on the indicated scope;
  not a plan or test result from the old producer.
- **Physical**: separately approved fixed normal Linux observations on
  retained whole images after their full model preflight. No denied-allocator
  sweep, physical internal chronology or arbitrary inputs inferred.
- **Components/source**: partial planner, ABI, encoder, object or source-only
  candidate. The same row can have accepted evidence for one subset and
  components/source for a different subset.
- **Open**: required behavior is absent from the accepted own route or not
  yet shown equivalent. A pending candidate is not accepted automatically.

No row below is marked complete public replacement. Existing classifiers,
proof tokens, error/admission contracts, path publication and toolchain must
remain unchanged until the corresponding full scope is accepted.

## 1. Original native emission surface

The exact API list in `compiler/rable-codegen/src/lib.rs` contains 23 old
emit/build functions (the two mutation profile classifiers are not emitters).
The three ordinary/object APIs, four implicit effect APIs, four stdio APIs,
and twelve explicit profile subroutes below account for all 23. The four
typed-sequence entries share one explicit CLI profile, producing nine
choices overall.

| # | Original API and route | Accepted own evidence | Remaining obligation |
|---|---|---|---|
| 1 | `emit_elf`: default, linear, portable ordinary build/run/validate | Feature (seven routes: ClosedScalar, ClosedWidth, ClosedScalarDirect, WideDirect, RankedScalarLoop, FixedCopy, DynamicCopy; integrated at 22dd). Actual fixed scalar, width, call, ranked-loop and Copy image/model gates exist; fixed normal smoke observations remain separate. | Whole ordinary accepted graph (Unit and enum/sum representations, general Copy calls/loops, slices/references, full ABI and original size/shape bounds), then exact ordinary admission and output publishing. |
| 2 | `emit_freestanding_object`: closed selected original export | Feature at 394c9611/ab33aa5d: ClosedScalar and ClosedScalarDirect (u64/Bool), sealed original selected entry and exact ET_REL. | Full signed/unsigned widths, Unit and general selected rooted closures, stack/aggregate/slice ABI, all original admitted bodies, independently observed hosted/guest callable behavior and unchanged no-clobber publication. See separate pending object branches. |
| 3 | `build_scalar_object`: checked external word ABI | Feature at 394c9611/ab33aa5d: CheckedScalar, 0..8 external raw words and all eight widths/Bool, exact canonical extension checks including seventh/eighth stack ingress, status/value full-word sample observations. | Unit success, arbitrary admitted internal callers and helpers, aggregate/loop/borrowed body support, full wrapper/callee preservation and independently established valid/invalid transport contract beyond finite samples. |
| 4 | `emit_byte_buffer_elf`: implicit byte owner/UTF-8 route | Separate Model b03e5fcb: seven original own linked cases, 30 threshold rows and 516 one-byte stdio policies. Not integrated in 22dd. | Complete allocator/effect histories, original source graph breadth, separate literal stdout transform, both effect record and machine observation; source-only physical gate9b81a314 and expanded history source oracle cbd02d28 / CPU watch d5874a98 pending. |
| 5 | `emit_file_buffer_elf`: implicit file owner route | Open. Explicit FilePrefix evidence does not substitute this API. | Actual own file acquire/read/overflow/close and owner CFG on original proof plus all error histories. |
| 6 | `emit_stream_loop_elf`: implicit scalar stream | Open. Ordinary RankedScalarLoop is not an effectful stream backend. | Original per-byte runtime loop, EOF/error/stop and state behavior, actual linked images and source effects. |
| 7 | `emit_bulk_stream_loop_elf`: implicit bulk stream | Open. | Original chunk/read contract, initialized prefix and partial/error histories, runtime/source and machine chronology. |
| 8 | `build_pure_byte_stdio_elf`: build-byte-stdio | Model + Physical 5ebf8afa: two distinct original own caller/callback images, 516 histories each (514 distinct), eight fixed inputs each physically observed (16 runs). Bound exact original scalar callback and existing runtime. | Generic sealed proof-to-own route, original admissible callback bodies/contract bounds, output API and publication. |
| 9 | `build_line_stdio_elf`: build-line-stdio | Separate Model bd65122e: own caller and scalar callback, two original sources x 1,863 (3,726 total) linked model observations. e9b3d0b8 callback model 9,216 queries; Physical 81d0870e: 16 fixed normal Linux cases accepted after same-image preflight. | Generalized original line ABI/graph and publication; retain read/overflow/EOF/result semantics. |
| 10 | `build_line_report_elf`: build-line-report | Components/source: 85d6eb70 I/O ABI, caller512d25a9, original aggregate callback plan and source emitter pending. | Actual ordinary callback and selected sret/field ABI, linked source/state/read/write chronology, partial/error cases and real output. |
| 11 | `build_stream_report_elf`: build-stream-report | Components/source: multi-line StreamReport plan in progress. | 32 attempts, state transfer/rollback, exact callback packed ABI, read/write/EOF/error and bounded line report bytes; actual own callbacks/caller/linked gate. |
| 12 | `build_closed_resource_elf`: resource | Model + Physical 7b1b5042: original byte-resource graph, eight complete histories and normal42. Private mixed b0e6a61f and nested560d6742 also own ordinary/resource boundaries and respectively three/seven histories, normal73/73. | Generic admitted bounded resource graphs and exact ownership/failure behavior for original API; private fixed evidence not normal public resource route. |
| 13 | `build_typed_sequence_elf`: typed-sequence / Vector | Model 33994e2a, Physical 1400db7f: four exact composed vectors, 20 full +16 short histories, normal173/181/173/173. | Entire original admitted scalar/nominal shapes and composed ownership graphs. Separate Feature 6e75d0ec accepted one normal non-test typed Vector ET_REL integration (sealed original layout, independent exact original source binding, no linked image or runtime); linked proof/model production artifact and publication still open. |
| 14 | `build_typed_mutation_elf`: typed-sequence / single mutation | Components accepted for whole typed mutation machinery and distinct wire/import handling; actual composed evidence below. | Exact distinct single-frame original policy, old-value return, callable source shape, full histories and separate no-fallback original route acceptance. Do not equate composed fixture with this complete API. |
| 15 | `build_mixed_mutation_elf`: typed-sequence / mixed mutation | Components accepted; composed mutation linked evidence below is not full separate mixed route. | Original mixed same-frame pop/replace combinations, shape and allocation schedules; preserve classifier and old accepted/rejected corpus. |
| 16 | `build_composed_mixed_mutation_elf`: typed-sequence / composed mutation | Model c6b7cc88, Physical e34e1450: two exact own graphs, 30 full/short histories (including adjacent element), normal41/41. | General bounded original admitted source modules and publication, not two fixed examples. |
| 17 | `build_text_elf`: text | Model 1d055551, Physical 5aee8b9f: six original conversion/append images, 66 histories, normal42/43/42/42/42/44. | Original String/Vec<u8>/Vec<u16> scope, multi-frame owners/UTF-8/append gate and production artifact path, preserve original error bounds. |
| 18 | `build_scoped_loan_elf`: scoped-loan | Model d867fc82, Physical 8240a553: three fixed original single/pair graphs, 25 histories, normal173/42/42. | All original admitted signatures, caller/lender pairs and growth/return restoration, exact nonescape/alias rejection and normal artifact path. |
| 19 | `build_heap_map_elf`: heap-map | Model + Physical af96357f narrow Map/Set cohort 82 histories across six images; tiered/typed Map 27d5bb4b and 202e3ddb 111 histories, nine normal statuses116/211/77/105/77/1/77/1/73. Fixed borrowed iterator private evidence listed below. | Generic existing legacy 8/16/64/256/4096, typed key/value through8 and 4096 sparse workload policies, all supported graph bounds and precise roles/peer/denial. No claim unrestricted hashing or arbitrary capacity. |
| 20 | `build_heap_set_elf`: heap-set | Model + Physical same af96357f six-image cohort includes two distinct Set images, normal1/1; separate import/return identity and read-only duplicate insert. | Original complete typed max8 admission and independently linked generic publication, not treating Map proof/caller as Set. |
| 21 | `build_file_prefix_elf`: file-prefix | Separate Model 8e0528d8 and Physical fd64d2a1: actual original conditional three-word callback plus own file caller; 14 fixed Linux cases. | All currently admitted fixed-path 0..16 source callbacks, same conditional Ready and close/acquisition semantics through generic original proof and production path. |
| 22 | `build_file_fold_elf`: file-fold | Accepted ABI b747e313; source caller7557cf01, link descriptor0fb99049 and callback catalog3b9f907d pending complete own closure/model. | Original 4096-byte acquisition snapshot/16-byte chunks, real verified init/step/finish original graph incl aggregate sret and multiple roots; linked actual finite histories, errors and publication. No own linked acceptance yet. |
| 23 | `build_file_report_elf`: file-report | Same FileFold/Report ABI and source-only caller/callback catalog; separately required formatter. | Exact output byte contract and partial writes/errors, no old or constant formatter substituted, complete linked/model and fixed physical acceptance. |

### Nine profile choices (coverage summary)

| Profile | Status at this checkpoint |
|---|---|
| resource | Fixed own modeled + normal physical; generic public proof route open. |
| typed-sequence | Fixed Vector and composed mutation modeled + normal physical; separate one-frame mutation/mixed route coverage and full generic profile open. Separate accepted generic Vector normal ET_REL feature, not a linked artifact. |
| text | Fixed conversion/append model + normal physical; general proof/public route open. |
| scoped-loan | Fixed single/pair model + normal physical; generic proof/public route open. |
| heap-map | Fixed narrow/tiered/typed model + normal physical; general exact legacy tier/classifier coverage open. |
| heap-set | Fixed typed distinct model + normal physical; generic admitted Set route open. |
| file-prefix | Separate actual own model + fixed physical branch; common integration and generic public admission open. |
| file-fold | ABI accepted, callback/caller source pieces pending; no linked actual own candidate yet. |
| file-report | Same as Fold plus formatter/write; no linked actual own candidate yet. |

No explicit profile may become available via implicit fallback. The four
implicit effect routes intercept the same default build/run/validate in a
fixed dispatcher order; parity includes that original selection and
rejection behavior, not merely the explicit profile list.

## 2. Selected objects, internal ABI, ordinary data and private gates

- **Feature:** the normal `own-o0-experimental` library on 22dd retains seven
  explicit immutable ELF routes and three distinct object routes from 394c.
  Old `emit_elf`, `emit_freestanding_object`, `build_scalar_object` and the
  normal CLI have not switched. The separate `own-o0-effects-experimental`
  candidate 6e75d0ec passed one normal integration for the explicit TypedVector
  `compile_experimental_own_o0_effect_object` seam, accepting sealed
  PreparedComposedTypedMachineLayout and returning an immutable unlinked ET_REL
  with independent original source descriptor and proof/route binding. It does
  not include linked machine history validation, runtime, tool or host execution;
  common integration remains separate. Independent models retain original source
  checks, full return/chronology, exact bytes and proof identity. No launcher.
- **Object gaps:** source-only separate **1a7f008a** closed all-width scalar and
  empty Unit ET_REL, **3c3fa0e3** selected wide direct sparse original-ID
  closure, **69a237c9** child seven/eight internal scalar words. Formatting
  passed, no guarded acceptance/physical yet. Existing checked external
  eighth stack word model is a separate accepted boundary (df172dfb);
  neither proves arbitrary internal stack transport. Keep selected original
  source IDs and no fake main, exact export/section/reloc semantics.
- **Internal calls:** current normal wide feature accepts at most six
  scalar words. The new private Stack8 child uses actual outgoing bank
  geometry and independently modeled seventh/eighth homes, no broad 32
  admission. Original maximum is 32 flattened words incl hidden sret,
  first six register words and ordered remaining stack words. Separate
  accepted aggregate ABI metadata (8095 family) and selected aggregate body
  planner `96e3d71d` (28 guarded tests) plus exact byte/source emitter `2dc25672`
  (53 tests) are components, not fully observed arbitrary calls or
  full stack/sret parity. The selected report wrapper and independent
  actual x86 chronology observer `95054077` was queued for its first guard;
  ET_REL adapter is separate source work. Raw stack/aggregate proof/model and existing
  frame/chain budgets still open.
- **Ordinary Copy:** fixed and dynamic nominal records and arrays accepted
  feature subsets; complete stage/lane and finite dynamic arm observation.
  General calls with value flattening and hidden result pointer, loops over
  aggregates, enum/tagged sums, Option/Result, mutable/shared references,
  fixed/dynamic borrowed slices and original aggregate bounds remain open.
  Selected aggregate body/line/report closure work is distinct new source,
  not acceptance of these general categories.
- **Private canonical/mixed:** byte resource, exact single/nested mixed
  original scalar companion and resource graphs have Model + Physical
  evidence (7b1, b0e, 560d above); arbitrary generalized graph/call
  composition remains open. Keep proof-dead source sites and exact actual
  call/return guards. Fixed borrowed map cursor at 48a135f4 has 18 original
  model histories (3+15) and two normal observed statuses73/1; not a generally
  admitted iterator interface.
- **Other private requirements:** original typed Sample, file validator,
  Mini compiler and exact PathImage helper/compiled object paths must
  migrate from old ordinary producer/metadata capture. The accepted
  fixed mini compiler same-image Linux rehearsal generated four target
  normal statuses42/42/42/255 at 3d05805e, but that program itself was
  built before full own O0 migration. It is not evidence that Rable
  compiles itself or that the old native routes are replaced.
- **Freestanding:** previous isolated no-OS x86 guest demonstration was
  an old checked object, not a general O0 guest gate. Preserve exact
  callable ABI and guest behavior when the own selected object reaches
  matching full scope.

## 3. Readers, native runtime and dependency closure

The direct object-reader migration f82a8c56 (separate exact accepted branch)
replaces 26 old `cranelift_object::object` references in 12 already accepted
own O0 read-only binders with a direct dependency alias, pinned
`object = 0.36.7`, default features off, explicit read/std. Locked offline
Linux-target metadata and feature tree, 264 normal O0 no-launch tests
(12 ignored), feature library check, default/feature strict and fmt passed.
The writer feature remained enabled by the existing legacy
`cranelift-object` dependency, not the new read-only edge. All-platform
offline metadata lacked an uncached unrelated platform dependency; the
targeted Linux graph succeeded. This is not a full parser migration, an
isolated no-Cranelift compile, or a removal of old metadata code. Merge with
the common accepted baseline and repeat exact tests first.

The original inventory baseline and current 22dd manifest still have all
four direct pinned Cranelift dependencies (0.116.1): codegen, frontend,
module and object, their transitive Cargo.lock graph and legacy compiled
relocation/frame metadata. Still required:

1. Move remaining legacy read-only validator uses to a direct reader
   (exact same negative semantics); isolate the synthetic object writer
   used only by tests in a dev-only dependency and then verify feature
   closure without any Cranelift. Existing `ObjectModule`,
   `FunctionBuilder`, CLIF and legacy compiled metadata sites must be
   removed from every production and mandatory test path, not just renamed.
2. Own deterministic ET_EXEC/ET_REL already covers bounded ordinary artifacts
   and closed typed local/internal-runtime relocation catalogs. Effectful
   fixed gates still deliberately use existing trusted startup, internal
   runtime objects compiled by Rust and existing assembler/linker tooling.
   Those are separate dependencies from Cranelift. Preserve existing
   read-back of actual sections/symbols/relocations, exact startup and
   no-clobber policy as generic own link/publish routes are developed.
3. No own producer may retry Cranelift or a different proof profile. Keep
   explicit, temporary independent differential tests until accepted
   parity; then remove the legacy emitter dependency and replace any
   test-only old comparison with independent source/model proofs and
   retained expected fixtures. Run clean locked workspace, all features
   and package dependency closure to prove the old code is unavailable.
4. Full mandatory CI, old positive/negative route and CLI corpus,
   independent bounded proof/model histories and separately approved
   real hosted/freestanding regression, duplicate reproducible unpacked
   release artifact and exact dependency tree excluding every
   cranelift-* package before declaring replacement.

## 4. Next gates, separate from self-hosting

Integration queue, not a promise of scope completed: test and accept the
selected width/Unit, selected wide call and Stack8 candidates independently;
then internal aggregate/32-word call body transport and ordinary full
Copy/sum/borrowed coverage. Complete general production typed resource
object-to-linked proof/model seams. Finish implicit byte full histories,
own line/file/report callbacks and callers, and missing implicit
file/stream routes. Repeat the inventory against every old callsite,
merge accepted reader migration and remaining reader/writer split, and
only then plan an explicit default/cutover gate against the whole existing
surface.

After O0 parity, Rable-written backend code, runtime/tool packaging and
stage0 -> stage1 -> stage2 self-compilation/reproducibility remain independent
milestones. The current Rust-owned O0 does not itself establish self-hosting.
O1/O2/O3 are optional subsequent semantics-preserving optimizations, not an
excuse to skip complete O0 coverage or a prerequisite for the first
self-hosted compiler.
## 5. Subsequent exact accepted components (not a public cutover)

The later integrated candidate 36eed6c6 retains the earlier required
coverage and separates rable-logic proofs into its own mandatory CI
shard with the original exact four associative exclusions. Its code
parent c19b3ae5 passed the complete local no-launch gate (317 O0 tests,
17 physical tests still ignored, normal library feature 4 + object 2
+ typed ownership ET_REL 1, old reference73/x86109/semantics19, fixed file-prefix/mixed/nested no-launch, and strict checks).
The direct pinned object-reader edge at f82a8c56 and exact reader
namespace migration are integrated; remaining metadata/runtime and
legacy producer dependencies are still open.

Two additional independently accepted branches enter the next source
integration separately:

- Full implicit byte-owner effects, 9edc925c: seven original retained
  linked own caller images, 825 exact independent histories (544 complete,
  281 missing-response). Per original case: 2+1, 16+15, 6+5, 3+2,
  1+0, 2+1, 514+257. Complete role/frame/source chronology and actual
  byte/owner/event order agree, including exact stop before missing
  syscall; six altered observations reject. The existing threshold
  smoke a6e609f3 separately completed seven fixed normal Linux results
  [42,11,66,65,1,1,0] after 546 threshold rows. This is a fixed bounded
  implicit profile (64-byte cap, at most four allocations, 256 steps,
  1024 rows, at most one read and one write), not general repeated
  stream, file or loop I/O admission.
- Original bounded LineReport, cd0f979c and 3fc17b74: 353 independent
  raw selected aggregate observations (76 hidden returns, 304 writes)
  and 2271 linked actual model histories (1863 complete, 272 write
  failures, 136 exact exhaustion). Exact source-bound caller/companion,
  relocation/E8 and status/byte/prefix-order comparisons retain their
  negative tests. The one authorized fixed normal Linux smoke checked
  nine original cases including EOF/LF, suffix, NUL, ff, full/overflow
  and read-only stdout initial EBADF; exact output/status/consumed
  offset and retained object identity matched. This is bounded Model
  and Physical evidence, not the general report API replacement.

The added source integration itself has not yet passed its complete
combined local/remote gate. Its physical harnesses remain explicitly
ignored and were not repeated. The default compiler, all original
23 public emission APIs and explicit/implicit dispatch obligations,
own general runtime/linker and self-hosting milestones remain as
specified above.