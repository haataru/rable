# Rable self-sufficiency roadmap: from mixed program to bootstrap

Baseline: public associative profile commit `c59b1186`; borrowed Map cursor
checkpoint `185a189b` on main. The following checkpoints have local source,
proof, or model evidence; they do not imply a release or independent audit.
This document tracks functional
acceptance, not LOC, test-count percentages or a promise of production safety.
No code, design or implementation from another verifying compiler is used.

## Completed capabilities (bounded, verified scope)

- Ordinary typed MIR, scalar/Copy records/arrays, nonrecursive calls, contracts,
  inductive loop conditions, generic specialization and static trait subsets.
  The existing Cranelift backend emits native Linux x86-64 ELF and freestanding
  objects; canonical MIR artifacts and independent concrete machine observations
  exist. This is not yet a self-hosted or independently proved compiler backend.
- Separate resource and typed sequence profiles support owner transfer,
  call-scoped loans, allocation denial and cleanup. Dynamic `String` and
  `Vec<T>` cover explicitly admitted shape/operation profiles; arbitrary nested
  owning fields and automatic drop are not thereby admitted. The new private
  canonical byte-owner graph below is the first bounded cross-domain call
  composition. The separate canonical typed sequence proof/reference gate
  extends this to typed owner histories, not general typed owning aggregates.
- Public bounded Map/Set support includes explicit type/tier selection and
  complete finite histories. Private typed Map cursors have two fixed real
  Linux observations; they are not a public iterator API or general lifetimes.
- Public bounded stdin line/stream and file fold/report profiles run real
  applications. Their protocols, file acquisition, partial writes and state
  transfer are separately modeled. General runtime paths, argument parsing,
  arbitrary read/write composition and effects remain separate tasks.
- Reproducible locked/offline package rehearsals passed on the fixed local
  environment. No official release, independent security audit or broad
  external reproducibility claim is implied.

## The architectural blocker

The ordinary `rable_mir::Program` (`lower/mod.rs`, `artifact.rs`) rejects every
nonempty effect. `ResourceProgram`, `owned_sequence::SequenceModule`,
`heap_map_graph::{Graph,TypedGraph,SetGraph,MapIteratorGraph}`, `byte_buffer`,
`stream_loop`, `bulk_stream_loop`, `file_prefix_composite`, `pure_file_fold`,
`file_validator`, line/stream ABI and ownership-specific proof gates each have
real independent semantics but remain separate admissions. `rable build`
selects one explicit profile (or the default closed ordinary verified entry).
No `auto` may try unrelated profiles until one passes; this would not prove
composition, effect preservation, ABI validity or safe ownership.

First integration is **one exact source snapshot, one resolved declaration
catalog, one explicit call graph**, with disjoint representations where their
semantics differ. Stable global declaration IDs identify ordinary pure MIR
functions and effectful typed resource CFGs. Source effect declarations decide
the representation; the constructor never changes effects, creates a fake
helper body, strips source obligations or accepts an externally supplied graph.
Old profile-specific validators remain unchanged at their public entry points.
The first private structural `CanonicalProgram` admits one standalone module,
parameterless Alloc main, ordinary total/verified immutable scalar helpers
(u8/u64/bool ABI) and global-ID direct calls. A resource-to-pure call retains
its actual operands/destination and the ordinary helper is lowered by the
existing full MIR, not reduced to the resource subset. Existing resource flow
checks must use exact pure signatures as external scalar edges; a pure call
cannot mint/consume owners or silently be modeled as a fabricated constant
body. Resource-only structural work bounds do not establish total mixed
execution cost. Reconstruction is source binding, not proof admission.

## Acceptance gates, in dependency order

| Gate | Current evidence and remaining boundary | Required evidence |
| --- | --- | --- |
| C1. Canonical mixed source/entry/call graph | **Locally accepted** `dea0f196` (70 targeted checks) | One retained source, declaration and call identity, real resource-to-ordinary-helper call, exact typed structural owner/cleanup checks; old profiles unchanged; no public/native route. |
| C2. Mixed proof and semantic interpreter | **Locally accepted, bounded closed entry:** `7eec4dfc` ordinary proof; `68c3e99d` finite resource histories; `48858901` nested transfer/borrow and multiple ordinary calls. Typed sequence composition (`c2d89536`) adds finite proof/reference histories for typed owners, scoped loans and immediate UTF-8 conversion with ordinary calls. Not universal resource SMT, native typed composition or arbitrary mixed execution. | Admit ordinary helper via existing verifier, interpret actual pure MIR at exact dynamic arguments; independently check resource capacities/ownership/denial/contracts/return and complete call trace. False contract and changed source/target denied, no fake postcondition assumptions. |
| C3. Mixed native execution | **Fixed native observations accepted:** single frame and nested owner calls with ordinary helpers; model checked all three and seven complete/short histories respectively against their retained originals (`8ea2f1a3`, `fa31dec6`, `bd40fe1f`). Each fixed normal Linux execution returned 73. Physical runs do not establish all allocation outcomes; general native typed ownership and public admission remain pending. | Exact pure/helper object ABI, independently decoded call+return, same retained ELF/typed owner effect trace and complete finite histories; only fixed source normal Linux tests after gate. Keep general publication separately gated. |
| C4. Runtime source input/output | **Fixed native observation accepted:** exact bounded path-pair argv capture, 22 modeled schedules (including interruption, partial output and cleanup), six real file compiler cases on the same retained ELF (`3d05805e`). Four create-new outputs, malformed input status 2 with no file, existing output status 135 with unchanged sentinel. Closed private paths and bounded bytes only; no general file API or physical kernel transfer-trace claim. | Typed read and create-new output capabilities with bounded runtime path/bytes, partial read/write, EOF, no-progress and errors; explicit cleanup, no callbacks on failed acquisition. Source-independent executable and model/actual observations. |
| C5. AST, identifiers, symbol table and errors | **Source/model accepted:** bounded nominal Copy AST arena, tokenizer, symbol resolution, typed diagnostics, tested actual Rable modules in `c1af72fd`. General identifiers/heap AST outside this subset. | Runtime input, bounded typed record nodes/IDs, lex/parse/type/resolve exact malformed/duplicate/unknown diagnostics. No recursive owner requirement for first bounded arena; checked capacities and source spans. |
| C6. Mini compiler implemented in Rable | **Fixed native file compiler accepted:** one retained executable processes six distinct runtime source files using actual Rable lexer/AST/bytecode/ELF generation; exact four successful outputs and two error/no-clobber outcomes matched the verified project, machine model and independent oracle (`3d05805e`). No C/Python source parser or result substitution. Tiny bounded language and private fixture only; not a public Rable compiler or general bootstrap. | Tokenize, parse, build AST/symbol table, typecheck a documented subset, generate actual bytecode/output in Rable; one compiler binary handles distinct runtime sources without rebuilding or a host parser. Independent oracle and typed errors. |
| C7. Own native backend for the mini language | **Fixed native generated-target observations accepted:** original Rable-written narrow x86-64 ELF emitter; all four successful targets produced by the same real compiler batch were decoded exactly then executed in Linux (`3d05805e`, exit bytes 42, 42, 42, 255; modeled full exit words 42, 42, 42, u64::MAX). Distinct equal-result programs retain distinct instructions; output stage does not invoke Cranelift. Existing stage0 still uses Cranelift and fixed private runtime/object-link infrastructure. This is not Rable's general native backend or self-hosting. | Explicit narrow instruction/relocation/ELF layout in Rable; exact independent decoded object and code model, no dependence on Cranelift for this output stage; reject unsupported language rather than delegate to Rust/Cranelift. |
| C8. Bootstrap subset self-reproduction | Pending | Define a Rable subset sufficient to implement lexer/parser/resolution/typed MIR/own backend; stage0 existing compiler builds stage1, stage1 compiles the same actual source to stage2, independent semantic corpus and reproducible equivalent bytes under pinned environment. |
| C9. Broader self-hosting | Pending | Grow subset towards all required compiler functionality, generic/owning data, real files, module resolution, verified effect/ABI boundaries, independent proof-checker strategy. Self-hosting does not automatically prove compiler correctness. |

## First concrete end-to-end program

Do not start by porting the whole Rust compiler. A small real compiler should
accept distinct runtime source strings/files (not source passed to its own
build-time code generator), parse a documented tiny grammar, own its nodes and
symbol table, discriminate malformed input/duplicate or unknown identifiers
and unsupported operations, and emit deterministic executable bytecode or
output bytes. Then grow that output into an actual small ELF with a separately
modeled own backend. The first release-quality gate requires:

1. Same exact compiler binary on valid and invalid sources, varied symbol names,
   constants and operations; no precomputed host AST or canned output.
2. Typed AST nodes and name resolution bound to source byte spans. Explicit
   finite limits, no out-of-range ID or uninitialized node; allocation failure
   and malformed input are defined errors.
3. Independent semantic oracle for the mini language, comparing source/AST
   meaning to its generated code; false source/compiler contracts fail closed.
4. Exact output bytes and no-clobber creation, complete read/write and cleanup
   modeled independently; controlled native observation only for fixed sources.
5. A separately built executable whose behavior agrees with the mini source,
   not a Python/C adapter or externally delegated compiler. Keep raw target
   instructions distinct from arbitrary host execution authority.

The first mixed call fixture deliberately uses ordinary multiplication behind a
resource-owned Vec entry, even though multiplication is outside the resource
arithmetic subset. It must route `score(count)` to exactly the ordinary verified
helper and preserve ownership of the live vector until explicit drop. Normal
return 73, allocation-denial return 0. The ordinary helper is independently
proved and interpreted at dynamic typed values with exact consumed fuel and
full-width return. The finite resource proof covers the complete binary
allocation tree, including exact shorter histories; a nested source returns
the same owner between functions, retains a peer and borrows the return.
The fixed single-frame and nested mixed ELFs are independently decoded against
all three and seven allocation histories respectively. One normal controlled
Linux execution of each returns 73. The nested physical status does not
distinguish the final grow outcome. The typed sequence proof/reference gate
is separate and does not confer native typed ownership or general admission.
The original mini compiler's fixed private end-to-end file checkpoint
(`3d05805e`) now has actual Linux evidence in addition to the earlier
nine-case machine-model fixture. A single retained compiler accepted six
runtime source files via private argv, performed its own tiny-language
compilation, created four exact output ELF files without clobbering, then
rejected unknown name (2) and preexisting output (135). No output file exists
for the malformed input; the existing sentinel retains its original inode
and bytes. The original four successful output inodes were retained, compared
against the exact model and independent source-specific oracle, then executed
once each under the separate bounded gate: low Linux exits 42, 42, 42, 255,
empty stdout/stderr. Their full modeled exit words are 42, 42, 42, u64::MAX.
The physical test never retries or widens admission, and does not measure
all kernel I/O schedules. This is fixed native evidence, not proof of every
source, arbitrary files, a general O0 backend for Rable or self-hosting.

## Parallel ownership during this cycle

- Canonical source/entry, call graph and integration/CI: central track.
- Resource-side mixed CFG and owner flow: resource track.
- Ordinary helper ABI and native gate: code-generation track.
- Runtime byte/file capability and precise errors: I/O track.
- Typed runtime AST and symbols: AST track.
- Mini-language parser/compiler and independent expected semantics: application
  track.

Merge only tested exact changes; preserve source/proof/decoded/native evidence
separately. Tests and independent model observations are evidence, not features
by themselves. No profile widening or official release before explicitly
meeting its functional gate.
