# Own O0 selected object route parity

Status: source-only architecture/compatibility cohort based on integrated
`642dfa5d`. No new production/public/default route, publication, linker,
generated process, Cranelift code generation or external source is part of
this candidate. Existing accepted private object emitters remain unchanged.

## Exact existing external interfaces

`emit_freestanding_object(&VerifiedProgram, entry, output)` selects via
`rable_mir::freestanding_entry` and emits an ELF64 x86-64 ET_REL with sole
strong text export `rable_entry`. The signature is parameterless with result
integer (all eight widths), Bool or Unit. The full canonical RAX result is
returned, not projected to a Linux exit byte. The original source requires
explicit verified+total and no nonliteral precondition. No runtime, process
startup, external pointers or executable loader are produced by this API.

`build_scalar_object(&VerifiedProgram, entry, output)` selects via
`rable_mir::freestanding_scalar_entry`. Zero through eight immutable external
integer/Bool arguments, all transported as canonical u64 System V words. The
first six are registers; seven/eight are incoming stack words. Successful
return is RAX status0, RDX canonical full result (zero for Unit); invalid
encoding is status1/value0 without executing the selected body. Sole export
`rable_entry_scalar`, no imports/runtime/startup. The checked wrapper is a
new private ABI adapter, not a renaming or reinterpretation of rable_entry.

Both existing routes share `graph_for_entry` over the original entire MIR,
including unique names, nominal/ref validation, original selected source ID,
acyclic call graph, internal signature/argument checks and original
proved-check/unreachable evidence. The checked route permits the selected
body to remain a normal callable private helper. Emitted closure is reachable
from the selected entry; unrelated declarations are not exported. The old
backend still validates the entire graph, including unreachable declarations.
Internal helpers may have aggregate Copy arguments/results, references, slices,
ranked loops, signed widths and more external-independent functionality than
the fixed scalar ABI. Do not equate selected external signature acceptance
with the narrower own body route.

Both original APIs are not Linux-host gated; they emit x86-64 target objects
as bytes. The current own experimental feature is Linux x86-64 gated. Final
parity must retain existing cross-host target object availability or state a
separate explicit product decision, not silently rely on native Linux tests.

## Capability matrix (bounded current evidence, not full parity)

| Requirement | Existing private own O0 | Remaining |
| --- | --- | --- |
| Original selected entry identity, no synthetic main | `freestanding_object::{Candidate,DirectCandidate}`, `scalar_wide_object::Candidate` | Bind exact proof instance in any feature-facing immutable wrapper, preserve source names/IDs across entire graph and unselected declarations. |
| Closed one-word no-args export | u64/Bool noncalling subsets accepted | Other integer widths, Unit, ranked flow, ordinary Copy/borrow/slice body support. Do not substitute checked object export. |
| Closed direct call closure | u64/Bool, limited original eligible call graph | General width direct selected, all old allowable helpers and body topology, disconnected original declarations, stack/aggregate ABI. |
| Checked external boundary | All eight widths/Bool, 0..8 raw positions, actual guard decode, full pair, selected noncalling body | Unit result, arbitrary admitted internal calls incl selected-body reuse, ranked loops, Copy/slices/refs, total-only internal source helpers. |
| Checked raw transport | Canonical extension/Bool checks, late stack validation and invalid status1/value0 | General correspondence proof by exact decoded wrapper structure and separate original body theorem/validated semantics for arbitrary future caller words, not just finite model examples. |
| ELF64 ET_REL | Own writer + independent actual reader, exact closed partition and one export, no imports, no relocs for whole-section resolved local calls | Expand selected call object catalog beyond currently imposed source-ID/function budgets without silently changing old accepted language. Ensure all new actual body relocations or pre-resolved rel32 ranges bind to original source function identity, never mutable address metadata. |
| External ABI | Own leaf/selected call modeled canonical values; existing old hosted tests cover repeated calls/callee-saved/stack canaries | Need independent own selected full System V model including callee-saved preservation, exact stack restoration and alignment for all body variants; fixed controlled Linux caller regression, original bare-metal guest separately. Neither may publish or execute by default. |
| Metadata | Existing own canonical ET_REL parser, new compatibility test cross-checks actual output with existing legacy serialized-artifact validator | Remove `cranelift_object::object` reader reexport dependency (direct read-only object crate or own strict independent reader). No codegen fallback. |
| Publication | Existing validated output no-clobber `freestanding::publish` | Keep producer independent of path. After parity passes, use unchanged atomic no-clobber policy (same parent, error/distinct existing artifact preserved); no temp files left, no implicit alternate backend. |

## Proposed non-default integration stages

1. Keep the current experimental executable ABI separate. Add a private
   normal-library selected-object producer module only after required pure
   selected lowering and independent decoder are made buildable without
   cfg(test). Its input is the verified proof instance, selected identifier,
   and *explicit* closed vs checked route; no raw code/entry offsets,
   artifact metadata, external symbols or test words are supplied for
   admission. Test-only sample invocations never conflict with actual
   production artifact authority.
2. Closed object's no-args execution can be observed deterministically on
   exact original object text in the independent model. Keep the resulting
   artifact + exact original selected identity + actual function range and
   call-edge evidence + full return together. Until width/Unit/closure/body
   parity, this remains a limited internal slice, not a replacement of
   `emit_freestanding_object` as a whole. Generalize via the existing ordinary
   width/direct/Copy/loop plans rather than dispatching from failed lowerings.
3. For checked scalar external transport, normalize the original selected
   body to a source-ID-bound internal ABI entry, and construct one dedicated
   wrapper with exact ordered formals; its original arguments go to internal
   packed/word ABI as required. Source proof is the body semantics authority;
   wrapper guards are separately decoded/validated for completeness (every
   invalid position guards before body CALL; canonical values preserve full
   words incl stack). Preserve source ABI Unit separately from integer zero
   in the contract even though its wire is zero. Expand `scalar_wide_object`
   to allow the whole verified rooted body closure; do not generate fake MIR
   entry nor ignore original helper calls, preconditions or unreachable
   declarations. The current reserved wrapper ID must not collide with any
   admitted source function; introduce explicit identity kind before growing
   the source-ID domain rather than reusing a source ordinal.
4. Selected closure's own emitted data and local relocation records must keep
   original symbol/function/ABI identities. For exact closed ET_REL, direct
   local relative calls within a single `.text` remain resolved and invariant
   under relocation of the whole text section. If future sections/relocations
   are used, require exact typed maps and reject unknown imports or target
   ranges. Keep sole strong, defined, text export, no weak/dynamic symbols,
   undefined external names, runtime dependencies, executable stack or
   startup. Old serialized reader is a temporary independent compatibility
   oracle only; replace the Cranelift reexport with the separate read-only
   reader migration.
5. Only when ordinary checked and closed object scopes reach all current
   positive and negative public fixtures, consider an explicitly selected
   production library artifact API. Its returned object is not a process;
   checked sample observation cannot alone certify every external caller.
   Add actual hosted caller/full register+stack sentinel model regressions,
   repeated calls, checked malformed position (register and stack), exact
   Unit result and all widths, original selected name and graph diagnostics,
   plus publication/no-clobber separately. No call to the old compiler in an
   own route. Old `emit_freestanding_object`/`build_scalar_object` remain
   unchanged until full parity and cutover review.

## Transitional test cohort

`o0::object_route_parity` checks existing real own ET_REL bytes against the
original entry selection and the unchanged legacy serialized metadata reader
(no legacy codegen). Closed selected result 298 (distinct full vs exit byte),
closed direct actual call depth, wrong export/ABI incompatibility; checked
mixed eight word ingress/late invalid register and stack positions, exact full
status/result against independent source plus decoded actual byte model,
wrong source/function and arity; explicit still-open Unit, closed signed and
checked internal-call examples distinguish policy-admitted yet unsupported
own bodies from a true original policy rejection. These are bounded regression
examples and a coverage ledger, not proof of arbitrary external input behavior
or a public API switch. No files/linking/host process. The known-gap tests must
be replaced by positive actual model/ABI checks when the respective gap is
closed (not loosened or hidden to make CI green).

## Non-default selected-object library slice (candidate)

The `own-o0-experimental` feature now has a separate explicit
`compile_experimental_own_o0_object(proof, route, entry, modeled_words)`
source candidate. Only already accepted ClosedScalar, ClosedScalarDirect,
and CheckedScalar selected-body subsets are exposed. The artifact owns
immutable ET_REL bytes, borrows the exact original verification instance,
retains the selected source ID/name, route and exact modeled words and full
observation. It does not expose the data-only model caller ELF, publish,
link externally or execute a process. For checked raw words, a modeled
invalid encoding returns a status1/value0 observation; it cannot rebind the
same artifact to different sample words even when object bytes are identical.
This is a finite model observation, not universal external ABI proof or
permission to publish. The old public object emission functions and default
Cranelift producer are unchanged. Only the exact existing object emission,
reader/validator and selected direct/width body dependencies move into the
normal feature; typed/effect relocation adapters and fixed physical fixtures
remain test-only. Normal-library feature integration targets exercise original
proof identity, selected name, full 298 return, direct source calls, checked
mixed eight-word transport including stack invalid rejection, negative signed
full word and unsupported route. Both normal feature and default strict
checks must pass before any integration; this source candidate has not yet
been built. Cross-host output scope, Unit/internal calls and other parity gaps
above remain open.

## Selected rooted wide direct object candidate

The source-only independent selected-root route is distinct from ordinary
`main` and the checked scalar companion. It uses the original selected
parameterless freestanding policy, bounded reachable scalar graph (2..16
source functions, at most six internal words), original source IDs and the
same own wide body/relocation emitter. It independently derives the stored
source closure before comparing actual ELF symbol/function partition,
actual decoded argument stages, CALLs, full return/destination writes and
original source trace. The selected model accepts an explicit canonical
bounded sparse original-ID set from that independent source witness; the
old contiguous ordinary and narrow call observers are unchanged. The actual
linked local relative calls remain within one .text, so no external linker
or runtime is required for the ET_REL object. Original selected entry and
unrelated scalar declarations remain in the proof, with only the exact
rooted closure emitted. The interpreter still requires all original functions
in its bounded scalar trace profile; unsupported unrelated aggregates, Unit,
>6 internal words, recursion and ranked/aggregate bodies fail closed rather
than using a fallback. Model tests cover sparse original IDs with repeated
nested calls across all eight widths and Bool, signed division guard and
actual metadata/byte tamper, exact opt-in sparse identity tests against the
old model; no host or public/default switch. Candidate source uncompiled.

## Explicit experimental selected direct transport routes

The accepted private selected direct models `3c3fa0e3`, `69a237c9` and
`c3303f2d` separately cover six, eight and thirty-two internal scalar words.
This source candidate exposes exactly those original model-bound routes via
`OwnO0ObjectRoute::{ClosedWideDirect, ClosedWideDirectStack8,
ClosedWideDirectStack32}` under the existing non-default feature. No new
external argument or checked-wrapper ABI is introduced: the selected original
non-main root remains parameterless; all helpers have scalar-only canonical
word signatures, original verified+total source and unchanged bounded acyclic
closure. Every route independently models actual extracted original object
text and compares the complete call/argument/full result/write chronology.

Route identity is derived from the retained exact transport candidate, not
inferred from a fallback or selected by the first successful compiler. A
request rejected by the narrower route is returned as an error rather than
retried using a wider transport. Original proof-instance identity, selected
source ID/name and empty external word sample remain mandatory. The default
six-word ordinary wide direct producer, legacy scalar direct and checked
external object producer retain their existing restrictions. The narrow
positive stack-load encoder is accessible only for exact original formal
positions in the opt-in selected transport. Aggregate, borrow, ranked-loop
and Unit body parity, arbitrary external callers and all production/default
object routes remain open. No files/linker/host or generated execution. New
normal feature integration checks are source-only until the guard passes.
## Selected no-argument wide and empty Unit candidate

The separate source-only `freestanding_width_unit_object` cohort extends the
closed (not checked) ET_REL object body to all eight scalar widths plus Bool,
using the existing original selected-width body lowering and exact actual
body/guard reader. No checked `rable_entry_scalar` wrapper is substituted for
`rable_entry`. Unit is modeled as its own original source `Ty::Unit` and
`ExprKind::Unit` complete return, not synthetic numeric MIR. The first Unit
subset requires a parameterless one-block empty body with no locals,
statements, calls, loops or extra CFG; its canonical full RAX zero is checked
against an independent actual instruction grammar and original source Unit
execution. Nonempty Unit and checked Unit remain explicit gaps.
The explicit normal-library feature exposes these two distinct closed
routes as ClosedWidth and ClosedEmptyUnit. Neither route changes the
legacy publishing API, permits execution, retries other routes or implies
general body parity. The combined source candidate must pass the guard.
