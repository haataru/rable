# Private own O0 FileFold conditional closure observation

Status: design, not machine admission. Source authority is the existing
`VerifiedFileFold` or `VerifiedFileFoldReport`, including the exact projected
ordinary callback programs, not a general `VerifiedProgram`. The first
emitter covers the original two-word state (register-only) and separate
three-word report result. Wider stored stack argument layouts remain a
different capability; do not broaden them here.

## Two independent observations on one linked image

The current fixed-file observer in `x86-model/src/file_fold.rs` already knows
much more than a generic function runner: acquisition and descriptor/owner
cleanup before callbacks, actual original read offsets and packed chunk
arguments, root call sites, alternating state buffers, fresh byte coverage,
status, bounded formatter, and exact one-byte write replies. The existing
`model_closed_file_fold_elf` and `model_closed_file_fold_report_elf` remain
unchanged. In particular these are not generic file policy or new syscall
permissions. They do not currently authenticate every internal ordinary
callback, each assignment or loop edge.

Add a distinct opt-in adjunct to that **same** CPU run:

- `OwnFoldCopyWatch` contains the original `file_fold::Watch`, and an
  independent `ConditionalClosureWatch` for the newly emitted callback ranges.
  Use a separate variant of `CallWatch` with the same original policy and
  decoder. The old variants and default constructors retain precisely their
  old behavior. No effect syscall is allowed by the adjunct.
- For each actual instruction, run both prechecks; begin the original
  `file_fold_window`; execute exactly once; run its original access
  observation; observe the closure instruction's before/after state and
  actual PC; call both entered hooks. At exit run both original and adjunct
  finish checks. Capture the adjunct result separately. Do not double-step
  the CPU or invent events for requests in metadata.
- Original watcher/root caller contracts are conjunctive, not replaceable by
  the inner observer. If acquisition fails, the original watcher still
  determines the terminal; the adjunct must have witnessed precisely zero
  root/inner activations or closure instructions. Formatter and writer
  remain separate roles and are never entered on earlier failures.
- Exact same linked bytes and root/import symbol identities; no other raw
  companion or alternate backend fallback. No host execution in this gate.

## Independent expected source activity

Before the CPU gate, build the expected source activities for that exact
policy using the existing `proof.interpret` and its original abstract file
acquisition/reference transport and application transition. Keep the existing
`compare_fold_trace` and report write/terminal checks, including intended
incomplete read/write schedule exhaustion diagnostics. Neither a predicted
exit nor root-only source state is sufficient for the new adjunct.

For an acquired snapshot, the reference supplies initial state, each 16-byte
chunk with actual `lo,hi,used`, before/after source state, final status, and
optional exact formatter result. Reconstruct the original parameter
`Value::Record` using the exact nominal type from the original scoped
signature and the reference field values (not observed CPU values). For
each root in order, independently invoke the existing source interpreter
trace on the original Program and original function name, with these exact
args. Verify its returned original typed value agrees with the reference
before any machine observation is used. Retain the original root identity as
`(namespace,source_index,old_observer_index)` (not a globally recycled
numeric ID across fold/formatter Programs).

The existing `machine/selected_copy_trace.rs` opt-in event stream already
evaluates original requires, invariants, ordinary calls, assignments,
postconditions, branches and full typed results. It allows visited loops but
does not check the mathematical ranking. Add a separate source-only rank
sidecar; keep that old Event type and execution behavior unchanged:

1. Build the original stored CFG directly from each original Function's
   terminators, not the lowering plan. Compute reachable-node dominators and
   the natural backedges. Check the same scoped proof's dead-block status
   before admitting any reachable observed edge (static edges from proven
   dead blocks are not runtime events). The independent inventory must agree
   exactly with the emitted original-block edges and certified ranked
   header/backedge inventory, never accept an extra cycle.
2. Use the actual trace's per-activation Enter/Block/Branch/Return events to
   track previous source block, actual chosen successor and full local values.
   Check source transition against its true original terminator even for
   Goto. Do not infer a jump from nearby addresses or static body order.
3. At each visited ranking header restore the independent source Frame from
   its recorded *typed* locals and exact initial formal values. Evaluate
   original decreases in Spec mode (mathematical BigInt, not finite word
   arithmetic). Recheck original invariants; record exact rank, prior header
   visit and the incoming source edge. A real natural backedge to that
   header must be strictly decreasing relative to the preceding live visit
   in that activation. Keep ranks per activation/header; do not compare a
   new entry from outside the natural loop with a prior unrelated loop
   execution. Negative or ill-sorted rank, absent original witness or
   inconsistent trace rejects the diagnostic. No fuel or runtime bound can
   be inferred merely from totality.
4. Existing 100,000 per-callback source/model fuel and bounded source trace
   are independent from 5,000,000 original file model fuel. Count all real
   root activations (at most one Init, ceil(snapshot/16) Step, one Finish,
   optional Formatter); reject absent/extra/unfinished activities. Do not
   silently truncate source/machine events, use any finite observation as an
   arbitrary-loop theorem, or manufacture a completed terminal on fuel
   exhaustion. Preserve the existing aggregate corpus budgets.

The rank sidecar should remain in the semantics crate and receive only
original MIR and typed reference input; logic/verification tokens remain in
codegen. Use exact source frame snapshots at each header as machine
checkpoints, so the mathematical rank only comes from source semantics and
the corresponding actual frame bytes, not a made-up register value.

## Typed closure catalog and linked-byte binding

Use the original scoped proof-owned source catalog plus
`fold_aggregate_emit::FrameEmission` metadata as a proposed map, not trusted
runtime facts. Rebind the original source scope, exact nominal shape,
parameter homes, stage/scratch roles, requires, checked MIR IDs, true source
call sites, original ranked CFG and original return sites. Under the scoped
proof re-derive layouts and all local identities independently. The
`file_fold_contract_emit::FoldContractEmission` identifies exact original
requires indices and canonical formal/lane/source-word guards, actual branch
offsets and failure targets. Hidden-result pointer ingress is an ABI role,
never a source integer argument.

The object serializer must preserve the original old observer names
`rable_fn_0/1/2` and `rable_format_fn_0` for selected roots, local helper
original numbering incl holes and separate namespaces. Verify each linked
function range, exact actual bytes outside original E8 relocation fields,
rel32 displacement/next-PC to its exact scoped local target, no extra
imports/exports or unrelated functions. Root/closure map is assembled from
exact retained object data and verified linked object, never accept a
caller-provided executable or a list of arbitrary executable ranges.

Decode every actual conditional callback range before running the adjunct:
- Verify exact prologue/epilogue geometry, local homes, hidden homes and
  total frame limits. Compare block boundaries and encoded branch targets
  against original source (not inferred from offset ordering). A checked
  original dead block may only be its declared trap. Every static E8 must
  be one original live ordinary call or the original root boundary, and
  must target the exact entry; no indirect calls or interior targets.
- Compare each original Check ID, requires failure, checked-op failure and
  bounds guard actual branch target with the shared declared trap. Compare
  full nominal stage geometry and complete original RHS/args/return
  capture extents, exact result continuation; no root stage can overwrite
  live peer locals before complete RHS capture.
- Original codegen carries separate `LoopEdge {from,to,offset,kind}` and
  original block-entry offsets. Decode branch instruction and its real
  target, bind both true and false edges, and reject any actual control
  transfer outside this catalog or its explicitly bounded internal
  checked/short-circuit expression ranges.

## Dynamic closure chronology (conjunctive)

The adjunct tracks each actual activation by unique monotone ID plus scoped
function identity, parent actual CALL/continuation, entry SP and saved RBP,
exact private frame range, immutable caller byte snapshot and hidden
destination. On the actual original caller's direct root E8, bind the
next expected root and full actual args to independent source. For each
closure E8, check actual SP alignment, actual argument registers (first
route <=6 words), hidden pointer only to the exact caller-provided fresh
result bank, and original call site/callee including nominal types.
After real transfer and frame setup consume the exact Enter/ordered
Requires and first Block, verify full formal homes and guard success.

At every actual checkpoint consume the *next* source event(s): complete
original typed LHS/RHS lanes before/after assignment, exact staged argument
lanes prior to materializing registers, actual scalar/hidden return value
and destination commit, full source locals at each original block entry,
actual branch predicate and successor PC. Count every decoded original
block entry and edge *including repeated ones*; no matching only when
convenient, skipping/duplicating an event, or treating a repeated machine
checkpoint PC as exhausted source events. On ranked real backedges match
source-side occurrence (activation,header,predecessor,rank evidence);
observe header locals exactly. No new generic loop observer fallback.

For every memory access inside closures require own private initialized
stack homes or exact explicitly permitted outgoing hidden writes. Limit
memory forms to already-supported canonical full-word stack operations,
explicit typed hidden pointer stores, and checked fixed-register
arithmetic. Each declared full-word store to source locals must happen at
the exact original ingress/assignment/call-return capture PC; reject
unlisted writes, wrong width or partial ordinary local writes. Hidden
result writes are the exact ascending one-per-lane stores to the fresh
callee's designated caller destination, compare each actual word and
all eight written bytes to the independent source aggregate return before
committing caller destination. Even a same-value duplicate write is invalid.
Track nonhidden inherited callers unchanged. At real RET compare saved
frame, return IP/SP and all preserved caller bytes except precisely the
designated returned lanes; scalar return full RAX, aggregate RAX zero
sentinel and complete ordered fresh hidden writes. Preserve original
file-scratch watcher for root state/report destinations. Root hidden buffer
belongs to existing caller scratch; inner hidden destination belongs to
exact parent frame. Retain frame/stack bounds and unchanged ordinary return
discipline. Data which merely happens to be present in scratch is not a
fresh result.

No closure instructions without active original root, no root reentry
during a nested call, no extra calls/returns or unexpected memory/syscall
or terminal. After root return require its entire expected source event
inventory consumed and actual returned value matching source/reference;
original caller watcher continues acquisition/application/report state
machine. At process exit all expected root activities consumed, zero live
callback frames, no pending check/edge/result, and old watcher must finish.

## Acceptance order

1. Independently validate the new source-rank sidecar for original
   Init/Step/Finish, add_word's real loops and separate formatter. Exercise
   lengths 1/7/8/9/15/16, high-bit words, zero/repeated states, each actual
   natural edge and loop termination. Reject malformed or detached proof
   at codegen boundary. Keep finite proof scope separate from old source
   trace.
2. Guarded raw-body diagnostics can test the actual decoder and frame
   chronology before linking (not a linked FileFold admission). Use actual
   root argument lanes and fresh result storage; never fake a root return or
   source call. Test wrong field path/ABI word, poisoned actual exercised
   guard, reversed destination lane, call displacement, backedge target,
   omitted/doubled hidden store and same-result mutation.
3. Exact whole retained ELF: existing original FileFold and FileFoldReport
   corpus, all original complete/transport/failure/scratch/incomplete
   schedules, including full 4096-byte input and repeated loops. Bind
   actual closure adjunct and original watcher in one run. Report actual
   observed source root/call/return/edge counts and hidden lanes/bytes, with
   exact original output/status and unchanged resource ledger. Reject each
   negative for the intended diagnosed cause rather than counting arbitrary
   machine failures. No altered fuel or removed old checks.
4. Native, public/default profile, wider stack-argument closure and any
   broader file scope are separate milestones. Do not run physical
   generated images or publish anything here.