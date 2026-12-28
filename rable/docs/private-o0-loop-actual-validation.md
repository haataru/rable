# Independent actual validation of private ranked-loop O0

Status: planned gate. The existing all-width model acceptance covers one
closed acyclic function. The separate ranked-flow plan and raw loop emission
(`LoopEmission` introduced in fc3e9384) are necessary source witnesses, not
machine correctness or termination certification. This gate keeps the same
finite scalar words, same fixed Linux ELF layout, no direct calls, no public
or default route, no generated host processes. It must not infer a native
step count from ranking.

## Exact original CFG and source ranking witness

Input: one sealed original `VerifiedProgram`, unique parameterless total
verified `main`, canonical scalar locals/result and literal-true entry
preconditions. Check against immutable `LoopEmission { width, edges,
headers }`, which carries exact raw body bytes, width guards/check sites,
source-order block offsets, proposed machine edge offsets and source ranked
header metadata. A sealed artifact owns the full proof, emission and exact
packaged ELF; no externally supplied executable, text or file path is
admitted. Re-lowering is a consistency check only; independent observation
must not use the assembler's expected instruction lists or the loop
planner's inferred CFG as its oracle.

Re-enumerate original MIR stored blocks and terminators with the original
block ID. Every original block is independently marked live or exactly
proof-excluded via `VerifiedProgram::block_unreachable`. For each live
`Goto(to)` expect one edge `{from,to,Jump}`. For each live
`Branch {then_block,else_block}` expect exactly two distinct typed edges
`BranchTrue` and `BranchFalse`, even if they name the same destination.
Return has no source edge; a proof-excluded source block must be precisely a
trap and may emit no outgoing edge. A live edge targeting an excluded block
is retained in the static catalog (not admitted dynamically). Refuse invalid
stored targets, call/effect, unsupported terminator, omitted/extra/duplicate
edge, contradictory proof and metadata, or unbounded catalog.

Build live reachability from `main` and predecessor/dominator sets directly
from those original edges, ignoring excluded destinations only for live
dominator analysis. Every live block must be reachable; no unrepresented
entry or irreducible component. A live backedge is a live edge `tail -> h`
whose target dominates its tail. Independently collect every original
`decreases` header and its exact original invariant/measure, dead flag and
sorted backedge source IDs. All actual live cyclic edges must have an exact
source-ranked header; removing the natural backedges must leave the live CFG
acyclic. Header entries are not inferred from negative machine displacement.
The original proof is the authority for ranking and invariant validity; a
header with no live backedges (zero iteration, terminating body, or a
reversed source range) must remain represented, not acquire a fictional
backedge. Compare exact sorted header/dead/backedge identity with emission
metadata; reject unranked, extra, duplicate, or changed headers. Ranking is
not a numeric limit, a runtime guard or a replacement for bounded actual
observation.

## Independent machine edge catalog

Reuse the independent static width guard observation, canonical ELF/startup
header check and source-derived original check/guard metadata. Do not relax
acyclic `emit_width` admission or default `model_linux_elf`. The new loop
validator may use the common width guard projection because its source guard
semantics are unchanged, but only after its own ranked-source/edge check.

In the x86-model private opt-in module, independently decode every raw
function byte using the existing instruction decoder. The machine offset
convention is body-relative (ELF offset 193). Authenticate block starts as
unique exact decoded instruction starts in increasing original source
order, with proof-excluded blocks exactly `UD2` and a separate shared guard
trap if required. The exact startup and prologue entry E9 must target the
original entry block. For each expected source edge, the metadata's offset
must be a decoded instruction inside the original caller block range; the
machine opcode and decoded relative target must independently agree:

- `Jump`: E9 to the destination block start, at the end of its block.
- `BranchTrue`: 0F85 to the true block, after exact Boolean test in the
  source block tail. A non-taken branch must fall through to the adjacent
  `BranchFalse` E9, not arbitrary instructions or a different block.
- `BranchFalse`: E9 to the false block, immediately following the true
  branch, ending the source block. Both metadata identities remain even
  when the destinations are equal.

All encoded branches must belong either to the exact source edge inventory,
synthetic prologue entry, an independently authenticated width guard jump
or the exact signed-division guard-local skip. No hidden extra branch,
fallthrough between source blocks, target into an instruction/guard middle,
return to a different function, direct/indirect call, or extra syscall.
Only the existing exact startup exit is allowed. All source edge offsets
must be unique and bijective, all decoded offsets become data evidence,
not untrusted annotations. Static checks inspect non-taken and dead-target
edges regardless of final return.

## Actual semantic and x86 source-block trace

The existing ordinary MIR interpreter tracks `pc` and exact `Terminator`
choices in the source-root invocation. Add an opt-in bounded loop trace
hook, retaining original untraced APIs/fuel and proof/effect behavior.
Trace the root entry, each actual source block entry and one edge per
executed Goto or Branch (including chosen true/false identity, even with
equal destinations), and the terminal Return full typed value. Do not
record proof-excluded blocks or fabricate skipped loop iterations from the
ranking expression. Existing interpreter performs its real source checks
and invariant checks. A trap, failed check, unknown, or exhausted fuel/
trace quota is an unsuccessful/inconclusive observation, never admission.
Keep the exact ordinary final `execute` result as an independent cross-check.
Use a separate optional trace channel next to the existing direct-call trace;
no broad public interpreter change and no redefinition of source semantics.

The private x86 loop observer uses the existing `Cpu` on the same retained
bytes, with the original modeled startup stack state. No new instructions
or host syscalls, no runtime-generated input, no arbitrary memory or dynamic
stack. Observe actual current PC and the decoded instruction's resulting PC:

- Record source entry only after the actual startup/prologue jump arrives
  at the exact original block start.
- At an actual source edge instruction, require the active source block
  identity. Record the true edge only when the actual JNE is taken; for a
  non-taken JNE require the exact adjacent false E9 and record one false
  source transition only when that instruction executes. Require actual
  target PC equals the catalog destination, not a supplied expected result.
- Guard-local control flow remains inside its independently checked region;
  successful runs never execute a shared trap or a proof-excluded block.
  A frame escape, unexpected branch, wrong fallthrough/edge, missing Return,
  or noncanonical full scalar exit cannot be accepted.
- Track actual repeated block/edge sequence including natural backedges,
  continuation and breaks. Observe full returned scalar word at the real
  sole startup exit; compare canonical sign/zero extension and Bool with
  the independent original typed source result, not just Linux low byte.

Use a finite separately bounded MIR fuel and machine fuel (for example the
existing 100,000 per fixed experiment) and a bounded trace event count.
Instruction and source steps are different units. Only successful complete
observations compare; two exhausted runs do not constitute matching proof.
The actual source and machine edge traces must agree completely in order,
including repeated iterations and dynamic entry/exit. Validate actual full
word via existing independent `compare_model_return`, and compare the
ordinary source return and the separately decoded old Cranelift baseline
from a read-only private data file, never launched. Source-level ranking
remains a proof premise, not a claim that every loop can be observed within
this finite model budget.

Proposed private seam:

```
loop_validate::validate_emission(proof, held_elf_bytes, &LoopEmission)
    -> Result<ElfObservation, String>
```

Internally one checked observation contains exact decoded edge inventory,
actual ordered source-edge trace, executed steps, actual full return and
terminal block. The sealed LoopArtifact independently binds the original
source and same immutable raw/ELF bytes before and after the comparison.

## Fixed model-only acceptance and mutations

Use original proved loop fixture sources already admitted by the ranked
planner/emitter: increasing `while x<3` with full result `3`, signed i8
`for -2..2` with actual continue and break, reversed `for 2..-2` and `while
false` zero-iteration cases. Add separately proved bounded nested loops and
checked accumulation when available, plus a signed range traversing a high
bit result (exercises full canonical return). Use at least one source whose
result is constant despite real iterations: final-result-only validation
must not be able to skip that loop. Every successful case compares actual
edge chronology and old-baseline decoded full value.

Negative exact-source and binary/catalog clones: missing/changed original
ranked header or backedge ID, duplicate/omitted branch identity, target to a
wrong block with equal final result, branch into instruction/guard interior,
changed true/false opcode or swapped destinations, deleted backedge or
short-circuited loop while keeping the final return equal, jump into a
proof-dead block, malformed trap/guard region, invalid extent or extra
unbound branch. Additionally refuse unproved/unsupported loop source and
source or actual machine fuel exhaustion without claiming equivalence.
Reject source-only or assembler-only success as evidence of actual code.
After independent model tests, a separate explicit bounded fixed original
inode physical smoke may be considered later, under a separate approved
workflow. This document and model gate authorize no such launch.
