# Private O0 width loop CFG parity

This source-only checkpoint does not change the acyclic width route, direct
call route, existing public backend, or ELF admission. The first loop plan
uses exactly the previously verified closed parameterless ordinary scalar
main and its typed width operations. Cyclic direct calls, helper functions,
effects and aggregate storage remain outside this checkpoint.

## What qualifies a cycle

The width expression/check planner is reused with exact immutable source
binding. Its public-within-O0 acyclic plan still performs the original
acyclic definite-initialization policy. The separate loop planner consumes
only a typed source draft and applies all of its own CFG obligations before
returning a loop plan. No emitter may consume an unvalidated draft.

Reconstruct the live CFG, excluding only blocks proven unreachable by the
exact original VerifiedProgram. Such a source block remains a trap and no
machine behavior is claimed for its body or checks. Reject invalid targets,
missing entry, incoming entry edges and disconnected non-dead blocks.

Compute actual graph dominators by predecessor-intersection fixed point.
An edge returning to a dominating block is a natural backedge. Remove only
those edges for the structural reducibility check: if the remaining graph
is cyclic, reject it. This excludes irreducible control-flow and side-entry
cycles rather than accepting arbitrary cycles on the strength of the
function's total flag.

Every live natural backedge must target its exact original ranked header:
an integer mathematical decreases expression and nonempty Boolean
invariants. Rable's existing total verifier proves invariant initialization
and preservation and a strictly decreasing nonnegative rank at actual
backedge states. Retain the original header ID, original invariant and
measure references and all source predecessor IDs. Do not invent a
machine-word variant, emit ghost expressions, or replace a missing
ranking with an estimated iteration count. This is a conservative subset
of the existing verifier: some otherwise verified shapes may fail closed.

A reversed range or zero-iteration loop may have a proof-dead header or
no actual returning edge. Retain that source ranking metadata, explicitly
mark the dead header, and do not claim proof or execution of the removed
body. Every remaining live cycle still requires a ranked natural
backedge. Signed range-loop mathematical differences are not truncated
to the induction type for the purpose of the proof.

## Definite initialization on the actual CFG

Acyclic single-pass initialization is insufficient for loops. For each
live block compute its generated source local definitions from the exact
typed action plan. Keep source local roles separate from expression
scratch words. Initialize the parameterless root entry to the empty set
and other live states to TOP (all local roles). The must-transfer is

    IN[b]  = intersect(OUT[p] for every live predecessor p)
    OUT[b] = IN[b] union GEN[b]

Include backedges in the intersection. Starting TOP elsewhere and
monotonically shrinking both IN and OUT reaches the greatest fixed point;
it never treats a value first produced in a loop body as initialized at
the first header or after a zero-iteration exit. The worklist and domain
have hard function-size-derived limits. An exhausted bound is
inconclusive, not proof.

Once stable, replay the typed action role checks once in every live
block, starting from that block's converged IN set. Every local read must
be initialized and exact type; expression scratch must be written before
read within that expression. Verify the block's resulting source-local
set is exactly OUT. Branch conditions and return values keep their
checked types and cannot write a source local. Only actual assignments
generate definitions. Original numbered check and precise adjacent
predicate binding for checked arithmetic, casts, division/remainder and
shifts remains required exactly as in acyclic width planning.

## Emission and independent acceptance, later

A future isolated loop emitter can reuse the existing width action
instructions and assembler's exact local labels and signed rel32 jump
checks. There is no unrolling, precomputed loop answer, guessed branch,
or omitted checked operation. The original source CFG edges and
layout-independent return block determine the emitted instructions.
The usual exact proof-dead trap policy remains. No width/direct gate
may be widened by this source-only plan or by the presence of a backward
assembler branch.

For a separate model gate, compare the actual same emitted image against
the retained ordinary MIR interpreter using their existing fixed fuel and
memory budgets. Totality establishes termination under the proved
assumptions, not a practical execution-time or instruction-count bound.
No new limits follow from a mathematical decreases proof. A bounded
interpreter or x86 step-limit result is an incomplete observation and
must refuse admission. Do not rerun with relaxed budgets to manufacture a
match. Keep full canonical scalar return word comparison, actual stack
and memory frame bounds, no host execution, and no fallback.

Initially exercise ordinary while with a proved invariant and decreases,
signed and unsigned for induction, crossing zero, empty/reversed ranges,
continue/break and a nested natural loop with separate ranking header.
Negative source or metadata tests include invalid ranking, missing
cutpoint, irreducible graph, hidden invalid operation, dead-block
misclassification and an uninitialized first-iteration read. A mathematically
total long loop must remain independently inconclusive under insufficient
execution fuel; this is not a failure of its source proof.

Direct-call loops and any wider resource/effect control flow are separate
future composition gates. Do not wire this into the accepted acyclic
direct route until its independent per-activation call observer and a
separate loop gate cover both together.

## Private text emission follow-up

`emit_loop_width(&VerifiedProgram)` obtains the ranked plan internally and
passes its immutable scalar plan to the same private emitter implementation as
`emit_width`; the old entry still uses `plan_width` and rejects live cycles.
Every original live `Goto`/`Branch` has an edge witness at the actual E9 or
0F85 instruction offset, with original source block IDs and branch outcome.
These include edges to proof-dead blocks (which retain the exact UD2 trap),
not synthetic prologue jumps or machine arithmetic guard traps. A source
backedge is identified by the original dominance graph and proof cutpoint,
not by the sign of a machine displacement. The source ranking header retains
its identity and exact predecessor list, even when it has no live backedge.

This produces raw text and metadata only: it is not an executable admission.
The independent observer must reconstruct the source CFG and rank inventory,
validate that machine edge targets match exact original labels, and compare
bounded original MIR execution with the same candidate machine image. It must
reject source or machine fuel exhaustion without extending either budget or
claiming a numeric bound from ranking. No public backend or default changes.
