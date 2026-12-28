# Private fixed Copy aggregate plan

The new `copy_lower::plan_copy(&VerifiedProgram)` is source-only. It requires
one original closed total verified scalar-result `main`, at least one fixed
Copy aggregate local, acyclic live CFG, and bounded nominal layout from the
existing `CopyShape`/`CopyFrame`. Existing ordinary scalar and direct/width
routes still have their original admission rules. No native image is accepted
by this work.

Every typed assignment uses a completed disjoint RHS staging bank before
committing any destination lane. Locals occupy exact canonical full-word
layouts. Each `Region` retains original local ID, field/element projection
path, exact nominal shape and logical first word. The frame rebind checks the
projection again, not just matching scalar widths. The staging bank occupies
scratch `[0, stage_words)` and scalar evaluation temporaries occupy
`[stage_words, stage_words + scalar_words)`; source locals are separate.
Record and array constructors supply every leaf exactly once in original MIR
constructor order. Source evaluation materialization precedes these pure
constructor values. There is no padding, byte-packed Copy layout or initial
zero fill that could conceal a missing initializer. Empty arrays retain
nominal/root initialization identity, with no lane access.

Direct owned local/path projections and fixed literal i64/u64 indices are
admitted solely with exact source types; indices must be in range and retain
the immediately adjacent proved original Bounds predicate (`0 <= index < len`,
in the original typed MIR spelling). Dynamic indices and indirect addresses,
heap, references, sums, and aggregate calls/results are separate future
work. Scalar arithmetic over already materialized scalar values calls the
same existing expression planner and retains qualified exact source checks;
there is no substitute runtime arithmetic or weaker proof. Scalar conditions
and return values are staged in one lane. All live block source check IDs and
kinds, statement identity, and branch destinations rebind to original proof.
Proof-dead blocks emit only a future trap, no fabricated live check evidence.

Definite initialization is whole-root and conservative: every read, including
zero-sized source values and fixed length reads, needs an initialized root;
partial writes need an existing initialized root. Intersection of live DAG
predecessors preserves this property, and every stage has exact lane coverage.
The plan is private and not an execution/audit claim. Independent future
machine validation must compare complete canonical return words and source
copy/path observations, not merely a low-byte exit status.
