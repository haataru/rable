# Bounded report write model

`BoundedReportWrite.lean` defines an independent transition relation over
immutable finite byte lists and completed abstract write replies. The
ordinary output report is the active prefix of a proven `LineReport` from
`rable/library/temperature_line_presentation.rb`, not its zero-padded storage.
The report has nonzero length at most 16 and exactly one terminating LF. The
mathematical model itself works for arbitrary finite byte lists; the Rust
reference rejects target lengths greater than 16.

At each nonterminal step the requested bytes are exactly the remaining
suffix. A positive count is valid only between one and the requested length
inclusive. The accepted bytes are exactly that prefix of the suffix. A zero
progress reply or error completes a failed attempt without delivering bytes;
there are no retries. A complete report consumes no further replies. An empty
target is already complete. The model never treats absent replies as success
or host errors, and a malformed positive count has no legal step.

The 17 checked theorems establish:

- exact split of the original report into delivered and remaining bytes;
- delivered bytes equal the concatenation of the exact accepted trace chunks;
- every accepted step preserves this invariant, including zero/error;
- a positive reply strictly decreases the remaining length;
- the number of completed attempts never exceeds the report length, including
  a final failed attempt, hence at most 16 in the intended profile;
- completion iff the entire report was delivered; failure retains a proper
  prefix, never fabricating completion;
- terminal states accept no new replies;
- the finite runner preserves invariants and its unused replies are an exact
  suffix of the supplied schedule, with the exact consumed-response count.

Run `bash check-bounded-report-write.sh` here with pinned Lean 4.19.0. The
checker treats warnings as errors, checks the theorem report count and admits
only Lean's standard `propext`, `Classical.choice` and `Quot.sound` axioms.

The separate executable pure reference in
`rable/compiler/rable-semantics/src/bounded_report_write.rs` exposes
`observe(target, replies)` with an explicit completion classification:
`Complete`, `ZeroProgress`, `WriteError`, `Incomplete` or `Malformed`. The
trace distinguishes attempted zero/error from no attempt. Missing replies
leave the prefix intact; a malformed reply remains in the unused suffix and
is not counted as a valid completed operation. Empty target succeeds without
any attempted write. It records exact requested and accepted byte slices,
bytes delivered, offset, response and unused schedule. Its focused tests
cover all 65,535 positive partitions across lengths one through 16, every
failure/missing/invalid offset, empty/overlong targets, and literal reports
for the mathematical status protocol. A test of known report failure prefixes
also checks that the terminating LF was not delivered prematurely.

This is an abstract relation and separate finite reference implementation,
not a machine-code refinement theorem. The caller must independently bind
its target to the exact verified ordinary presentation (including packed
words, length and classification). No native output support, syscall,
compiler admission, buffering, scheduling, external observation of bytes or
claim of host write termination is introduced by this model.
