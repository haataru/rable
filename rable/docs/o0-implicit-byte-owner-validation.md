# Private own O0 implicit byte-owner validation boundary

The source authority is the existing `VerifiedByteBuffer` token for the closed
acyclic byte-buffer CFG. It is not a typed Vector/Text graph, hosted file proof,
stream-loop proof, or ordinary scalar proof. The previous source, proof,
reference, runtime, default and public compiler paths remain unchanged.

## Source and machine-envelope gates

- Recheck the existing buffer-only structural bounds, and the original proof's
  correlated normal-return/stdio observations against the unchanged exhaustive
  source reference at its existing 65,536 fuel budget.
- The caller has one source word per local and exactly three private scratch
  words. Logical empty owners are zero, never valid runtime handles. A fresh
  append target is published only after the actual append result is zero. Grow
  and append allow only their documented resource-denial statuses; a runtime
  failure cannot masquerade as an ordinary false result. Retag emits no code.
- Each E8 placeholder is bound to the exact original block/statement (or
  terminator) and nested microstep, its fixed symbol and signature, the actual
  call offset and exact post-call reply store. This distinguishes both append
  alternatives at one source operation. The ET_REL flavor is separate from
  every existing scalar/typed/resource/heap profile. The private import IDs
  90–100 are fixed; the two support objects keep their existing exact symbol
  sets and separate buffer/UTF8/bulk/stdio selection. These checks do not prove
  arbitrary runtime code correct.
- A future retained-original link gate must check every unchanged caller byte,
  every actual linked rel32 target and the exact support object mode; no fallback
  to a Cranelift caller or output path admission. Do not execute an ELF in the
  host during this gate.

## Threshold observations versus full independent schedules

The existing opt-in `model_linux_byte_buffer_elf` is a deterministic threshold
policy: all mmap requests at or below a specified size succeed within its other
strict model limits. It does **not** enumerate arbitrary independent allocation
responses. `model_linux_stdio_elf` permits the same threshold plus one exact
read and write policy. A separate bounded fixed catalog supplies independent
literal expected full values/stdio for six original implicit owner fixtures at
five thresholds (0, 1, 2, 16, 1 MiB), and the original echo fixture with the
existing empty-owner composition at all 258 read choices by both write choices.
Each anticipated observation must occur in the exact proof/reference relation.

These 30 + 516 rows are a proposed threshold comparison, not machine results.
A model test must retain the actual linked ELF and compare the full syscall
argument (not merely the low status), exact stdin/attempted stdout and emitted
byte. A successful threshold test does not establish full per-allocation history
coverage, complete memory-footprint equivalence, or a correctness theorem for
all supported source programs.

A fuller observer should be **separate and opt-in**. Do not widen the existing
three-response/64-byte closed-resource model to hide this gap. It needs original
source operation-indexed path replay from the existing reference semantics,
explicit independent allocation available/denied schedules, exact start/end and
used-response counts, actual decoded E8 targets and wire words, original local
owner tokens and source byte-prefix/capacity snapshots, complete release and
normal/error cleanup, and non-interference between peers. Its finite fixture
budget and rejection policy must be explicit before code is executed in that
model; no general allocation, IO or host authority follows.
