# Fixed direct-call O0 native smoke (fixed Linux observation)

This test-only follow-on is separate from the first eight single-function O0
physical observations and from the public compiler. It may be invoked only
with its own distinct explicit approval, after the exact direct-call source
and independent machine ABI trace gate has passed. Normal tests construct and
retain data and exercise negative identity checks; they never run a generated
image. The separately ignored smoke was explicitly approved and run once on exact `ddb1a16d`; its six fixed cases passed.

The six fixed source graphs are the exact independent direct validation
fixtures: identity (full 298, depth 2), six typed arguments (42, depth 2),
nested/repeated calls (298, depth 3), distinct same-result callees (42, depth
2), proof-dead-only call site (42, depth 1), and Bool-return helper (42, depth
2). Each actual original independently decoded call/argument/return/store
trace must match the source, full output word and bounded depth. The ordinary
MIR result and old backend's separately decoded baseline must also agree;
the baseline is data-only and is never executed. Six distinct output bytes
are retained; proof-dead-only has no emitted call witness. All six preflights
must pass before staging any physical candidate.

The original output files are privately created without replacement and
frozen to 0400. Before and after each eventual fixed smoke, all original
inodes, full mode/bytes, directory identity and complete directory inventory
are rechecked; the same original data is independently modeled again. Each
case may temporarily enable 0500 on the retained original descriptor, launch
that same fd with held private cwd, no caller arguments, empty environment,
null stdin, bounded CPU/address-space/file/core limits and a five-second
watchdog, require empty stdout/stderr and restore mode 0400. Any mismatch
stops the gate; no retry or fallback is admitted. Content, replacement-inode,
link and unapproved-mode tamper tests use private data only.

Observed physical normal Linux exit bytes were `[42,42,42,42,42,42]`. Equal
process statuses do not prove equal full return words or the concrete
physical ABI trace; the independent decoded trace is the evidence for the
latter. No arbitrary path/source, new ABI admission, general recursion,
width widening, public/default backend change or full Cranelift replacement
claim follows from this smoke. The other public parity gates remain open.
