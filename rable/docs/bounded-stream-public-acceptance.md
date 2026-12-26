# Bounded stream public acceptance plan

This is a test plan for a candidate that exposes a public bounded stream
build. It does not declare that a release or public executable profile has
already been approved. The current [proof-only stream interface](bounded-stream-transition-cli.md)
and private compiled/decoded tests remain separate evidence.

The two actual ordinary source projects are the
[temperature stream](../library/temperature_stream_profile_example.rb) and the
[generic binary report](../examples/stream-report/main.rb). The latter uses a
normal imported counter helper, emits the active input prefix, and stops on a
complete line `X`; its source status 255 remains application data. No
application-specific compiler recognition or host computation is involved.

For a candidate with `build-stream-report`, check the ordinary transition proof,
then invoke the public checked build once for each source at a fresh absolute
output path. Verify the generic gate report and its finite bounds, rather than
requiring a temperature-specific count of source statuses. All candidate model
checks must precede controlled native validation and atomic output publication.
The selected exact output file must be a non-PIE x86-64 ELF, and remain
byte-for-byte identical during and after every subsequent execution.

```sh
rable verify-stream-transition library/temperature_stream_profile_example.rb
rable build-stream-report library/temperature_stream_profile_example.rb -o /tmp/temp-stream
rable verify-stream-transition examples/stream-report/main.rb
rable build-stream-report examples/stream-report/main.rb -o /tmp/raw-stream
```

For an explicit, independent source/reference and public build acceptance run
with that candidate's compiled CLI, use:

```sh
python3 -B tests/integration/check-stream-report-entry.py target/debug/rable
```

This opt-in harness checks 17 literal native observations and both source
projects, including the gate-count partition, terminal mapping, existing
output and broken-link rejection, and one false state contract. It is not a
default CI smoke until the public profile and this exact test are reviewed.
Proposed public terminal status mapping (distinct from the step's source
status): 0 empty EOF, 1 partial EOF, 2 overflow, 3 read error, 4 application
stop, 5 line-attempt limit, 6 unsuccessful completed write. No source status
is reinterpreted as the process exit; 255 remains legal step data. The
bounded profile starts at most 32 line attempts, stores at most 16 bytes per
line, consumes at most 544 completed input responses and attempts at most
512 output bytes. State commits only after a complete report.

Use a new private temporary directory, a seekable input file containing the
literal benign bytes below, and a regular output file. Compare exact stdout
bytes, empty stderr, exit, shared consumed input offset, and the unchanged
artifact digest with an independent oracle. Use empty `PATH`, a bounded
process timeout and no compiler or host adapter during execution. Compare
these same completed schedules with the verified source reference before
starting any process, not merely after observing a matching exit.

| Source and input | Expected observation |
| --- | --- |
| Temperature `91\n92\n93\n70\n` | `no new alarm\nopen above 0\nno new alarm\nno new alarm\n`, exit 0, consumed 12. |
| Temperature `91\nbad\n92\n93` | `no new alarm\nmalformed\nno new alarm\nopen above 0\n`, exit 1, consumed 12. |
| Temperature `91\n92` + 15 spaces + `\n93\n` | `no new alarm\nline too long\n`, exit 2, consumed 20, suffix unread. |
| Temperature 32 full 16-byte stored prefixes, then another line | Exactly 32 reports, exit 5, consumed 544 bytes, next-line bytes and EOF unobserved. |
| Generic `X\nY\n` | `X` (no LF), exit 4, consumed 2, `Y\n` unread. |
| Generic empty LF followed by a full 16-byte binary line and `A` at EOF | Exactly the 16 raw bytes followed by `A`, exit 1, consumed 19. |
| Generic full binary prefix + a seventeenth non-LF byte and suffix | Exactly the first 16 bytes, exit 2, consumed 17. |
| Empty EOF (either source) | No callback or output, exit 0, consumed 0. |

An initial read error can be physically controlled with an empty write-only
stdin descriptor; an initial write error can be controlled using a read-only
stdout descriptor when the first actual output is nonempty. The temperature
read-error case reports `read error\n` and exits 3; its initial write-error
case emits no output and exits 6. A zero-length generic report commits and
ends normally even with read-only stdout, demonstrating no write attempt.
Use private descriptors only. Later/partial write failures, zero progress,
prefix read errors and insufficient schedules remain model-only; do not
claim physical control or host liveness from synthetic schedules.

Require re-building to the same output path to fail without altering the file,
and a false state-invariant or output-extent claim to fail without leaving
an artifact. Keep public executable admission, model-only diagnostics,
controlled native observations and general compiler correctness separate.
No test can on its own establish a security audit or an unrestricted I/O ABI.
