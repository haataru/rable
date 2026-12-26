# Acceptance: supplied multi-line temperature observations

The focused acceptance driver
[`check-temperature-multiline-reference.py`](../tests/integration/check-temperature-multiline-reference.py)
uses the real pure root functions in
[`temperature_stream_profile_example.rb`](../library/temperature_stream_profile_example.rb).
It is intended for the bounded stream transition **reference** CLI, not an
executable or host I/O acceptance test.

```sh
python3 rable/tests/integration/temperature_multiline_reference_cases.py
python3 rable/tests/integration/check-temperature-multiline-reference.py /path/to/rable
```

The first command only checks the independent expected schedules. The second
checks the ordinary stream proof with `verify-stream-transition` and invokes
`interpret-stream-transition` on two bounded batches of supplied read/write
reply schedules. Each input consists of hexadecimal bytes, optionally
followed by EOF or read error; lack of a terminal reply is represented by
`none`, not fabricated EOF. Output replies are explicit progress counts,
zero progress, error, or an exhausted schedule. These are mathematical
observations, not instructions to interact with descriptors or a host stream.

The independent oracle slices the first LF or the first 17 bytes, classifies
the stored prefix with the earlier literal byte parser and complete
measurement history oracle, and checks output by accepted prefix counts. It
retains the *history* of committed measurements instead of reproducing the
application's clipped-streak state transition. State commits only after all
report bytes are accepted; already accepted bytes remain observable if a
later write fails. The entire JSON trace is compared with exact types,
including proposed next state, status, report words, used length, stop flags,
requested/accepted write slices, committed flags, attempt/byte counts,
terminal reason and unconsumed reply tokens. No ignored fields or comparison
of only aggregate counters.

The 20 schedules distinguish cross-line alarms, reset after a rejected
measurement line, an alarm at opening index three, empty LF versus empty EOF,
partial EOF, distinct malformed/range/count errors, an overlong line's
unconsumed suffix, a read-error diagnostic, interrupted terminal
report, partial output followed by error or zero progress, positive short
writes, malformed progress including `p0`, and exhausted read/write replies.
Two cases stop after exactly 32 attempts, one of them with all 544 possible
completed read responses and an untouched 33rd line. A second 32-line
case leaves the final EOF unobserved, distinguishing exhaustion of line
budget from an actual EOF. The model must never fabricate a successful write
or another callback from incomplete schedules. The independent expectation
self-test has literal distinguishing cases, including exact expected output
`no new alarm\nopen above 0\nno new alarm\nno new alarm\n` and rollback after
only `open` was accepted from the next report.

The valid observed batch must exit zero; the diagnostic incomplete/malformed
batch must exit one while still providing exact `inconclusive` observations.
Invalid input syntax must produce no observation JSON. All reports must
explicitly say proof verified but not admitted, no native execution support,
and no verified native transport. No compiler budgets or native behavior are
changed by this test. A separate actual bounded repeated native I/O profile
and artifact correspondence remain required to claim one executable can
process real streams.
