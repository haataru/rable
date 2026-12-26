# Stateful completed-line transitions

The ordinary pure library `temperature_stream_step` is the next building block
for a multi-line measurement program. It accepts a prior `Tracker` and two
packed words, a used-prefix length, and the kind of an already completed read.
It neither obtains the data from stdin nor writes the returned report.

`classify_completed` returns `Result<Option<BatchTransition>,u8>` using the
actual existing completed-line parser and transactional tracker. `Ok(None)`
means empty EOF; `Ok(Some(t))` is a successfully decoded batch and its exact
tracker transition. `Err(1..5)` distinguishes malformed numeric input,
out-of-range input, too many samples, an overlong line, and a read error. The
outer result and inner optional value are direct nested ordinary Copy sums.
Both tags are checked before selecting the successful payload.

`advance_line` is a deliberately small client policy on that typed result. It
returns the next Tracker, a packed output prefix (`lo`, `hi`, `used`), a compact
status and a stop flag. Calibration never changes; streak remains in `-2..2`.
The ordinary parser and tracker retain their existing library contracts and
semantics. The application adds its own error policy:

| Supplied completed kind | Action |
| --- | --- |
| LF (0) | Valid batch updates the tracker; malformed/range/count error resets streak to zero, reports the error, and permits another read. |
| Partial EOF (1) | Process the final nonempty line once; stop after the report. |
| Empty EOF (2) | Preserve state, stop, and return no report. |
| Overlong (3) | Preserve state, report `line too long`, stop. |
| Read error (4) | Preserve state, report `read error`, stop. |

An overlong observation from the bounded input operation may consume only the
17th non-LF byte, leaving that same line's suffix unread. Continuing at that
position would not define a new logical line. This client stops rather than
silently resynchronizing. Future bounded draining must be separate, explicit,
and proved. The reset on ordinary parse failures is client policy to avoid
bridging unknown physical sample gaps; the generic transactional tracker
itself does not mutate state on a rejected line.

Status 0 means `no new alarm\n`, not necessarily an inactive alarm. Codes 1..8
mean **new opening sample** index 0..3, odd for below and even for above; the
predecessor may have been on the previous line. Text is `open above 0\n` etc.
This differs intentionally from the old pair-start codes of the stateless
single-line report. Errors 64..67 and 81 reuse the existing formatter;
80 is empty EOF and returns length zero. All output words and used lengths
are exact, including zero padding outside the active prefix. The formatter
rejects unsupported codes by precondition. All mapping and state invariants
are verified, as are the original parser/tracker contracts; the parser's
existing contracts do not fully characterize every numeric token's value
from its bytes, so complete native histories are independently compared.

```sh
rable verify library/temperature_stream_step_example.rb
rable validate library/temperature_stream_step_example.rb
bash tests/integration/check-temperature-stream-step.sh /path/to/rable
```

The checks run a pure compiled Rable example and an ordinary scalar-object
probe on independently supplied line observations, compare all state and
report fields with a Python history oracle, and reject false contracts without
emitting an ELF. Neither the Python oracle nor the compiled example implements
a repeated host-read/write loop. A full multi-line executable must still bind
a typed repeated I/O loop, preserve state across iterations, distinguish
write failure from completed reports, and prove a finite resource bound.
