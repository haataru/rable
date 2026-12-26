# Bounded line accumulation

[`line_accumulator`](../library/line_accumulator.rb) is an ordinary pure
byte-to-state interface. It does not read a file, descriptor, terminal, or
socket. A caller supplies one byte at a time and controls when to consume a
line. A line has at most sixteen non-LF bytes.

- `empty_line()` starts with a zero-filled buffer, zero length and no event.
- `feed(state, byte)` appends a non-LF byte while capacity remains; at capacity
  it keeps the exact first sixteen bytes and sets the sticky `overlong` flag.
  An LF (`10`) sets `ready`, even for an empty line, without altering the data.
  CR and NUL are ordinary counted bytes; no normalization is performed.
- `finish(state)` emits the final unterminated line only when it contains data.
  The buffered bytes, length and overlong flag do not change.
- After `ready`, the caller consumes that event and explicitly resets with
  `empty_line()`. Feeding or finishing a ready state violates the precondition.
  There is no implicit reset that might erase a pending completed line.

The state record's fields are not private or unforgeable. The transition
contracts require an in-bounds used length, overlong only at capacity, no LF
within the prefix, zero padding, and no pending event. Each transition proves
these representation invariants and exact preservation of bytes other than
the one appended position. It also proves the exact length and flag changes.
The EOF and reset contracts specify the exact resulting state.

[`temperature_line_event::decode_completed`](../library/temperature_line_event.rb)
composes the generic state with the existing numeric line decoder. It rejects
an overlong event as `LINE_TOO_LONG` before decoding the truncated prefix.
Otherwise it passes the entire exact active prefix to the decoder and proves
its supported result/error bounds. It requires a ready event with bounded
length and consistent overlong flag; it is not itself a stream-framing proof.

[Integration checks](../tests/integration/check-line-accumulator.sh) include
three ordinary programs: empty newline versus empty EOF and independent lines,
a final unterminated measurement line that classifies `91 92` as above the
allowed interval, and rejection of an overlong line with a valid stored prefix.
Each is checked through MIR, decoded x86 and native execution. A single native
scalar object is then compared against a separate byte-string model for every
incoming byte and EOF at selected states of every length from zero through
overflow, plus multiple complete streams. Negative claims about consuming an
unreset event, empty EOF and the preserved prefix are refuted before build.

The local transition contracts are mathematical guarantees in the current
verifier model. The observed multi-line traces are finite differential tests,
not a formal induction proof for arbitrary streams or evidence of native
stdin integration. No runtime, I/O profile or compiler trust boundary changes.
