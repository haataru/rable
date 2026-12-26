# Pure temperature line decoding

A line of already supplied bytes can now be passed directly to ordinary
Rable code, without pre-splitting it into individual numeric tokens:

```rust
let parsed = parse_line([45,50,50,32,57,49,32,57,50,32,55,48,255,255,255,255],12);
match parsed {
    Result::<Batch,u8>::Ok(batch) => { return status(batch.readings,batch.used,20,80); },
    Result::<Batch,u8>::Err(error) => { return 9; },
}
```

This input is the twelve ASCII bytes of `-22 91 92 70`, followed by ignored
padding. The existing excursion analyzer returns 4: the earliest sustained
excursion is above the band and starts at index 1. The input capacity is
**16 bytes**, not the hosted client's 256-byte envelope. The line parser
performs no I/O, line reading, allocation, or host calls.

The interface in [temperature_line.rb](../library/temperature_line.rb) is
`parse_line(src:[u8;16], used:u64) -> Result<Batch,u8>`. The successful
value contains up to four signed i16 temperatures in tenths of a degree;
unused reading cells are zero. Space, tab, vertical tab, form feed and
carriage return separate tokens; consecutive separators and trailing
separators are allowed. Line feed is not a token separator in this
already-framed line. Each token has the same grammar as
[parse_tenths](../library/temperature_token.rb): `[+-]?[0-9]{1,5}`.
Empty and all-separator lines produce an empty batch.

| Error value | Meaning |
| --- | --- |
| 1 | MALFORMED: the numeric token has invalid syntax or length |
| 2 | OUT_OF_RANGE: a syntactically valid token exceeds signed i16 |
| 3 | TOO_MANY_SAMPLES: all tokens are valid but more than four supplied |
| 4 | LINE_TOO_LONG: used exceeds 16 |

Length error 4 has priority. Otherwise the first invalid numeric token
determines error 1 or 2; the count error is returned only after scanning
and decoding all tokens. In particular, a malformed sixth token cannot
be silently hidden by the count limit.

## Proof boundary and native acceptance

- `next_token` proves a maximal contiguous non-separator span, skipped
  separator-only prefix, termination and exact correspondence of its
  first six copied bytes to the input line. Overlong tokens still carry
  their actual length and cannot be accepted by truncation.
- `decode_selected` reuses `parse_tenths`. Its contracts prove the grammar
  and exact signed numerical interpretation of every successful
  selected span directly against the original input bytes.
- `next_sample` makes progress on every found sample, proves valid
  positions, grammar and the empty suffix case. `parse_line` checks
  the returned error class, length classification, bounded count,
  zero padding of inactive readings, and the termination measure.
  The whole-line contract does not yet characterize every numeric
  value, token count and ordering as one mathematical relation. These
  are independently compared by the native oracle rather than claimed
  as a universal whole-line theorem.

```sh
target/debug/rable validate library/temperature_line_example.rb
bash tests/integration/check-temperature-line.sh target/debug/rable
```

The acceptance script validates the closed Rable example and uses a
single scalar object to observe the parsed count, four readings or the
typed error, and the resulting calibration alarm. An independent C
grammar and decimal-conversion oracle compares complete signed values
over ordinary measurement combinations, all 256 byte substitutions at
each of 16 positions of a representative line, lexical and numeric
edge cases, excessive sample counts and out-of-range lengths. A false
claim that an overlong line succeeds is refuted before native emission.

This removes the need to tokenize an already supplied numeric batch
outside the language but is not yet a standalone stdin application.
The remaining gate is to compose real independently modeled I/O with
the same ordinary verified computation, and to emit reports from that
same native program without C or Python application glue.

## Canonical two-word transport

The [transport module](../library/temperature_line_transport.rb) supplies both
`pack_line_prefix(src:[u8;16], used:u64)` and
`unpack_line_words(lo,hi)`. On a valid length 0..16, the packed result
preserves the used count, writes bytes 0..7 into the low-to-high octets of
`lo`, bytes 8..15 into the low-to-high octets of `hi`, and zeroes every
inactive octet regardless of backing storage. The contracts state the exact
weighted sum for each possible prefix length. At length greater than 16,
`too_long` is true, the supplied length is retained and both words are zero
rather than the truncated original prefix. This permits explicit rejection
without interpreting truncation as a valid line. The codec treats every u8
as bytes, including NUL, LF and non-UTF-8; it is not itself a text validator
or framer.

For completed `LineState` values use
`completed_transport_length(state)` from the
[line accumulator](../library/line_accumulator.rb). Overlong events hold
only their first 16 bytes, not the original length. This function returns
the explicit rejected-length sentinel 17 for those events; otherwise it
returns the exact used count. It must not be interpreted as the measured
length of an arbitrarily long input. A lone full 16-byte line remains valid.

The [composed example](../library/temperature_pack_example.rb) proves a
universal roundtrip property on already initialized arrays: for any length
0..16, packing and then unpacking returns precisely the input prefix and a
zero suffix. It composes this with supplied line accumulation, parsing and
alarm assessment; the supplied `91 92` sample yields above-alarm status 2
in both the executable and the decoded reference. The parser contract
proves an allowed result category, not that exact numerical alarm from
every arbitrary raw line. The separate
[overlong example](../library/temperature_pack_overlong_example.rb) proves
that the completed 17th-byte overflow is transported as the rejected
sentinel and the parser rejects it as `LINE_TOO_LONG`.

From `rable/` on Linux x86-64:

```sh
target/debug/rable verify library/temperature_pack_example.rb
target/debug/rable validate library/temperature_pack_overlong_example.rb
bash tests/integration/check-temperature-pack.sh target/debug/rable
```

The native scalar ABI oracle tests each possible value at each of the 16
positions both just inside and just outside the active prefix, additional
all-zero/all-ones/mixed words, every valid length and rejected lengths
including u64 maximum. The Python oracle uses its independent little-endian
byte conversion and compares words, used count, rejection flag and all 16
decoded bytes. The executable examples and oracle receive supplied data:
they do not introduce a new native stdin profile, and they make no claim
that this codec implements a full streaming line application.

## Pure presentation of the complete continuation protocol

`temperature_line_report::format_line_status(code)` accepts every u64
code and returns an initialized 16-byte `LineReport` with exact `used`
count and explicit `known` flag. The successful-byte prefix is canonical
ASCII ending in LF, with no embedded line delimiter. Every inactive byte
is zero. This builds on the ordinary
[temperature report formatter](../library/temperature_report.rb) for
assessment codes 0..6 and adds distinct parser and read outcomes:

| Code | Text before LF |
|---:|---|
| 0 | `clear` |
| 1, 3, 5 | `below 0`, `below 1`, `below 2` |
| 2, 4, 6 | `above 0`, `above 1`, `above 2` |
| 40001 | `malformed` |
| 40002 | `out of range` |
| 40003 | `invalid count` |
| 40004 | `line too long` |
| 50001 | `empty eof` |
| 50002 | `read error` |
| All other codes | `invalid status` (`known=false`) |

The indices are zero-based. In this continuation protocol, codes 7 and 8
are not admitted statuses: the fixed valid calibration and checked parser
count eliminate the batch-only errors, while invalid parser count appears
as 40003. No unknown code masquerades as an alarm or a successful clear
result. Empty EOF and read failure remain separately formatted conditions.

The [composed example](../library/temperature_line_report_example.rb)
takes supplied bytes, runs the actual Rable parser and assessment, and
formats the result. Its contract establishes that the report is recognized,
has a valid extent and exact zero padding; `format_line_status` additionally
proves exact bytes and length for every protocol code. The independent
native oracle compares all recognized codes, unsupported values including
u64 maximum, and actual composed parser-to-report outputs with literal
expected bytes. The sample `91 92` produces `above 0\n`.

From `rable/` on Linux x86-64:

```sh
target/debug/rable verify library/temperature_line_report_example.rb
target/debug/rable validate library/temperature_line_report_example.rb
bash tests/integration/check-temperature-line-report.sh target/debug/rable
```

This API returns a value; it does not print, expose a new runtime or byte
stream, or imply that the proof-only bounded-line I/O profile is executable.
The scalar ABI and Python are used as independent test transport and oracle,
not as an implementation of the formatter.

## Composing a completed observation into a text value

For a caller that already holds a modeled completed observation, the
pure [classifier](../library/temperature_line_classification.rb) and
[presentation](../library/temperature_line_presentation.rb) expose one
ordinary source path:

```rable
let code = measurement_line_code(lo,hi,used,kind);
let presentation = present_line_code(code);
// presentation.code          -- full mathematical status
// presentation.compact       -- separate compact exit mapping
// presentation.report.bytes  -- initialized [u8;16] canonical text
// presentation.report.used   -- emitted-prefix length, not capacity
// presentation.lo, .hi       -- exact little-endian words of padded text
```

Here `kind` and `used` must satisfy the completed-observation domain:
kind in 0..4, used in 0..16, partial EOF implies positive length, empty EOF
implies zero, and overflow implies 16. The pure classifier delegates to
the existing unpacker, parser and alarm assessment. Empty EOF and read
error have their own results before any parsing, and only the overlong
kind maps to the parser's rejected length sentinel. The classifier proves
all three terminal distinctions exactly without assuming any particular
packed raw words. Its ordinary parser relation still has the same scoped
contracts, not a full theorem about every raw line's exact numeric alarm.

`present_line_code` preserves the full code and separately invokes the
existing compact mapping, exact human-text formatter and canonical
byte-prefix packing. The modular contract exposes the complete mapping,
canonical bytes and extent, recognized flag, terminal LF, printable ASCII
before LF, zero inactive suffix and exact two-word weighted sums. Callers
need not trust that the byte and scalar reports correspond. The
[composed example](../library/temperature_line_presentation_example.rb)
also proves all 16 bytes are recovered by unpacking these words.

If only a compact status is available, the pure
`decode_compact_line_status` function maps every recognized compact byte
back to the exact full mathematical status. For unsupported compact values,
it returns the canonical unknown full code 255 and `known:false`, which
the formatter converts to `invalid status\n`, never `clear\n`. The
example proves the recognized inverse roundtrip and canonical unknown case.

```sh
target/debug/rable verify library/temperature_line_presentation_example.rb
target/debug/rable validate library/temperature_line_presentation_example.rb
bash tests/integration/check-temperature-line-presentation.sh target/debug/rable
```

The independent test oracle obtains input framing observations from the
existing Python corpus, sends those supplied scalars through the checked
native scalar probe, and compares full code, compact, exact text extent,
recognized flag, both words and every byte with literal expected text.
It also checks ignored terminal words and all 256 compact values. Neither
the pure library nor these probes add an I/O effect. The currently tested
native compact line program remains unchanged; actual native line output
is still a separate capability.

The separate [bounded line output projection](bounded-line-output.md)
now binds this pure presentation to the existing modeled line input
and checks its returned packed words, extent and compact status
directly. It remains proof-only: the interpreted output value is not
a host write or an executable admission.
