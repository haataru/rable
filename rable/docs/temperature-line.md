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
