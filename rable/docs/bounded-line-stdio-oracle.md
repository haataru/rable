# One bounded measurement line over stdin: acceptance protocol

This is an independently executable **test oracle**, not an implemented
native profile. The existing [hosted line application](temperature-line-hosted.md)
uses C to frame multiple records and drains overlength lines to the next LF.
This new one-record protocol deliberately stops at its first terminal event.
No host adapter, compiler recognition rule, output wire encoding, arbitrary
external file or network protocol is introduced here.

## Exact finite observation

Accept at most 16 non-LF data bytes and one terminal read attempt (at most
17 completed attempts). Only LF (`0x0a`) delimits the line; CR and other
bytes are ordinary data for framing. Stop at the first event:

| Event | stored prefix `used` | attempts | consumed successful bytes | record status |
| --- | ---: | ---: | ---: | --- |
| Empty EOF | 0 | 1 | 0 | absent |
| LF after `n` data bytes, `0 <= n <= 16` | n | n+1 | n+1 | parse that record (including empty LF) |
| EOF after `n` data bytes, `1 <= n <= 16` | n | n+1 | n | parse partial record |
| Non-LF byte 17 | 16 | 17 | 17 | 40004 (too long), do not decode the valid-looking prefix |
| Read error after `n` data bytes, `0 <= n <= 16` | n | n+1 | n | absent (distinct read failure) |

For every event, preserve exactly the available prefix, zero-fill inactive
positions and pack bytes 0..7 as `lo` and 8..15 as `hi` in little-endian
order. The terminating LF or overflowing 17th byte does not enter the
packed words. `used` is the stored count, always `<=16`. The existing pure
`line_status(lo,hi,used)` transport sentinel is 17 only in the overlength
case; it is **not** a stored count. No measurement decoder is called on empty
EOF or read failure. Bytes following LF or byte 17 remain unread. EOF/error
count as attempts but not consumed bytes.

The measurement classification reuses the independent Python grammar and
measurement oracle from the hosted acceptance suite: parse at most four
signed i16 samples with the existing calibration `20..80` tenths; first
adjacent readings strictly on the same side of the band determine the alarm.
Return mathematical status 0 for clear, indices/directions 1..6 for alarms,
and 40001..40004 for malformed, range, sample count and length errors. These
are not prescribed process exits or stdout bytes. In particular, an absent
measurement after empty EOF/read failure must not be confused with clear.

## Run the oracle now

From `rable/`:

```sh
python3 tests/integration/bounded_line_stdio_cases.py
```

This checks literal expectations, the exact measurement classifications,
a separately walked finite read-response model, all stored lengths,
all 256 possibilities for the 17th byte, suffix isolation, and generated
short measurement/text cases. It does not execute or model generated x86
code, verify Rable contracts, or establish native support.

## Native acceptance when the source profile is available

The Python module exposes `corpus()`, `oracle(case)` and
`check_elf(path, expectation, cases)`. A later integration script builds
one ELF from the agreed checked source and passes its path and the accepted
wire encoding function (mapping a framing observation to expected process
exit and exact stdout bytes). The oracle intentionally does not choose this
encoding before the source profile does. No Python implementation or C
wrapper is substituted for the application.

The harness runs the one supplied test executable outside the repository
with an empty PATH, checks its SHA-256 before and after each run, compares
exit/output and verifies the shared offset of a private seekable stdin
fixture independently of the executable. It can induce a native initial
read error using a write-only stdin descriptor; a read error after a
nonempty prefix remains a modeled-only case. A file offset measures successful
bytes consumed, not unsuccessful attempts; the latter require a separate
model/reference check. The ELF header and these observations cannot by
themselves prove it was built from Rable without host glue, so source and
build provenance must be established by the future integration script.
