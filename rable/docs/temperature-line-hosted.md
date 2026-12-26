# Hosted measurement lines: Rable owns the numeric interpretation

This independent 16-byte hosted profile accepts real measurement lines
from stdin and emits one JSON object per line. Unlike the older
256-byte hosted client, its C application adapter does not split numeric
tokens, interpret numbers, validate their range, count samples or decide
alarms. The older client and its scalar ABI are unchanged.

Build once on Linux x86-64, from `rable/`:

```sh
target/debug/rable build-scalar-object library/temperature_line_hosted_entry.rb \
    --entry line_status -o /tmp/line-status.o
cc -std=c11 -O2 -Wall -Wextra -Werror -no-pie -Wl,-z,noexecstack \
    examples/temperature-line-app/host.c /tmp/line-status.o -o /tmp/temperature-line
printf '%s\n' '-22 91 92 70' '20 80' '32768' | /tmp/temperature-line
```

```json
{"status":"alarm","direction":"above","first_index":1}
{"status":"clear"}
{"error":"out_of_range"}
```

The calibration is fixed at 20..80 tenths of a degree; no command-line
arguments are accepted. Each newline terminates an independent line,
including an empty line. A final unterminated line is processed; an empty
stream has no records. The line capacity is 16 bytes excluding newline.
The adapter keeps a fixed buffer: a longer line is drained and passed with
length 17 so Rable classifies it rather than the adapter truncating it
into an apparently valid record.

The [Rable entry](../library/temperature_line_hosted_entry.rb) takes three
u64 transport words, `lo, hi, used`. The two data words encode bytes
0..7 and 8..15, respectively, in low-to-high octet order. The ordinary
[transport module](../library/temperature_line_transport.rb) proves the
weighted reconstruction of each word using its eight bounded octets.
The Rable [line decoder](temperature-line.md) performs all tokenization,
signed arithmetic, count and error classification. The existing excursion
logic determines the alarm. Success and failure values belong to this
new, separately linked entry:

| Value | Meaning |
| --- | --- |
| 0 | Clear |
| 1, 3, 5 | Below-band alarm starting at index 0, 1, 2 |
| 2, 4, 6 | Above-band alarm starting at index 0, 1, 2 |
| 40001 | Malformed numeric token |
| 40002 | Numeric value out of signed i16 range |
| 40003 | More than four otherwise valid samples |
| 40004 | Line too long |

These are not the older 0..8 assessment protocol's error values. They
are distinct from the scalar ABI's machine-level transport status.
C reads bytes, frames lines, packs words, calls the checked external
entry, formats the returned code as JSON and reports host I/O errors.
Successful record processing (including alarms) exits 0; any typed data
error leads to exit 2 after processing remaining lines; an I/O or ABI
failure exits nonzero. No compiler or Python is invoked by the executable.

```sh
bash tests/integration/check-temperature-line-app.sh target/debug/rable
bash tests/integration/check-temperature-line.sh target/debug/rable
```

The native acceptance harness links a single executable, runs it with
an empty PATH from outside the repository and compares its actual JSON
and process status to an independent oracle. It covers distinct valid
inputs, both error categories, count and length boundaries, NUL and
non-ASCII bytes, empty and final unterminated lines, very long records,
and continued input after errors. The separate pure-line check compares
native sample values and alarm code against an independent oracle and
validates a closed ordinary Rable ELF against the decoded model.

This is hosted interoperability, **not an entirely Rable I/O program**.
The host's byte framing, formatting and libc remain outside the Rable
proof. A blocked host read may not terminate. The verified Rable
contracts do not prove the host adapter, arbitrary native environments
or the general language's I/O composition. The next release gate is
still an ordinary effectful Rable entry using independently modeled
input and output.
