# Cold-chain batch: application acceptance

Given up to four temperature readings in time order (signed tenths of a degree),
find the **first** adjacent pair both below the lower limit or both above the
upper limit. Bounds are inclusive: a reading exactly at a limit breaks a run.
This distinguishes a sustained excursion from a single noisy sensor reading.
It is not a continuous monitor: independent batches do not carry the last
reading forward. For a continuous sensor, see [Carrying an alarm across batches](#carrying-an-alarm-across-batches).

From `rable/` on Linux x86-64, with a built Rable driver:

```sh
target/debug/rable verify library/temperature_excursions_example.rb
target/debug/rable validate library/temperature_excursions_example.rb
printf '%s\n' '-22 91 92 70' | python3 tools/temperature_batch.py --rable target/debug/rable
python3 tools/temperature_batch.py --rable target/debug/rable --self-test
```

With the default band 20..80, the pipe prints
`{"status": "alarm", "direction": "above", "first_index": 1}`. The isolated
low sample at index 0 is not the alarm. Empty batches and singletons are
clear. A fifth reading or an inverted band returns a distinct error.

| Step | Where it runs |
| --- | --- |
| Read ASCII integers and format the human-facing JSON | Python acceptance adapter. At most 256 input bytes. Malformed integers are host errors. |
| Store the chronological prefix; classify the earliest sustained excursion | Reusable [Rable module](../library/temperature_excursions.rb), ordinary `[i16;4]` and checked prefix length. The result is an `Option<Excursion>`; contracts specify first occurrence and direction, including the no-match case. |
| Handle invalid sample count or calibration | Rable `Assessment` enum. Invalid count takes precedence over inverted limits. Valid inputs yield `Clear` or `Alarm`. |
| Execute and observe | Actual Rable-generated Linux ELF. It returns 0 (clear), 1..6 (position and direction), 7 (invalid count), or 8 (inverted band). No host implementation decides whether a reading triggers an alarm. |

The [adapter](../tools/temperature_batch.py) **specializes and rebuilds per
input**. It is not a standalone Rable stdin application. The native regression
cases cover isolated opposite excursions, a tie at the limit, simultaneous
candidate pairs (earliest wins), padded inactive cells, both i16 endpoints
and both typed input errors. The public assessment and status contracts also prove exact clearance, typed
errors, and the earliest alarm encoding. CI runs the ten native fixtures.
The checked-in sample additionally compares MIR,
decoded x86 and native execution; not every adapter input is model-checked.

## One reusable hosted executable

On x86-64 Linux, build the Rable module once, then link it with the small
[C text adapter](../examples/temperature-batch/host.c). Run from `rable/`:

```sh
target/debug/rable build-scalar-object library/temperature_batch_entry.rb \
    --entry batch_status -o /tmp/batch-status.o
cc -std=c11 -O2 -no-pie -Wl,-z,noexecstack examples/temperature-batch/host.c \
    /tmp/batch-status.o -o /tmp/temperature-batch
printf '%s\n' '-22 91 92 70' '20 80' | /tmp/temperature-batch
```

This prints an above alarm at index 1, then clear. The same executable
takes any number of independent batch lines; neither Rable nor Python
is invoked at run time. Optional positional `LOW HIGH` choose a signed
16-bit calibration (default `20 80`, in tenths of a degree).

The host reads ASCII signed decimal integers separated by horizontal
whitespace, one batch per line, up to 256 bytes excluding the newline.
An empty **line** is an empty batch; an empty stream has no batches.
The final line need not end in a newline. A malformed reading or an
overlong line produces a JSON error and the next line is still processed.
Process exit is 0 for successfully processed batches (including alarms),
2 for any invalid input, and nonzero on I/O failure.

The [seven-scalar entry](../library/temperature_batch_entry.rb) uses
the [checked scalar ABI](scalar-external-abi.md), constructs the fixed
array and calls the same verified Rable assessment used above. C owns
stdin, tokenization, JSON and the process entry; it does not decide
whether an alarm occurred. The linked binary requires its system C
library. The Rable proofs do **not** establish correctness of the C
adapter or of libc. This is native hosted interoperability, **not** a
pure Rable I/O program. The integrated acceptance check runs one linked
binary outside the checkout with no compiler on its PATH.

## Checking a header once

A consumer that needs more detail than the exit status can match
`check_header(used, low, high)`. `TooManySamples(n)` preserves the supplied
count (and takes precedence over an inverted band). `InvertedLimits(lo,hi)`
preserves the two actual limits. `Ready(h)` preserves all three inputs and
establishes the preconditions of `first_excursion(readings,h.used,h.low,h.high)`.
The consumer can now match the resulting `Option<Excursion>` without restating
those checks; see the [separate client](../library/temperature_header_example.rb).
The guarantee comes from the constructor's contract and the match, not a
claim that every manually constructed `BatchHeader` is valid. The compact
`assess` and native `status` APIs keep their existing behavior.


## Pure numeric token decoding

The ordinary Rable library now includes
[`parse_tenths`](../library/temperature_token.rb):
`parse_tenths(src:[u8;6], used:u64) -> Result<i16,u8>`.
It accepts exactly a supplied ASCII prefix of one to five decimal digits
with an optional leading plus or minus. Leading zeroes are valid; no
whitespace is permitted within a token. The result is a signed value in
tenths of a degree, not a decimal-point floating value. Empty, malformed
and too-long tokens return `MALFORMED`; an otherwise valid token whose
value is outside i16 returns `OUT_OF_RANGE`. Syntax takes precedence over
range failure, and unused suffix cells do not participate. Exact grammar,
range classification and value relations are contracts, with checked
arithmetic in the implementation.

The [composed example](../library/temperature_token_batch_example.rb)
runs the decoder on four already framed byte tokens and calls the same
verified excursion assessment, returning alarm code 4. It does not read
stdin or tokenize a line. The hosted C and Python clients above are
unchanged.

```sh
target/debug/rable validate library/temperature_token_example.rb
target/debug/rable validate library/temperature_token_batch_example.rb
bash tests/integration/check-temperature-token.sh target/debug/rable
```

The acceptance script compares the native scalar export with a separate
C grammar and standard decimal conversion oracle over every one-to-five
digit spelling and sign form, plus every possible replacement byte at
each position and invalid lengths. It compares the complete modeled
return values for the two closed examples. A false non-inductive
arithmetic contract is refuted; a deliberately false caller result
through the parser loop is currently inconclusive and cannot build.
Neither test count nor a closed model run is a universal native proof.
## Reusable in-memory line processing

The [line decoder](temperature-line.md) now supports up to four readings in
16 supplied bytes. It combines the token parser with ordinary verified
computation; the [signed formatter](signed-decimal.md) produces canonical
ASCII without a host numerical formatter. These are building blocks, not
yet the standalone I/O entry point. The [bounded hosted line application](temperature-line-hosted.md)
uses the Rable decoder for actual input lines via a C I/O adapter. The
[report formatter](temperature-report.md) independently produces canonical
status text from the original assessment codes.

## What this application needs next

1. **One ordinary Rable entry point for real input and analysis.** The
   hosted executable removes per-input compilation, but its C adapter is
   outside Rable. Admit composition of existing stream operations with
   ordinary verified library calls and their contracts in a shared program,
   rather than adding a special-case recognizer for this analyzer. Neither
   the C adapter nor a separate I/O example closes
   [this release gate](release-acceptance.md).
2. **Less friction composing typed outcomes.** The attempted
   `Result<Option<Excursion>, BatchError>` match was rejected during MIR
   lowering: its concrete sum arguments were outside the admitted subset.
   The separate header check and four-way application enum are supported alternatives. See the [nested outcome admission plan](nested-copy-outcomes.md).
3. **Continuous monitoring if needed.** The present task only needs a
   bounded chronological batch; arbitrary `Vec<T>`, networking, and threads
   are not prerequisites for this tool. A later streaming version should keep
   a previous reading across chunk boundaries rather than concatenate all
   samples into an unbounded allocation.

## Carrying an alarm across batches

If two frames belong to the same calibrated sensor, a sustained excursion can
straddle their boundary. The hosted commands above intentionally treat their
frames independently. For a continuous series, use the pure Rable
[tracker](../library/temperature_tracker.rb) instead:

1. Call `start(low, high)` once per sensor, with `low <= high`.
2. Call `observe(state, reading)` for each chronological reading, carrying
   `event.next` forward even when neither flag is set. An empty chunk does not
   call `observe`. Start fresh for a new calibration or after a data gap when
   continuity is unknown.
3. On `opened`, `next.streak` is -2 (below) or +2 (above). On `closed`, the
   old streak identifies the ending alarm. A third reading on the same side
   does not repeat the opening. The limits themselves are in range.

With band 20..80, frames `[50, 81]` and `[92, 100, -1, 0, 20]` open an above
alarm at 92, close it at -1, open a below alarm at 0, and close it at 20.
The [executable example](../library/temperature_tracker_example.rb) checks all
four edges. The bounded streak, not a growing sample counter, is all the
history the tracker keeps. It is a reusable computation, not a new stdin
entry point, and it does not change how existing applications frame batches.

From `rable/` on Linux x86-64:

```sh
target/debug/rable validate library/temperature_tracker_example.rb
bash tests/integration/check-temperature-tracker.sh target/debug/rable
```

For several interleaved sensors sharing one calibration, use the [bounded sensor bank](temperature-bank.md).

## Transactional multi-line batch tracking

The pure [batch tracker](../library/temperature_batch_tracker.rb) combines
the single-reading transition with the typed completed-line decoder. A
four-cell array and active length form one numerical batch; `apply_batch`
returns the next tracker, accepted count, and the earliest **new** alarm
opening in that batch. The index is zero-based among the newly supplied
readings (the second member of the triggering pair). An alarm whose first
reading was in the previous batch therefore opens at index zero. Already
active alarms do not repeat; even after an opening the remaining readings
still update the final tracker. An empty accepted batch preserves state.
When no new opening occurred, `opened=false`, `first=count` and
`above=false`.

The exact contracts distinguish final streaks after zero, one or several
readings, prove the first opening and direction for each active position,
and preserve the calibration. `apply_decoded` accepts a typed
`Result<Batch,u8>` and returns
`Result<BatchTransition,RejectedBatch>`. Its success contract retains the
exact transition relation to the decoded numerical values; its error
contract retains the original error code and unchanged tracker. In
particular, parsing a line with a late invalid token cannot commit any
of its earlier readings.

`apply_completed` obtains that result from the actual completed-line
decoder, with overlong input rejected even if the stored prefix is valid.
The parser itself has scoped contracts; this does not add a universal
mathematical theorem for every original byte string's numerical values.
On rejection the next tracker is exactly the caller's original value,
and callers can either keep that state or explicitly reset for a
transport gap. Consecutive samples in this library are consecutive
**accepted** measurements, not a proof of physical time continuity
through missing or corrupted data.

The [composed example](../library/temperature_batch_tracker_example.rb)
checks boundary opening, empty batch, typed failure and overlong failure.
The independent oracle walks chronological accepted histories rather
than reimplementing the saturated tracker transition. It observes native
fields for every short below/in-range/above batch, all initial phases,
and actual supplied line cases including late errors. Earlier accepted
line state is reused across each trace.

From `rable/` on Linux x86-64:

```sh
target/debug/rable verify library/temperature_batch_tracker_example.rb
target/debug/rable validate library/temperature_batch_tracker_example.rb
bash tests/integration/check-temperature-batch-tracker.sh target/debug/rable
```

This is a reusable in-memory source interface. It does not change native
framing, add a repeated host read loop, or make the existing independent
batch applications a continuous monitoring service.
