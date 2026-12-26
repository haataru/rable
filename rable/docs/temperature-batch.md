# Cold-chain batch: application acceptance

Given up to four temperature readings in time order (signed tenths of a degree),
find the **first** adjacent pair both below the lower limit or both above the
upper limit. Bounds are inclusive: a reading exactly at a limit breaks a run.
This distinguishes a sustained excursion from a single noisy sensor reading.
It is not a continuous monitor: independent batches do not carry the last
reading forward.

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

## What this application needs next

1. **One installed binary for many real inputs.** Decode an ordinary byte
   stream, call the reusable numeric module, and emit the report or input
   error from the same Rable entry point. Production deployment cannot require
   rebuilding for each input. Neither the adapter nor an independent
   restricted I/O binary closes [this release gate](release-acceptance.md).
2. **Less friction composing typed outcomes.** The attempted
   `Result<Option<Excursion>, BatchError>` match was rejected during MIR
   lowering: its concrete sum arguments were outside the admitted subset.
   The four-way application enum is a supported and working alternative.
3. **Continuous monitoring if needed.** The present task only needs a
   bounded chronological batch; arbitrary `Vec<T>`, networking, and threads
   are not prerequisites for this tool. A later streaming version should keep
   a previous reading across chunk boundaries rather than concatenate all
   samples into an unbounded allocation.
