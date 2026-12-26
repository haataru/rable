# Interleaved measurements from several sensors

The [sensor bank](../library/temperature_bank.rb) combines the verified
[bounded map](../library/bounded_map.rb) with the
[single-sensor alarm transition](../library/temperature_tracker.rb).
It is a pure, in-memory value with capacity `N <= 8`, keyed by arbitrary
`u64` sensor identities. All registered sensors share one fixed inclusive
calibration band. Each value stores only that sensor's saturated signed
streak (from -2 through +2); an unrelated sensor cannot interrupt or extend
another sensor's excursion.

- `new_bank` creates a logically empty bank with caller-supplied initialized
  backing arrays. Unused cells are not sensor entries.
- `register` appends a previously unknown identity with streak zero, or
  explicitly returns `ALREADY_REGISTERED` or `FULL`. Neither error changes
  a single stored cell. Duplicates do not reset existing streaks, even at
  capacity.
- `record` accepts a reading only for an existing identity. The result
  contains `found`, one-shot `opened`/`closed` flags, and the next bank.
  Missing identity returns `found:false`, no flags, and unchanged state.
  A full bank still accepts readings for registered sensors.
- The contracts preserve key uniqueness, bounded active length, legal
  streaks, the unchanged calibration and every unrelated backing cell.

For example, with a calibration band of 20..80, register sensors 10 and 11,
then record (10,81), (11,0), (10,92), (11,0). The third event opens an alarm
above the band for sensor 10, and the fourth opens a below-band alarm for
sensor 11. The mixed time order does not mix histories. A subsequent
(10,80) closes only sensor 10's alarm. See the executable
[example](../library/temperature_bank_example.rb).

From `rable/` on Linux x86-64:

```sh
target/debug/rable verify library/temperature_bank_example.rb
target/debug/rable validate library/temperature_bank_example.rb
bash tests/integration/check-temperature-bank.sh target/debug/rable
```

The independent test oracle keeps full histories in an insertion-ordered
dictionary and recomputes the last-two-readings rule. It compares all
observed native fields, including unused backing storage, for histories
containing duplicates, unregistered sensors, full banks, calibration
boundaries and extreme values. This uses the existing checked scalar
interop ABI as a test probe only. No application-level C glue is required
by the library.

This is not a new stdin/stream parser, heap collection, per-sensor
calibration, or recovery protocol; the caller must carry the returned
value between chronological readings and start fresh when continuity
is unknown. It does not change the existing hosted measurement CLI.
