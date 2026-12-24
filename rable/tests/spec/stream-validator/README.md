# Stream validator specification fixtures

These are **not source-language tests**. No Rable program is compiled,
opened or executed. The JSON fixtures name a bounded read-loop pilot, a
bounded bulk-pilot mode and three future application modes; the Python code
is an independent oracle over explicit host replies. Read the
[application specification](../../../docs/stream-validator-spec.md).

From the repository root:

```sh
python3 rable/tests/spec/stream-validator/oracle.py
```

Without an argument, the oracle runs the scalar/future cases and the
separately documented [bulk-pilot cases](bulk-pilot-cases.json). The optional
argument selects one JSON case file. Each valid case contains a mode,
input/request bound, scheduled responses and independently specified expected
observations. The script compares the listed fields. Negative schedule cases
require the specified error instead of fabricating valid host behavior.
Separate exhaustive checks enumerate all small pilot schedules, all two-byte
exact-capacity future-probe inputs, small bulk-pilot short-transfer schedules,
and full-width byte-count boundaries.

The pilot mode deliberately has no output and no N+1 probe. Its four ordinary
reasons, accepted prefix, normalized read transcript and request count match
the proposed first loop profile. The UTF-8 annotation on an EOF reason uses
Python's strict decoder separately. Probe/bulk/write-all observe the stronger
future application behavior. The [bulk-prefix pilot matrix](../bulk-stream-prefix/)
instead requests the exact remaining extent up to 4096, models short transfers
and checks a full-width return separately from the native low byte; no
probe/output is admitted. The `owner_released` field is a specification
requirement, not evidence that a native runtime resource was freed.

This directory is intentionally not wired into the compiler's existing native
CI suite. It supplies test inputs and expected observations for the future
verified stream application, not evidence that it is already implemented.
