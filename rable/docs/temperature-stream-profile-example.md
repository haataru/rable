# Temperature stream profile example (pure boundary)

[`temperature_stream_profile_example.rb`](../library/temperature_stream_profile_example.rb)
contains two ordinary pure functions for the bounded multi-line profile.
It has no ordinary effectful entry point. The underlying application behavior
is documented in [stateful completed-line transitions](temperature-stream-step.md).

- `stream_init()` initializes the existing flat `Tracker` record to a fixed
  inclusive calibration of 20..80 tenths of a degree and a zero streak.
- `stream_step(s,lo,hi,used,kind)` consumes a **supplied** completed observation
  and calls `advance_line`, preserving exact status and report words and the
  next state's calibration and bounded streak. No alarm logic, parser,
  formatter, or state transition is duplicated in the wrapper.

The first two `stream_step` preconditions depend solely on `s`. They express
its persistent invariant: the fixed ordered calibration and a streak in
`-2..2`. The other four preconditions describe the completed read domain:
LF (0), partial EOF (1), overlong (3), read error (4), extent at most 16,
nonempty partial EOF, and exactly 16 stored bytes for overlong. Neither packed
word is constrained. Empty EOF (2) is not a call to this step.

The postconditions make the invariant explicit for `result.next`, cover all
error and stop outcomes, require a nonempty output of at most 16 bytes, and
specify the actual packed words and output extent for each status. The
underlying `temperature_stream_step` retains the typed nested results,
transactional tracker and exact report formatting contracts. The wrapper does
not alter those library semantics or reserve an otherwise valid generic
status for a hypothetical host error.

```sh
rable verify library/temperature_stream_profile_example.rb
```

Ordinary verification alone is not admission of a multi-line executable.
The generic stream checker independently verifies initializer establishment
and step preservation of the state invariant, proves every step precondition
from that invariant and the complete read domain, checks the exact output
shape and bound, and preserves the original ordinary function identities.

```sh
rable verify-stream-transition library/temperature_stream_profile_example.rb
rable build-stream-report library/temperature_stream_profile_example.rb -o /tmp/temp-stream
```

The separate checked build route supplies bounded read/write behavior,
failure handling and finite decoded/native validation of the exact artifact.
See the [public acceptance procedure](bounded-stream-public-acceptance.md)
for independent observations and limits. It does not introduce ordinary
general-purpose host effects into these two pure functions.
