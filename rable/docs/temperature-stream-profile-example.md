# Temperature stream profile example (pure boundary)

[`temperature_stream_profile_example.rb`](../library/temperature_stream_profile_example.rb)
contains two ordinary pure functions for the future bounded multi-line
profile. It has no effectful entry point. The underlying application behavior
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

This is a root source example for proof preparation, not admission of a
multi-line executable. A generic stream checker must independently verify
initializer establishment and step preservation of the state invariant,
prove every step precondition from that invariant and the complete read
domain, check the exact output shape and bound, and preserve the original
ordinary function identities. A later execution profile needs separate
bounded read/write semantics, failure handling and native correspondence.
