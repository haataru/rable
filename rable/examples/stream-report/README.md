# Bounded stream: generic binary report

`main.rb` declares two ordinary pure functions for a bounded stream transition.
The reusable `support.rb` module advances a counter up to 32. The two-field
Copy state records the counter and an alternating signed i8 edge value. It
returns the exact active input prefix as its report, with no added delimiter.
A complete line consisting of `X` requests application stop after output.
The source status is the ordinary u8 value 255; it is not a process exit code.

```sh
rable verify-stream-transition examples/stream-report/main.rb
rable interpret-stream-transition examples/stream-report/main.rb 410a42:eof p1,p1
```

The supplied-schedule observation is model-only. It proposes and commits
state only after complete report delivery, with no native execution or
admission. The independent width tests additionally prepare a private compiled
candidate and check decoded observations at every intermediate flat-state
width, using the same ordinary helper and fixed-width scalar values. They do
not publish an executable.

For a candidate that later supports a public bounded stream build, the
[acceptance plan](../../docs/bounded-stream-public-acceptance.md) specifies how
to check actual file-backed input/output and failure outcomes. This example
does not itself imply that such a public command is available.
