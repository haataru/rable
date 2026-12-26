# Temperature assessment report

[`temperature_report::format_status`](../library/temperature_report.rb) accepts
a status code from `temperature_excursions::status` and returns
`StatusLine { bytes:[u8;14], used:u64 }`. The first `used` bytes are the
canonical ASCII line, including its terminating newline. Slots beyond that
prefix contain zero; these are not part of the text and need not be written.
The longest lines fill the complete array and have no NUL terminator.

| Assessment code | Line (before newline) |
| --- | --- |
| 0 | `clear` |
| 1, 3, 5 | `below 0`, `below 1`, `below 2` |
| 2, 4, 6 | `above 0`, `above 1`, `above 2` |
| 7 | `invalid count` |
| 8 | `inverted band` |

Alarm indices are the existing zero-based first reading of the pair.
The original assessment routine chooses the status and error precedence;
the formatter neither reinterprets the readings nor invents another status.
Its precondition rejects codes above eight. Its contracts establish the exact
length, every visible byte including the index/status mapping, and padding.

The [composed example](../library/temperature_report_example.rb) calls the
existing assessment module, then proves the complete line for the sample
`[-22,91,92,70]`: `above 1` followed by a newline. The
[integration check](../tests/integration/check-temperature-report.sh)
compiles one scalar object and independently compares all nine reports,
including all length and padding fields. It also checks that a caller cannot
verify a code outside the precondition or incorrect claims about the report.

This is a pure text encoder, not a stream interface or a change to the hosted
JSON application's I/O.
