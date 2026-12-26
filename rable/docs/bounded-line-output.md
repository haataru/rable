# Bounded line output: proof-only returned value

The existing bounded input profile can also describe a pure packed output
value. This separate projection does **not** implement stdout, add a
native ABI, or admit any new executable route. The existing compact
`build-line-stdio` profile is unchanged.

A root program specifies an output record with these fields in order;
its nominal name is chosen by source code:

```rable
struct Output { lo:u64, hi:u64, used:u64, status:u8 }
```

The root is parameterless, explicitly `#[verified]`, declares only
`effects [Io]`, returns this record and starts with the same exact
`io_read_line16` prefix as the existing scalar profile. It does not claim
host I/O totality, perform another read or use a write operation. The
root contract may refer only to its result and scalar result fields,
not to the initial or subsequently projected local variables.

The compiler canonically resolves the ordinary project and creates a
private pure aggregate-returning continuation. Three immutable private
word arguments are copied into the exact original mutable local
bindings; the kind remains immutable. The generated formal names and
continuation identity are inserted after canonical module resolution
and use a prefix forbidden to source. The pure continuation is total
under the same completed-read domain as the scalar profile (both word
contents arbitrary). The compiler adds an ordinary checked result
postcondition `result.used <= 16`; an out-of-range extent is rejected,
not truncated or assumed. The typed status is a u8. Every lowered
ordinary function must pass its contracts, and the checked record shape
and private entry identity bind the interpretation to the exact graph.

The output words hold a little-endian 16-byte mathematical value;
only its proved extent `used` is the proposed output prefix. Generic
output may have extent zero; the compiler does not assume printable
text, a terminal LF, or zero padding beyond the proposed extent. The
actual measurement library proves those stronger properties for its
report. In the [example](../library/temperature_line_output_example.rb),
the source calls the existing `measurement_line_code` and
`present_line_code` functions and returns their exact packed words,
report extent and compact status. There is no formatter or status
switch duplicated in the compiler.

```sh
rable verify-line-output library/temperature_line_output_example.rb
rable interpret-line-output library/temperature_line_output_example.rb 3931203932:eof
```

For input bytes `91 92` followed by EOF, this produces a JSON
reference observation containing status 2, output extent 8, and
`output_hex:"61626f766520300a"` (the bytes `above 0\n`). Its output
words and complete input framing remain present as exact decimal JSON
integers. This is diagnostic data returned by the compiler, not a
program writing to stdout. The same bounded supplied-case syntax and
limits as `interpret-line-stdio` apply. Missing terminal replies,
refuted or unknown obligations, reference traps and fuel exhaustion
are rejected without a partial success report.

The verifier discards its ordinary admission token after checking
the immutable plan. Ordinary build, the existing byte and compact-line
build commands, and all freestanding object commands are unchanged
and do not admit this new effect profile. No aggregate foreign ABI
or pointer is exposed. To connect actual output later would require
an additional bound proof/ABI and independently modeled completed
output observations, including failures, before native correspondence
could be considered.

The independently generated 1863-case measurement oracle checks
framing, exact packed output words, proposed output extent, compact
status and every emitted-prefix byte:

```sh
python3 rable/tests/integration/check-line-output-reference.py /path/to/rable
```

This is exact finite reference interpretation of a mathematically
checked ordinary continuation, not actual host output or a machine-code
equivalence theorem.
