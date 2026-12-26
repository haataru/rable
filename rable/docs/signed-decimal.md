# Signed decimal output

`signed_decimal::format_i16(x)` creates a canonical ASCII token for any signed
16-bit integer, including `-32768`. It returns a plain value record
`FormattedI16 { bytes:[u8;6], used:u64 }` with the token in the prefix
`bytes[0..used]`. Unused bytes are zero, so the full array can also be compared
without reading uninitialized storage. The length excludes the zero padding;
the longest token uses all six slots and has no zero terminator.

| Input | Length | Bytes (decimal) |
| --- | ---: | --- |
| 0 | 1 | [48,0,0,0,0,0] |
| -7 | 2 | [45,55,0,0,0,0] |
| 123 | 3 | [49,50,51,0,0,0] |
| -32768 | 6 | [45,51,50,55,54,56] |

The contracts establish sign placement, decimal-only characters, exact signed
numeric value at each possible length, nonzero leading digit except for the
single character zero, and deterministic zero padding. These jointly specify
the unique canonical encoding. No runtime allocation, text I/O, or foreign
function call is required by the formatter itself.

Run the [ordinary Rable example](../library/signed_decimal_example.rb) and
[exhaustive native comparison](../tests/integration/check-signed-decimal.sh)
from the compiler workspace. The latter builds one scalar object, checks every
signed 16-bit value against an independent Python decimal string, and checks
that incorrect sign and length assertions are refuted before an ELF can be
created. This is formatting support for measurement programs, not a complete
native output stream interface.
