# Cold-chain temperature packet (bounded file profile)

This standalone source reads the four-byte packet written by a two-sample
sensor logger. It contains two consecutive signed, little-endian 16-bit
readings in tenths of a degree Celsius; there is no header or padding.
The configured inclusive safe band is 2.0–8.0 °C. Only two consecutive
samples strictly below or strictly above the same boundary raise an alarm.
A single excursion or two excursions in opposite directions do not.

The original checked file-prefix acquisition is unchanged: read-only fixed
relative `input.txt`, capacity 16, EOF/probe, successful consuming close and
owner cleanup before the ordinary analyzer runs. The analyzer accepts only
length four and uses the low packed word; it ignores the high word and all
inactive bytes. Its contracts characterize the exact malformed/below/above
statuses against the incoming unsigned words and assert exact two's-complement
sign extension, without relying on truncation or a cast that silently wraps.
The range `0..3` excludes every other application result.

| Application status | Meaning |
| --- | --- |
| 0 | No sustained excursion |
| 1 | Both readings below 20 tenths |
| 2 | Both readings above 80 tenths |
| 3 | Malformed packet length (0–16 bytes, not exactly 4) |

Transport failures still use the profile's disjoint 130..135 range;
missing `input.txt` is 131 and a file exceeding 16 bytes is 132. This is
not a general file API or sandbox. The runtime working directory must be
trusted. There is no stdout; use the process exit status.

## Acceptance

From `rable/`, after the source passes the ordinary source proofs and
file-prefix build gate, use a fresh output directory:

```sh
scratch=$(mktemp -d)
target/debug/rable build examples/file-temperature-packet/main.rb --profile file-prefix -o "$scratch/packet"
printf '\133\000\134\000' > "$scratch/input.txt"  # 9.1, 9.2 °C
(cd "$scratch" && ./packet)
# Expected exit 2, no stdout.
```

The independent oracle decodes the wire format with Python's signed
`struct.unpack("<hh", payload)`, not the Rable packing/sign formula. Python
is only a test oracle, not part of the resulting executable:

```python
import struct

def expected(payload):
    if payload is None:
        return 131
    if len(payload) > 16:
        return 132
    if len(payload) != 4:
        return 3
    first, second = struct.unpack("<hh", payload)
    if first < 20 and second < 20:
        return 1
    if first > 80 and second > 80:
        return 2
    return 0
```

Compare the oracle and the following independent literal outcomes against
**one** admitted ELF, using a fresh trusted scratch directory for each row.
Verify expected exits, empty stdout/stderr, unchanged ELF digest and input
bytes/inode (or preserved absence), untouched sentinel stdin and empty
runtime `PATH`.

| Packet hex (wire order) | Signed readings | Exact exit |
| --- | --- | ---: |
| absent | — | 131 |
| empty | — | 3 |
| `13` | malformed | 3 |
| `13001300` | 19, 19 | 1 |
| `eaff1300` | −22, 19 | 1 |
| `0080ffff` | −32768, −1 | 1 |
| `14001300` | 20, 19 | 0 |
| `14005000` | 20, 80 | 0 |
| `51005000` | 81, 80 | 0 |
| `51005100` | 81, 81 | 2 |
| `5b005c00` | 91, 92 | 2 |
| `ff7f5100` | 32767, 81 | 2 |
| `ffff5100` | −1, 81 | 0 |
| `5100ffff` | 81, −1 | 0 |
| `1300130000` | malformed length 5 | 3 |
| 16 zero bytes | malformed length 16 | 3 |
| 17 zero bytes | overlong transport | 132 |

The source proof must also cover arbitrary packed `lo`, `hi`, and `used<=16`,
including inactive suffix words: on pure calls where `used=4`, every choice
of the upper 32 bits of `lo` and the whole `hi` lane must give the same
result as decoding the first four bytes. Generate boundary pairs from
`[-32768,-1,0,19,20,21,79,80,81,32767]` in both orders, and independently test
lengths 0..17. Use the existing model/decoded comparison and exact bounded
profile gate, not physical models of arbitrary host failures. A strengthened
false analyzer contract `ensures { result == 0 }` in place of its first
postcondition must be refuted and leave fresh output absent. An existing ELF
must not be overwritten. Until the proof and executable acceptance pass,
the application must not be advertised as working for that candidate.

The checked source version at `2712c5fdc2e924920308681576ff419b5eea91a2`
passed the sealed proof, 216 independent pure observations, the production
82-representative decoded gate plus seven negative controls and 233 extra
source/reference/decoded packet observations. The same public native build
completed six controlled gate executions and 135 independent scratch-file
reuses: 85 clear, 20 below, seven above, 20 malformed, one missing and two
overlong. All checked exit codes, untouched stdin/file/ELF, no-clobber and
false-contract rejection passed. This is finite evidence for that exact
revision, not exhaustive physical case coverage or a filesystem guarantee.
To repeat the independent packet acceptance from `rable/` using the already
built driver:

```sh
python3 -B tests/integration/check-file-temperature-packet.py target/debug/rable
```

This test is the same fixture/oracle/check sequence used on the documented
revision, with a driver argument rather than a workstation-specific path.
