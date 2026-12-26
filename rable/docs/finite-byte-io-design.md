# Pure byte transformation and staged native I/O composition

The first reusable pure helper is
[`uppercase_ascii(value:u8) -> u8`](../library/ascii_case.rb).
It subtracts 32 exactly for bytes 97 through 122, and leaves every other
byte unchanged. It is total on all 256 values; its two postconditions
characterize a single exact result for each input. There is no requirement
that the input be text or valid UTF-8. This is not Unicode case conversion.

```sh
target/debug/rable verify library/ascii_case.rb
bash tests/integration/check-ascii-case.sh target/debug/rable
```

The acceptance script builds one checked scalar ABI object and observes
all 256 inputs using an independent C-locale uppercase oracle. For decoded
ELF/MIR validation it generates 32 ordinary closed test programs, each
calling the same helper on eight consecutive inputs. Their 64-bit results
pack all eight byte outputs without collisions, and a separate Python
byte-uppercase oracle checks every complete modeled value. Each also
checks its real native process exit. The generated inputs are testing
fixtures only: no inferred table is admitted as proof, no compiler rule is
added, and the program is still implemented by the ordinary verified
helper. A false arithmetic implementation is refuted and cannot emit an
object.

The [finite-byte stdio diagnostic](finite-byte-stdio.md) separately checks
complete modeled read, attempted write and return observations against
the full proved ordinary helper image. It compares two admitted graphs;
it is not a native runtime call or a new effect admission rule.

The [typed pure byte stdio proof profile](typed-pure-byte-stdio.md)
now lowers an actual ordinary helper call in a scalar I/O
source (including explicit local module imports) to a distinct bound typed
call plan. It proves all modeled normal
observations and checks the independent reference. The separate
`build-byte-stdio` command now checks and publishes a single ELF with an
actual runtime call to that pure helper on byte input. The [library client](../library/uppercase_stdio_example.rb)
directly imports the existing ASCII transform without repeating its body. No general
ordinary/effect MIR call gate is implied.

## Earlier staged native runtime-call design

Ordinary verified programs and the closed, acyclic effect CFG are currently
distinct. The latter supports admitted byte I/O operations and checks an
explicit ordinary-return contract. The [proved literal stdout optimization](literal-stdout.md)
now accepts a narrow two-function source by substituting the proved pure
result before closed-effect lowering. It does not execute the ordinary
helper at runtime. A successful pure scalar-object build or this
constant-folded example does not close the runtime-call gate.

The first composition should be explicit and very small:

```rust
#[verified] #[total]
fn transform(value:u8) -> u8
    ensures { value < 97 || value > 122 || result == value - 32 }
    ensures { (value >= 97 && value <= 122) || result == value }
{
    if value >= 97 && value <= 122 { return value - 32; }
    return value;
}

// Supported only by proved literal folding today, not a native helper call.
#[verified]
fn main() -> u8 effects [Io]
    ensures { result == 0 || result == 3 }
{
    let output:u8 = transform(97);
    let ok:bool = io_write_byte(output);
    if ok { return 0; }
    return 3;
}
```

Initially admit exactly a verified, total, pure scalar helper with a
closed byte argument and one existing byte-write operation. All ordinary
checks, including helper contracts and termination, must pass. The
composed admission must bind both the exact ordinary verified helper
graph and the exact effect CFG, without treating a helper declaration
or a test-derived result as proof. Its independent reference observation,
ordinary proof obligations and decoded/native output must agree. An
unproved, incompatible, trapped or exhausted case is not an executable
result. Existing pure and effect profile admission rules remain distinct.

Use the existing checked scalar ABI for the native helper call and the
existing admitted byte-I/O runtime, with a separately checked composition
boundary. Only compiler-produced, verified helper code is in scope. A
native call followed by one write from the same standalone ELF, with
both successful and failed write outcomes, is the acceptance gate;
constant-folding the helper or invoking an application wrapper is not
evidence for the intended composition.

The dedicated native command implements the exact byte-only gate for the existing one-byte input
profile. It compares the full read/write/return relation for all data bytes,
EOF, read and write errors against the independent mode of observation.
It keeps the existing finite modeled I/O limits, resource budgets and
conditional termination assumptions; a blocking host operation need
not return. No general heap, file, arbitrary interprocedural effects,
or general-purpose stream loop is claimed.

Only after these bounded composition gates are met should the reusable
line decoder and report formatter enter a whole-program I/O design. The
current [hosted line application](temperature-line-hosted.md) remains
useful but is not a standalone Rable I/O program. Neither this pure
exercise nor bounded decoded-model and native observations constitute
a universal native backend theorem.
