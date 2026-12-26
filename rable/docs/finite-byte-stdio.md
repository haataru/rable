# Checking complete one-byte I/O observations

The diagnostic `rable_logic::check_finite_byte_stdio` compares two
**separately admitted** models with no new admission rule. The ordinary
model contains a verified, total, pure `u8 -> u8` function. The effect
model is an existing closed scalar byte-buffer CFG with one read and
one write site. In particular, the effect program is not required (and
is not permitted by this profile) to call the ordinary function.

```rust
use rable_logic::{check_finite_byte_stdio, verify, verify_byte_buffer};

let ordinary = rable_mir::lower(&rable_syntax::parse(pure_source)?)?;
let pure = verify(&ordinary).verified.expect("ordinary proof must succeed");
let (cfg, allowed) =
    rable_mir::byte_buffer::lower_source(&rable_syntax::parse(io_source)?)?;
let io = verify_byte_buffer(&cfg, &allowed)?;
check_finite_byte_stdio(&pure, "uppercase_ascii", &io)?;
```

Here the sources can be [the ordinary ASCII case helper](../library/ascii_case.rb)
and [the standalone observation fixture](../examples/ascii-byte-observation/main.rb).
The latter expresses the ASCII mapping independently using the existing scalar
equality/assignment operations. It does not import the helper and contains no
new intrinsic. The effect admission uses the allowed return values extracted
from the actual source contract, not a replacement contract.

## Exact diagnostic boundary

The checker accepts neither a manually supplied input/output table nor a
caller-supplied reference exploration. It restricts the admitted effect
CFG to a parameterless scalar function returning u8; every block must
use only assignment, equality, standard byte read/write, ordinary
branching and returning. Exactly one read and one write site must exist
in the entire CFG, including unreachable blocks. To check sequencing
separately from the event tuple comparison, the checker traverses
structural paths (even scalar-infeasible ones) and requires the read
before every reachable write. No owner, allocation, file or other
effect is admitted through this diagnostic.

The independent concrete reference explores the exact function bound
to the effect token within 65,536 node visits. Its complete correlated
observations and path count must agree with the token. The pure side
uses [the finite image diagnostic](../compiler/rable-logic/PROOFS.md#diagnostic-image-of-a-total-byte-function): ordinary
evaluation with bounded fuel proposes the image of the selected
immutable verified graph; ordinary MIR modular verification then
proves exactly that image on the whole byte domain. If the function's
contracts are too weak to prove it, the composition fails even when
the concrete evaluation returned all 256 outputs.

For every byte `b`, let `f(b)` be the proved image value. The
checker constructs the following exact relation:

| Completed read | Attempted write | Delivered byte | Return |
|---|---|---|---|
| Data b | f(b), accepted | f(b) | 0 |
| Data b | f(b), failed | none | 3 |
| EOF | none | none | 1 |
| Read error | none | none | 2 |

This is the outcome encoding of the existing
[stdio example](../examples/stdio-byte/main.rb). The checker requires
equality of the 514 distinct correlated read/write/return observations,
as well as exactly 514 normal paths; an independently projected return or
byte set is insufficient. A failed write is an attempted write, unlike
EOF and a read error. Missing or unexpected observations retain a
concrete tuple; a rejected or incomplete reference and an inconclusive
or refuted ordinary image are separate errors.

The mathematical [Lean observation model](pure-byte-observation-formal.md)
proves that an exact, single-valued pure relation determines each
abstract composition observation, including its return category and
delivered byte. The Rust diagnostic implements a bounded model comparison;
it is not a checked extraction or machine-code refinement theorem.

## Tests and scope

```sh
cargo test --locked -p rable-logic --test finite_byte_stdio
cargo test --locked -p rable-logic finite_byte_stdio::tests
```

Positive cases check the complete ASCII mapping and identity/echo model.
Negative cases distinguish a wrong byte from wrong return correlation,
an EOF write, an unsupported effect or ordering, an incomplete reference,
and a weak/partial ordinary contract. The tests also preserve the exact
original graphs and source return contract.

No result authorizes a dynamic helper call from a source program that
currently fails effect lowering. No native artifact is emitted and the
profile, linker and runtime remain unchanged. Actual asynchronous host
failure, host blocking/liveness, partial effects and native correctness
remain outside this comparison.

The separate [typed pure byte source call](typed-pure-byte-stdio.md)
now has its own fully checked native build route; it is not the independent
fixture compared by this diagnostic.

## Standalone native input/output example

On Linux x86-64, a user can build the independently expressed effect fixture
once and run it repeatedly with real input:

```sh
target/debug/rable build examples/ascii-byte-observation/main.rb -o /tmp/rable-byte-example
printf a | /tmp/rable-byte-example     # A
printf z | /tmp/rable-byte-example     # Z
printf 5 | /tmp/rable-byte-example     # 5
bash tests/integration/check-ascii-byte-elf.sh target/debug/rable
```

The check scripts verify source admission, the static ELF64 executable and
the absence of unresolved symbols. The native oracle runs the same built
executable for each of the 256 input bytes, EOF, and three longer inputs.
It checks exact exit status and output against independent ASCII-only
`bytes.upper()` behavior, plus a SHA-256 digest after every invocation.
The executable is run outside the checkout with an empty PATH. It transforms
one byte per execution, emits no output at EOF, and does not process a full
input stream. Python is only a test driver, not part of the executable.

Separately, `rable validate` builds its own temporary artifact and compares
516 deterministic I/O policies with the proved/reference observations and
516 controlled native exit/output observations with the decoded policies.
This covers modeled and controlled I/O failure outcomes; neither check
is a general theorem about host I/O or native refinement.

The fixture implements the mapping directly via the existing effect
operations. The ordinary `uppercase_ascii` helper is used in the diagnostic
relation comparison, not called by this executable. This example therefore
demonstrates runtime input-dependent native output without C application
glue, but not runtime ordinary-MIR helper composition.
