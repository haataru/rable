# Freestanding object checks and the hosted observation harness

A freestanding Rable object is a relocatable x86-64 ELF64 file, not a Linux
process, a firmware image or a bootable kernel. The selected closed source
function is exported using the fixed symbol `rable_entry`. Its source-level
contract is checked by the ordinary verifier (and independently by the
linear-certificate path when selected); the freestanding boundary checks
that the selected function is explicitly verified and total, has zero
parameters, returns a scalar, and has no precondition except literal true.
These are deliberately restricted entry rules, not a general external ABI
or kernel safety model.

## Reproduce the hosted comparison

From the `rable/` Cargo workspace, on x86-64 Linux, with the documented compiler
dependencies and GNU binutils:

```sh
cargo build --locked -p rable-cli
bash tests/integration/check-freestanding.sh target/debug/rable
cargo test --locked -p rable-semantics
```

The script takes a path to the freshly built Rable CLI. It requests actual
objects using `rable build-object FILE.rb --entry NAME -o OUTPUT.o`.
The basic example is also built through the independently certified linear
entry `build-linear-object`. Each object is inspected with `readelf` and `nm` before linking:

- ELF64 format, relocatable (`ET_REL`), x86-64 machine.
- Exactly one global defined text symbol, `rable_entry`.
- No undefined symbol imports, no `_start` definition, and no dynamic
  loader/interpreter sections.
- Relocations are inspected and permitted: internal calls can require
  static linking resolution.

The independent harness is fixed assembly created by the script in its own
temporary directory. It defines a Linux process `_start`, calls
`rable_entry`, then converts RAX into the process exit observation using
Linux `exit`. It links only its own assembled wrapper and the Rable
object using GNU ld (no C standard library or system startup object).
The wrapper is not present in the Rable relocatable object. Each execution
must exit within a short deadline and produce no stdout or stderr.

| Fixture | Selected entry | Expected complete result | Hosted Linux exit |
| --- | --- | ---: | ---: |
| `entry.rb` | `boot_value` | 42 | 42 |
| `signed.rb` | `signed_value` | signed i8(-7), canonical 64-bit value `0xfffffffffffffff9` | 249 |
| `aggregate_helpers.rb` | `compute` | 17 | 17 |
| `unit.rb` | `unit_entry` | canonical unit 0 | 0 |

All source modules deliberately omit `main`. The basic example includes an
unreachable, separately verified function, which is not an additional
export. The aggregate example exercises internal calls, a copied aggregate
return and an independent retained snapshot.

The script requires a rejection and no output object for unknown entry,
parameterized entry, missing total/verified annotations, nonliteral entry
precondition, aggregate return and false postcondition. It independently
checks that an attempt to write an existing destination cannot alter its
sentinel content. Expected diagnostic fragments identify each intended
failure rather than counting a missing command or arbitrary crash as success.

## Observation and limits

The hosted harness observes the native process status, which reports only
the lowest eight bits. It cannot alone distinguish e.g. 42 from 298 or a
negative i8 correctly sign-extended to 64 bits from a zero-extended byte.
The independent decoded x86 model used by backend integration tests can
compare the full exit argument with the reference MIR value. The reference
interpreter also checks a selected named entry directly without requiring a
source `main`; it remains a typed value interpreter and does not model
freestanding platform startup.

This experiment assumes a valid, suitably aligned and mapped stack under
the documented calling convention, and sequential ordinary computation.
It does not establish safety under interrupts, arbitrary callers, MMIO,
multiple processors or kernel privilege transitions. It does not establish
red-zone or other platform-specific properties of arbitrary objects except
where independently documented and checked. There is no boot test,
emulator, kernel entry-point assembly or native memory-map setup in this
script. A passed hosted observation is evidence that the checked object
can execute as a closed computation under this particular Linux harness,
not evidence that Rable boots an operating system or that all Cranelift
translations preserve MIR semantics.

For the distinct optional fixed journal guest observation, see
[freestanding-guest-observation.md](freestanding-guest-observation.md). It
is not part of this hosted script or its ABI guarantees.
