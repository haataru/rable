# Independent scalar external ABI model

`formal/lean/ScalarAbiModel.lean` begins with mathematical integers. A
transport word is constrained to `0 ≤ w < 2^64`. Signed scalar
decoding interprets a full word as its mathematical value (subtract
`2^64` when the high bit is set), then checks the exact source width.
Unsigned decoding checks the word itself against that width's bounds;
bool has domain `{0,1}`. Conversely, encoding a negative signed value
adds `2^64`, while representable nonnegative values are unchanged.

Twenty-seven original theorems check under Lean 4.19.0 (commit
`6caaee842e94`, warnings as errors). Printed dependencies are either
absent or drawn from Lean's standard `propext`, `Classical.choice` and
`Quot.sound`. In particular:

- Every representable scalar encodes to a word, and interpretation
  exactly recovers its value. Every successful decode has an exact
  inverse encoding; decode succeeds if and only if the resulting
  value is representable and re-encodes to the original word. Thus
  truncation of a noncanonical input is never accepted.
- Full-width signed and unsigned words all have an interpretation;
  bool accepts only 0 and 1. Concrete signed minima, maxima and
  unsigned boundaries are checked, including invalid narrow signed
  words that look like the corresponding low-width bit pattern.
- Argument-vector decoding preserves order and arity, with a precise
  relation between accepted words and semantic actuals. Failure at
  any position (or an arity difference) rejects the whole vector.
- The model invokes the pure body only in the successful decode
  branch; the rejected branch returns status 1 and zero. A successful
  scalar result encodes canonically assuming its mathematical
  representability (the admission condition), and a unit result
  always transports zero with success status. The `called` Boolean
  is a mathematical observation of model control flow, not a third
  machine register or a native side-effect proof.

The model does **not** prove Cranelift lowering, x86-64 register/stack
layout, or actual machine behavior. It assumes the selected body has
already been admitted for every representable argument combination.
It has no raw pointer, memory, interrupt, external I/O or concurrency
semantics. The C harness tests individual concrete calls on a native
implementation; it is not a universal proof of ABI conformance.

## Cross-checks

Run the independent theorem check now:

```sh
LEAN=/path/to/lean bash formal/lean/check-scalar-abi.sh --lean-only
```

After the scalar object compiler command is implemented:

```sh
cargo build --locked -p rable-cli
LEAN=/path/to/lean RABLE=/absolute/path/to/target/debug/rable \
  bash formal/lean/check-scalar-abi.sh
```

On Linux x86-64, the full check will use an ordinary C11 caller of the
documented two-word struct return and zero to eight transported
`uint64_t` arguments. It checks ELF64 relocatable objects with the sole
global defined text symbol `rable_entry_scalar`, no unresolved imports,
signed and unsigned extrema at every supported width, valid and
invalid booleans, noncanonical narrow words, repeated valid calls after
rejection, an eight-word call with two stack arguments, zero arguments,
and the unit return sentinel. The fixture with eight words also
compares the first seven values inside the admitted body, so taking the
last word alone cannot hide incorrect argument mapping.

Nine separately verified ordinary source modules have inadmissible
external entry signatures or metadata (nonliteral/conditional
requires, reference/aggregate parameter, aggregate result, nine
parameters, generic or missing annotations). A missing requested
entry and a false postcondition are also rejected without publishing an
object. The latter is separately required to refute in ordinary
verification; it is not simply an external-entry-policy failure.

The 27 Lean theorems currently pass. All twelve C harness variants pass
strict C11 syntax checking. The source fixtures were accepted as
ordinary programs by the existing verifier except the deliberately
false postcondition, which produced a concrete refutation. Execution
against the new scalar ABI remains pending implementation and
integration; the full script detects absence of the new CLI command
and fails explicitly rather than claiming success.
