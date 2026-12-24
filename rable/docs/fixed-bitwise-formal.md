# Independent finite-width bitwise model

`../src/formal/lean/FixedBitwiseModel.lean` uses Lean's mathematical
`BitVec w`, with explicit signed and unsigned interpretation and
representability bounds for the four supported widths. It proves exact
finite-word behavior separately from ordinary mathematical arithmetic.

Thirty-six original theorems are checked under Lean 4.19.0 (commit
`6caaee842e94`, warnings as errors). Printed dependencies are absent
or drawn from the standard Lean axioms `propext`, `Classical.choice`
and `Quot.sound`. In particular:

- Signed interpretation subtracts the word modulus when the sign bit
  is set. Both signed and unsigned interpretations remain in range,
  and their encodings are exact inverses. Every representable
  mathematical input at each supported width round-trips exactly.
- AND, OR and XOR identities, involutive complement, disjoint
  complementary masks, and masking with a bounded mask follow from
  finite-word semantics. Complement's unsigned result is the width's
  all-ones value minus the prior unsigned value.
- Left shift is multiplication by a power of two modulo the width's
  modulus. Logical right shift is unsigned division, and arithmetic
  signed right shift is signed division rounding toward negative
  infinity. Counts must be in `[0,w)` before converting them to natural
  shift counts; zero is identity and `w-1` is allowed.
- A distinct mathematical operand guard rejects values outside the
  declared type before word conversion. Guarded binary conversion is
  exact; a short-circuited undefined branch is not evaluated. Ordinary
  checked addition remains distinct and rejects overflow even when
  a finite-word shift of the same inputs is representable.
- Concrete all-width examples, signed and unsigned extrema,
  complement masks, and a simple packed page/status metadata word
  establish specific independent observations.

This is not a proof of Rust, the SMT encoding, the machine backend, or
the x86 decoder. It relies on Lean's finite bit-vector mathematics,
not on hardware count masking or native flags. The operational compiler
must still check type equality, mathematical operand definedness and
exact count guards and prove those obligations independently. No
linear-arithmetic certificate is assumed to prove a bitvector formula.

## Paired source regressions

```sh
LEAN=/path/to/lean bash ../src/formal/lean/check-fixed-bitwise.sh --lean-only
```

With the integrated compiler:

```sh
cargo build --locked -p rable-cli
LEAN=/path/to/lean RABLE=/absolute/path/to/target/debug/rable \
  bash ../src/formal/lean/check-fixed-bitwise.sh
```

Eleven native/MIR/decoded ELF full-return cases cover all eight
integer types individually, signed negative canonical results,
unsigned maximal words, width-minus-one and zero shifts, a metadata
mask, lazy mathematical definedness and an operand snapshot before a
later exclusive call. The full runner checks the actual 64-bit return
bit pattern as well as Linux process exit; it cannot confuse a signed
negative result or large unsigned value with its low byte.

Nine negative fixtures cover counts equal to the width or enormous,
negative/non-u64 counts, mixed-width/signedness or Boolean operands,
an unrepresentable mathematical bitwise operand, a deliberately false
postcondition and ordinary arithmetic overflow. The valid symbolic
XOR case is also required to reject linear-only certification.

The 36 Lean theorems and all twenty source syntax fixtures pass.
Integrated proof and full-width native execution remain pending the
bitwise lowering, logic and reference/native model changes.
