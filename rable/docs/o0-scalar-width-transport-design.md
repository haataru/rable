# O0 general scalar-width transport (future stage)

Status: source-only mathematical oracle. The `o0/word_width.rs` file
is not wired into the first u64/bool ABI, lowering, verifier, assembler,
direct-call admission, or CLI. It introduces no executable path.

## Canonical word representation

All scalar integer values fit a single 64-bit machine word. Do not
conflate the machine lane's width with the source integer width.

| Source kind | Mathematical range | Transport |
|---|---|---|
| bool | false / true | whole-word 0 / 1 |
| u8 / u16 / u32 / u64 | 0 .. 2^n-1 | zero-extended n-bit word |
| i8 / i16 / i32 / i64 | -2^(n-1) .. 2^(n-1)-1 | sign-extended n-bit two's-complement word |

A formal parameter or returned scalar must be **already canonical**.
A source i16 value of -32768 travels as 0xffffffffffff8000, not 0x8000;
the latter is not a valid sign-extended i16 transport. A u8 value of
255 is 0x00000000000000ff, not any word with set extension bits. A Bool
false with nonzero high bits is malformed; testing only AL is wrong.

The future direct ABI can reuse its fixed eight-byte slot size, exact
formal source identities, argument-order staging and stack-frame
alignment. Its metadata must grow to cover these kinds, but no
narrow value can be implicitly admitted by the old U64/Bool gates.
Require same-type actual/formal/destination comparisons, even if
representations happen to coincide. Verify fresh exact full-word
stores after parameter materialization and after returns.

**Two operations must not be mixed:**

* ABI validation requires actual machine bits to equal the canonical
  representation already. Never patch a noncanonical input.
* Canonicalizing a finite integer *result* deliberately discards high
  bits outside the declared width and sign- or zero-extends the
  remaining bits. This is only allowed where source semantics specify
  finite-word truncation (bitwise operators and left shift).

## Checked and finite operations

Rable's ordinary checked arithmetic and casts differ from wrapping
arithmetic. The O0 backend must retain the exact proved MIR checks.
Do not turn an overflow, invalid cast, or shift-domain error into a
successful wrapped computation.

| Source operation | Future O0 mapping / proof prerequisite |
|---|---|
| Add/Sub/Mul | ordinary machine result, only after exact source proof that the mathematical result fits destination width; no truncation to conceal overflow |
| Neg | signed only; minimum-value negation rejected by proof |
| Div/Rem | source nonzero proof and signed min/-1 exclusion for every signed width, even remainder; explicit signed/unsigned machine division semantics |
| Integer cast | exact mathematical representability in destination; canonical valid conversion preserves the same word |
| Eq/Ne | canonical same-type word equality |
| Lt/Le/Gt/Ge | signed conditions for signed values; unsigned conditions otherwise; Bool ordering rejected |
| BitAnd/BitOr/BitXor | exact finite integer word result; canonical same-width sign/zero extension retained |
| BitNot | complement within declared width; unsigned narrow masks high bits; signed result is sign-extended |
| Bool Not | logical 0/1 complement, not integer reinterpretation |
| Bool And/Or | existing short-circuit MIR CFG lowering; do not make operand evaluation eager |
| Shl | finite **truncating** left shift then exact extension of low n bits |
| Shr | signed arithmetic right shift or unsigned logical right shift |
| Both shifts | prove count < declared n, with u64 count; never rely on x86's masked count |

For future division the machine's implicit RDX:RAX dividend and
quotient/remainder registers must be deliberately isolated from any
live argument or scratch registers. A signed minimum/-1 divide or
remainder is rejected at the source proof gate for i8/i16/i32 as well
as i64; all narrow operations have the same mathematical rules even
if the hardware 64-bit operation could represent a result. Signed
division truncates toward zero; signed remainder has the dividend's
sign, for example -7 / 3 = -2 and -7 % 3 = -1.

The CPU backend may exploit proof-established representability but
must not normalize invalid checked results. For valid signed/narrow
checked add/sub/mul or cast, the full canonical 64-bit representation
already equals the mathematical answer. Finite shifts differ: even a
valid narrow left shift may overflow the declared integer width by
design, and must explicitly normalize the low declared-width result.

## Staged acceptance

1. Introduce canonical scalar type metadata into the direct call ABI.
   Verify each type's arguments, locals, returns and canonical high
   bits without admitting new operations.
2. Add signed comparisons, literals and checked arithmetic/casts behind
   exact verifier checks. Reject unsupported mixed/aggregate kinds.
3. Add finite bitwise and shift instructions with explicit masking /
   sign extension only where source semantics require it.
4. Add signed/unsigned division and remainder, with dedicated scratch
   register protocol and independent machine checks for source-domain
   exclusions.
5. Compare complete original MIR calculations and actual emitted machine
   results at each stage across valid values, traps/unproved source,
   each actual direct call boundary and every canonical result store.
   CPU model support must be explicit, not fallback to Cranelift.

The mathematical oracle has planned exhaustive canonical encoding /
decoding checks for all I8/U8/I16/U16 values, narrow checked cast cases,
and signed/unsigned 8-bit shift cases. Additional edge tests include
minimum/maximum values for all widths, signed minimum negation and
division, negative remainder, invalid extension bits, Bool 0/1, invalid
integer↔Bool casts and oversized shift counts. These source tests are
not a decoded machine proof. No public admission follows from them.
