# Finite-width bitwise words and checked shift counts

Rable supports integer `&`, `|`, `^`, unary `~`, and `<<` / `>>` on
explicit fixed-width signed and unsigned 8-, 16-, 32- and 64-bit words. Binary
bitwise operands must have the same exact type; `~` complements the declared
word. Boolean `!`, `&&`, and `||` keep their boolean meaning. There is no
implicit width or signedness promotion.

A shift count has type `u64`. It must be less than the left operand's declared
width; zero and width minus one are allowed. A count equal to or above width
(including a huge u64 value) cannot be silently masked by the processor.
Left shift explicitly discards the bits above the declared width. Right shift
is arithmetic for signed values and logical for unsigned values. Thus
a declared i8 value -128 shifted right by 7 is -1, while a declared u8 value 255 shifted right by 7 is 1. This is deliberate finite
word semantics, **not** implicit wrapping of checked ordinary arithmetic:
adding 1 to 255 in u8 is still rejected.

Contract arithmetic is mathematical; bitwise operators require representable
input words and valid shift counts before interpreting the finite result.
The left-to-right expression and exact verification gates are unchanged.
The operator precedence places shifting below addition and above bitwise
AND, XOR, OR, followed by comparison and boolean conjunction/disjunction.
Generic nested type arguments remain distinct from expression shifts.

## Concrete metadata codec

The [page-flags example](../examples/bitwise/page_flags) encodes a five-bit
occupied-word count (0..31) and a three-bit page status (0..7) into a byte.
`codec.rb` proves that encode/decode recover both fields and the entire
original uint8 word. `status.rb` defines dirty-bit set/clear and validity-bit
toggle, with exact finite-word postconditions and frame masks for every
unselected bit. `main.rb` composes the codec and these operations; its
external scalar function `exercise(u8)` works on the complete canonical u8
domain. It updates only the validity and dirty bits, preserving the count
and reserved status bit.

```sh
rable validate examples/bitwise/page_flags/main.rb
rable validate examples/bitwise/signed64.rb
rable validate examples/bitwise/unsigned64.rb
rable validate examples/bitwise/precedence_snapshot.rb
rable build-scalar-object examples/bitwise/page_flags/main.rb --entry exercise -o out/flags.o
bash tests/integration/check-bitwise.sh target/debug/rable
```

The independent C harness calls the actual scalar object for all 256
canonical u8 inputs and independently computes the expected updated mask.
Noncanonical u8 transport is rejected with status 1/value 0, not truncated.
The width fixtures check signed/unsigned extrema, zero/max counts, signed
right shift and upper-bit truncation, including full 64-bit signed and
unsigned returns. The snapshot fixture checks an earlier operand remains
a value copy even after a later operand mutates the original scalar array.

The negative fixtures reject out-of-range and mismatched counts, incompatible
types, false bit contracts, unrepresentable specification operands, invalid
specification shifts and ordinary arithmetic overflow. The bitvector
round-trip fixture has an ordinary finite-word proof, but is deliberately
outside the independent linear arithmetic certificate profile. Linear mode
must fail closed; this does not assert an independently certified bitvector
proof engine or a universal proof of machine translation.
