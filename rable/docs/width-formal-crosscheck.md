# Fixed-width arithmetic model cross-check

`../src/formal/lean/WidthModel.lean` is an independently authored mathematical model of explicit integer bounds and checked arithmetic, not an extracted verifier implementation. `checked lo hi x` returns `some x` iff the mathematical integer is in the inclusive interval; otherwise it returns `none`. General exactness and rejection lemmas tie that model to `fits`. Concrete negative and positive arithmetic examples accompany general guarded increment/subtraction/multiplication lemmas. The signed division predicate separately excludes zero and the width's minimum divided by −1, including remainder; the model does not identify Lean's division rounding with Rable's truncating division.

`full64` and `low8` capture the separate ABI observations, e.g. a negative signed return is represented by its residue modulo 2^64 and Linux exposes only the low byte. The full machine return is compared independently by Rable's decoded executable model; Linux process status alone cannot validate all 64 bits.

| Lean statement | Rable fixture |
| --- | --- |
| `i8_add_guard` | `i8_add.rb`, guarded parametric increment and native closed call |
| `u16_mul_guard` | `u16_mul.rb`, parametric product and native closed call |
| `i32_signed_add`, `low8_signed_negative` | `i32_signed_add.rb`, actual negative native result |
| `u32_max_guard`, `low8_unsigned_max` | `u32_max.rb`, maximum value without overflow |
| `i8_add_overflow`, `i8_neg_min_overflow`, `i16_sub_underflow`, `u8_sub_underflow`, `u16_mul_overflow`, `u32_overflow` | exact arithmetic refutation fixtures |
| `i8_div_min_not_defined`, `i32_div_min_not_defined` | exact division and remainder definedness refutations |

Run `../src/formal/lean/check-widths.sh` after compiling the CLI. The script checks the 20 Lean declarations with the same standard axiom whitelist as the independent MIR examples, then requires actual compiler admission, decoded machine-model and Linux exit agreement, or an exact refuted check in the negative examples. Neither this model nor the independent dependent kernel proves implementation soundness or the correctness of Cranelift.
