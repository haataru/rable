# Explicit conversion cross-check

`../src/formal/lean/CastModel.lean` defines integer conversion as a partial identity with destination representability. Lean checks the exact identity, definedness, widening and rejection propositions plus concrete boundary cases. This is separate from the Rust implementation and does not establish a general theorem about native code.

- `widen_signed.rb` establishes the signed widening law for a parametric `i8` input and executes the signed minimum as an `i64`; the independently decoded full return is compared to the MIR result.
- `guarded_narrow.rb` establishes a contract for `i64` to `u8` under explicit bounds and executes 255.
- `contract_math.rb` separates mathematical contract arithmetic from checked executable arithmetic; `cast::<i64>(old(x)+1)` can describe 128 for `x=127`, but the runtime `i8` addition must not occur before widening.
- Negative fixtures demonstrate destination rejection for negative-to-unsigned, high unsigned-to-signed, `u64::MAX` to `i64`, and `i64` just above `u32::MAX`. They also reject source overflow before cast and a partial cast in a postcondition.

`../src/formal/lean/check-casts.sh` requires all fourteen Lean reports, checks permitted standard axiom dependencies, and runs all nine Rable fixtures through the real compiler. The positive fixtures are compared through MIR, decoded ELF and native Linux. A rejected obligation must be refuted, not merely a generic error. See the [cast design](checked-casts-design.md) for executable and mathematical typing rules.
