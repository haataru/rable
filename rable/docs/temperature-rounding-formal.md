# Independent temperature rounding model

[`TemperatureRounding.lean`](../formal/lean/TemperatureRounding.lean)
models the integer arithmetic in
[`temperature_scale.rb`](../library/temperature_scale.rb).

For an input numerator `n` and any nonnegative integer `k`, the
denominator `d = 2*k+1` is positive and odd. The rounded quotient
`q` equals `(n+k)/d` for nonnegative `n`, or
`-((k-n)/d)` for negative `n`. The latter division uses a nonnegative
dividend, so the model need not identify the language's signed division
convention with Lean's Euclidean division for negative inputs.

The proofs establish that:

* The residual `r = n - d*q` lies between `-k` and `k` inclusive.
* `d*q + r = n` exactly reconstructs the rational value `n/d = q + r/d`,
  with no discarded information.
* Every other integer candidate has absolute numerator error greater than
  `k`, and strictly greater than the actual residual's absolute value.
  Thus the quotient is the unique nearest integer, without ties. Any
  pair satisfying the reconstruction and residual-bound contracts must
  be precisely the pair produced by the formula.
* Negating the numerator negates both the quotient and the residual.

The two concrete conversions use `(n,k) = (9*c + 1600, 2)`
and `(5*(f-320), 4)`, respectively. For every signed 16-bit input,
the first numerator lies in `[-293312,296503]` and the second in
`[-165440,162235]`. Their intermediate affine expressions fit in
signed 32 bits. At either `k=2` or `k=4`, for every numerator in
`[-300000,300000]`, all intermediate branch addition, subtraction,
division and negation values, the resulting quotient, the scaled
quotient and the residual also fit in signed 32 bits. No assumption
excluding the minimum signed-16 value is necessary.

Run the mathematical proof independently of Cargo or the Rable compiler:

~~~sh
LEAN=/path/to/lean-4.19.0/bin/lean bash formal/lean/check-temperature-rounding.sh
~~~

The script checks all 13 declarations with warnings treated as errors
and permits only the standard Lean axiom whitelist. There is also a
separate [native regression](../tests/integration/check-temperature-scale.sh)
whose [oracle](../library/tests/temperature_scale_cases.py) compares both
result fields against Python's exact rational arithmetic over every i16
input in both conversion directions. These tests are complementary:
the symbolic arithmetic argument is not a proof of the Rust compiler,
the verifier, the ABI, the backend, or their implementation semantics.
