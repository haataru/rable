# Independent pure byte transformation observation model

[`PureByteObservation.lean`](../formal/lean/PureByteObservation.lean)
formalizes a mathematical composition gate for the
[finite-byte I/O design](finite-byte-io-design.md). The domain is
`Fin 256`: exactly one byte. A completed read outcome is supplied to
the model as a data byte, EOF, or error. If data is present, a pure
total function maps the byte to another byte and one write is
attempted, with a supplied accepted or failed outcome. The other
two input outcomes cause no write. The model records abstract result
categories rather than assigning program exit codes.

An independent inductive relation, `Spec R`, describes all legal
observations given a pure relation `R` between input and output bytes.

* `transform_sound` proves that any function satisfying the pure relation
  yields an observation accepted by the independent specification.
* `transform_complete` and `exact_composition` prove the converse when
  that relation identifies exactly the function's output: the complete
  observation, including read and write events and result, must agree.
* `deterministic` proves uniqueness even without a function
  implementation, assuming only that the pure relation is single-valued.
* `attempted_exact` and `delivered_exact` assert the attempted write
  and the accepted-byte projection, respectively. A failed write is
  distinguishable from no write because its attempt is recorded. In the
  model only an accepted write delivers the byte.
* Input EOF and input error have their own results, never attempt a write,
  and are independent of the pure function and hypothetical write outcome.
  Agreement of two functions on the actually supplied byte suffices for
  identical observations; each trace contains at most two events.

The mathematical uppercase function is separately shown to satisfy
and be uniquely characterized by the two implications of the
[`ascii_case.rb`](../library/ascii_case.rb) contract. It then
instantiates the exact-composition theorem for arbitrary input outcomes
and write outcomes over the finite byte domain. This is a symbolic
argument, not an enumerated oracle or an extracted implementation.

Run only the independent theorem checker:

~~~sh
LEAN=/path/to/lean-4.19.0/bin/lean bash formal/lean/check-pure-byte-observation.sh
~~~

The checker verifies 14 reports under Lean 4.19.0 with warnings as
errors and permits only standard Lean axioms. The model describes
completed abstract operations. It assumes their outcomes, does not
model partial operating-system effects, and makes no liveness claim
about a blocking read or write. The theorem is not a refinement proof
about real machine code, runtime, ABI, frontend, MIR or Cranelift.
