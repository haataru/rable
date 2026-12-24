# Independent typed constant evaluation model

`../src/formal/lean/TypedConstantModel.lean` checks an original mathematical model
against Lean 4.19.0 (official Linux release, commit `6caaee842e94`).
It defines declared integer widths and their exact mathematical bounds,
typed scalar values, checked finite arithmetic, casts, guarded finite-word
shifts, and short-circuit Boolean evaluation. Its expression evaluator covers
a small typed fragment; bitvector shifts are modelled separately. It is not
a formalization of the entire syntax or every operator in the compiler.

The theorems establish exact checked result values and failure conditions,
exact width identity, no implicit conversion, signed truncation toward zero
and the shared minimum/-1 division/remainder guard, shift count rejection,
finite truncating left and signed/unsigned right shifts, and laziness.
They distinguish wrapping finite-word shifts from ordinary checked arithmetic.

Resolved references use abstract declaration IDs, not source spelling.
The syntactic dependency graph includes references in unevaluated Boolean
branches. For a graph admitting a natural-valued rank that strictly decreases
on every dependency, no nonempty dependency path is a cycle. Evaluating with
sufficient fuel is stable, and the rank gives a consistent evaluation
environment; any other consistent environment has the same values. Different
valid rankings consequently yield the same evaluation. Expression evaluation
is congruent under equal values for every dependency, and substitution of
resolved, valid typed scalar literals preserves evaluation. This models
forward-reference evaluation independently of declaration emission order.
It assumes a correct rank and does not prove that the Rust graph builder,
cycle diagnostic, or name resolver constructs one.

A separate scope model gives the local value environment priority over
resolved global constants; absent locals fall back to globals. Aliases
mapping to the same resolved ID have the same value. Named array capacities
use only the constant environment, require an exact `u64` value and
bound the resulting natural length by an explicit layout cap. Zero extent
and maximum extent are distinguished, and an in-bounds relative index
remains in bounds after adding a field offset. Actual contextual layout caps
remain the responsibility of the compiler; the model cap is a parameter.

Run the independent proof checks:

~~~sh
LEAN=/path/to/lean-4.19.0/bin/lean bash ../src/formal/lean/check-typed-constants.sh --lean-only
~~~

The script requires all 44 theorem axiom reports, accepts only the standard
Lean axioms reported in the pinned toolchain (`propext`, `Quot.sound`,
`Classical.choice`) or none, and rejects warnings and proof errors.

After integrating the Rust evaluator/resolver and all required features:

~~~sh
cargo build --locked -p rable-cli
LEAN=/path/to/lean-4.19.0/bin/lean bash ../src/formal/lean/check-typed-constants.sh
~~~

The second stage checks actual Rable verification, MIR execution, independent
decoded ELF execution and native process exit agreement on four positive
fixtures: public alias/forward reference and local capacity shadowing;
all eight integer widths, lazy Boolean evaluation and a full 64-bit result;
a bounded queue whose capacity is declared once (including wrap and frame
condition); zero capacity with a generic helper. Thirteen rejection fixtures
cover unknown/private names, cycles including dead dependencies, arithmetic
overflow, invalid shift counts, division by zero, wrong capacity type,
oversized layout, mutation/borrow of a constant and a deliberately false
postcondition. The full native stage is pending compiler integration;
the independent model does not itself establish that these source programs
are accepted or rejected by the implementation.
