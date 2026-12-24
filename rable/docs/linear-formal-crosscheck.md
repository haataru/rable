# Formal cross-check of independent linear contradiction certificates

The original [Lean model](../../src/formal/lean/LinearCertificateModel.lean)
formalizes a narrow mathematical basis of the experimental Rable linear
certificate layer. It does not import proof text from other verifying
compilers, nor does it rely on Mathlib. The concrete script and independent
Rust tests exercise that layer through its public API and actual CLI.

## Mathematical theorem

Fix a finite number `n` of integer variables. An assignment is a function
`v : Nat → Int` observed only at indexes strictly below `n`. A coefficient
vector is another such function. A row represents

```
dot(coeff, v, n) <= rhs
```

where `dot` recursively sums the first `n` coefficient/assignment products.
The order of dimensions and the finite bound are explicit.

A weighted row includes a mathematical nonnegative integer multiplier
`weight`. The finite list of weighted rows carries three sums:
`sumCoeff`, `sumLhs` and `sumRhs`.

| Lean theorem | Exact mathematical property |
| --- | --- |
| `dot_add`, `dot_scale`, `dot_zero` | Finite dot product distributes over coefficient-vector addition and scalar multiplication, and vanishes if all relevant coefficients are zero. |
| `sumLhs_coeff` | The sum of weighted row evaluations equals the dot product of the combined coefficient vector and the same assignment. |
| `weighted_inequality` | For every finite list, if every row inequality holds and every multiplier is nonnegative, the weighted left side is at most the weighted right side. |
| `weighted_contradiction` | If the combined coefficient of every variable is zero and the combined right side is strictly negative, no assignment can satisfy those weighted rows. |
| `branch_contradiction` | For a finite list of branches, if each branch has coefficient cancellation and strictly negative combined RHS, no assignment can satisfy any branch. |

This proves the abstract contradiction rule for *arbitrary finite lists of
integer rows* under its hypotheses, not just selected examples. Rable
requires strictly positive listed multipliers; nonnegative multiplication is
the more general theorem that justifies them. Omitting zero weights is a
representation convention. The Lean proof uses mathematical Int rather than
finite machine integers; the Rust implementation checks i128 arithmetic and
rejects overflow rather than treating it as mathematical equality.

The independent model also proves these exact reductions used by integer
linear reasoning:

* `a < b ↔ a ≤ b-1` (strictness on discrete integers).
* `¬ (a ≤ b) ↔ b+1 ≤ a`; `¬ (a < b) ↔ b ≤ a`.
* `a = b ↔ a ≤ b ∧ b ≤ a`.
* `a ≠ b ↔ a ≤ b-1 ∨ b ≤ a-1`, with disjoint alternatives.
* A Boolean embedded as integer 0/1 equals true or false exactly when the
  corresponding two inequalities encoding 1 or 0 both hold.

The DNF theorem presumes every normalized branch correctly represents a
possible assignment of the input formula. It does not prove the Rust
normalizer, its parser, or conversion of arbitrary Boolean syntax to DNF.

## Concrete independently replayed certificates

`concrete_weighted` actually specializes the general weighted-contradiction
theorem, with rows

```
2*x + 3*y <= 1      weight 1
-x <= -1           weight 2
-y <= -1           weight 3
----------------------------
0 <= -4
```

The public API test in `compiler/rable-logic/tests/linear_audit.rs` independently
supplies that exact multiplier vector and checks it against the raw SMT
script. It also checks the search-produced witness, repeats search for
determinism, changes the RHS to 5 to make the query satisfiable at (1,1), and
confirms both old certificates are rejected against the changed query.

The `concrete_dnf` statement rules out `(x≤0 ∧ 1≤x) ∨ (y<0 ∧ 0≤y)`.
Independent Rust tests check two branch witnesses on the corresponding raw
query and reject missing/extra branches; changing the strict second
inequality to non-strict leaves the satisfying assignment y=0 and causes
certificate generation and checking to fail.

Additional public API audit tests cover zero/negative/duplicate/reordered
or unknown-index multiplier entries, coefficient arithmetic overflow,
false's empty DNF versus true's empty conjunction, integer
complements/equality/disequality, Boolean atoms, malformed commands, unsupported
operators even in Boolean-dead branches, and a 125-query bounded truth table
checked by direct mathematical enumeration of x in [-2,2]. The tests also
explicitly record search incompleteness: `2*x=1` is integer-unsatisfiable
but its rational relaxation is feasible, so this positive weighted
contradiction search must not claim to have certified it.

## Ordinary Rable fixtures

The same run invokes the actual `rable certify-linear` command, which
independently rechecks all UNSAT queries of the ordinary verification run.

| Fixture | Independent mathematical correspondence | Result |
| --- | --- | --- |
| `bounded_increment.rb` | For `0≤x<100`, `0≤x+1≤100`. | 3 certified UNSAT / 4 solver queries |
| `guarded_narrow.rb` | If `0≤x≤255`, conversion to u8 is representable and preserves the mathematical integer. | 2 certified UNSAT / 3 solver queries |
| `disjunction.rb` | If `x=0∨x=1`, then `x≤1`. | 1 certified UNSAT / 2 solver queries |
| `negative/false_contract.rb` | The assignment x=99 satisfies the precondition but fails x+1<100. | Refuted; no certificate |
| `negative/nonlinear.rb` | A verified ordinary square function has nonlinear proof obligations. | Ordinary verification succeeds; linear certificate requested is unsupported |
| `negative/division.rb` | A verified ordinary integer division function requires unsupported operations in queries. | Ordinary verification succeeds; linear certificate requested is unsupported |

The last two are scope tests, not claims that the program is unsafe. The
first three are independent statement-level cross-checks, not an extracted
Lean proof of their actual compiler-generated VC scripts.

## Reproduce

Pinned Lean version: 4.19.0 (official binary distribution). Use the repository
root:

```sh
cargo build --locked -p rable-cli
cargo test --locked -p rable-logic --test linear_audit
../src/formal/lean/check-linear-certs.sh
```

Select installed binaries with `LEAN=/path/to/bin/lean` and
`RABLE=/path/to/rable`. Pass `--lean-only` for Lean checking without the CLI.

The verified run checked all **21 Lean theorems**, with only reported axioms
from Lean's documented standard basis (`propext`, `Quot.sound`,
`Classical.choice`) or none at all. The script rejects unexpected axioms,
missing/extra theorem reports and all Lean warnings. The actual CLI admitted
6 independently certified UNSAT queries across 3 fixtures and rejected all
3 negative certificate requests for the expected reasons. All 8 independent
Rust audit tests passed, including the bounded truth table.

## Trust boundary

The Lean model establishes the abstract finite-row contradiction principle
and discrete integer reductions. The actual public checker reparses queries
and verifies finite multiplier witnesses, independent of certificate search
and external solver verdicts. The Rust implementation of parse, normalization,
cancellation, arithmetic overflow handling and limits is not mechanically
verified by these Lean declarations. The shared ordinary VC generator and its
simplifications, lowering, and any admitted solver-query feasibility remain
separate trusted components. Native code generation and the dependent proof
kernel are outside this model. The comparison makes no claim of general
compiler correctness, integer arithmetic completeness, or coverage of
arbitrary SMT formulas.
