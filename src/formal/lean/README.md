# Independent Lean mathematical cross-check

This directory contains original Lean 4 definitions and proofs of selected
mathematical principles Rable uses: state substitution, checked arithmetic,
array bounds, partial-function composition, and decreasing-loop arguments.
It is an **independent model**, not an extracted verifier, a correctness proof
of the Rust implementation, an automatic translation of Rable MIR, or a proof
that Cranelift preserves semantics. No external verifying compiler source was
consulted. Lean is an independent proof assistant; no implementation of AnTT
is claimed.

## Reproduce

Install the official Lean 4 release **v4.19.0**, via the standard Lean
toolchain manager or the official binary archive. The pinned toolchain is
specified in [lean-toolchain](lean-toolchain). No Mathlib is required; the model
imports only the Lean distribution.

From the `rable/` Cargo workspace:

```sh
# Just elaborate and kernel-check the original Lean declarations.
../src/formal/lean/check.sh --lean-only

# Cross-check the corresponding Rable implementations as well.
cargo build --locked -p rable-cli
../src/formal/lean/check.sh
```

If using a separately installed distribution, set `LEAN=/path/to/bin/lean`;
`RABLE=/path/to/rable` selects a particular compiled CLI. The script requires
Lean 4.19.0 and rejects warnings, unexpected theorem reports, and any axiom
outside the three listed below. The bare model can also be checked with
`lean -DwarningAsError=true ../src/formal/lean/RableModel.lean`.

## What is actually proved?

| Lean declarations | Mathematical statement / relation to Rable |
| --- | --- |
| `update_same`, `update_other`, `eval_subst` | Updating one store location leaves the others unchanged. For all AST expressions over mathematical integers, evaluating a syntactically substituted expression is equivalent to evaluating the original over the updated store. |
| `checkedAdd_exact`, `signed_increment_small` | An addition returns `some v` iff both inputs and exact mathematical sum satisfy the selected signed/unsigned 64-bit bounds and `v = a+b`. In particular increment on `[0,100)` is representable. |
| `assignment_wp`, `assignment_fixture` | A checked assignment succeeds and establishes an observation iff the final RHS fits the selected representation and the observation holds after syntactic substitution. The concrete square-after-increment fixture produces 9. |
| `signed_max_increment_rejected`, `unsigned_max_increment_rejected`, `off_by_one_witness` | Each maximum-value increment has no checked result. At `x=1`, increment returns 2, which refutes an advertised upper bound of 1. |
| `guarded_read`, `rejected_read`, `write_same`, `write_other`, `signed_index_to_nat`, `negative_signed_index_rejected`, `logical_slice_guard` | A bounded natural index produces an actual finite index, an out-of-range index has no result, a guarded signed index converts to a bounded natural, negative indices violate the guard, array update affects exactly one index, and a valid slice plus logical index stays within the backing array. |
| `compose_calls`, `increment_verified`, `double_verified`, `pipeline_verified`, `pipeline_fixture` | Two partial scalar functions compose into a verified total-under-precondition call when their separately established contracts admit a bridge and a postcondition composition rule. The increment/double pipeline is proved universally on its domain, and input 20 yields 42. |
| `ranked_loop` | For arbitrary state type, decidable guard, deterministic total body, inductive invariant and a strictly decreasing natural-valued measure, there exists a finite execution reaching the invariant with guard false in no more steps than the initial measure. |
| `midpoint_bounds`, `search_initial`, `search_preserves`, `search_decreases`, `search_partition` | For any natural length and monotonically sorted table, binary-search midpoint is within the live interval; each branch preserves the partition invariant and decreases interval length; there is a terminal index partitioning all keys below the needle from all keys at least equal to it. This includes duplicates and the empty table. |

These models deliberately simplify some implementation details:

* `Store = Nat → Int` models initialized mathematical scalar observations, not
  uninitialized local storage, lifetimes, or the MIR's concrete frame layout.
  `checkedAssign` proves the final assigned value fits. Each nested executable
  operation needs its own range/definedness obligation in real Rable.
* Arrays use `Fin n → Int`. The finite index is a mathematical proof object,
  not a pointer or unchecked machine address. The signed guard theorem proves
  nonnegative conversion is within bounds.
* The total-loop theorem assumes a total deterministic abstract body; in Rable
  the verifier must separately establish executable body safety and contract
  conditions. The ranking measure bounds abstract iterations, not runtime
  instruction count, stack usage, or elapsed time.
* The binary-search proof uses mathematical natural-number endpoints and
  midpoint. Rable's concrete `i64` midpoint arithmetic needs additional
  machine-representation checks.
* The call theorem assumes independently established callee contracts and
  totality on their precondition domains. It does not show the Rust compiler
  always orders the call graph correctly or handles every substitution.
* No model of floating point, general pointers, ownership, ELF, System V ABI,
  machine exceptions, or Cranelift is attempted here.

## Explicit dependent terms for kernel comparison

For the later explicit-proof stage, see [the separate dependent-kernel comparison](KERNEL-CROSSCHECK.md), whose independent Lean source and script are `KernelModel.lean` and `check-kernel.sh`. That comparison checks 31 axiom-free declarations and pairs nine with actual accepted Rable proof examples; five rejection examples are checked independently.

These independently authored, monomorphic terms were the initial comparison set
for the explicit proof kernel. The first two are `def` rather than `theorem`
because Lean only permits propositions as theorem types; both definitions
are still kernel checked.

| Name | Statement (Lean notation) |
| --- | --- |
| `depIdentity` | `(A : Type) → (B : A → Type) → (x : A) → B x → B x` |
| `depCompose` | For `B C D : A → Type`, `f : (x : A) → B x → C x` and `g : (x : A) → C x → D x`, return `(x : A) → B x → D x`. |
| `indexedRefl` | For `B : A → Type`, `x : A` and `b : B x`, `b = b`. |
| `natAddZero` | `∀ n : Nat, n + 0 = n`. Lean's definitional equality suffices. |
| `natZeroAdd` | `∀ n : Nat, 0 + n = n`. Induction on `n` with the successor congruence step. |

All five report **no axiom dependencies** in Lean 4.19.0. They are a comparison
corpus, not a proof of parity with a different kernel, and the Lean proof of
a proposition is not automatically a proof term in another language.

## Paired fixture check

The cross-check script runs the independent theorem suite, then checks the
following Rable programs. Positive cases must verify and `validate` against
both native Linux exit and the decoded ELF's full exit argument. Negative
cases must be reported **Refuted** rather than accepted or merely unsupported.

| Fixture | Lean model cross-check | Observed outcome |
| --- | --- | --- |
| `fixtures/assignment.rb` | `assignment_fixture` | return 9 |
| `examples/bounded_at.rb` | guarded read / slice bound | return 7 |
| `examples/verified_calls.rb` | verified call composition and concrete pipeline | return 42 |
| `examples/binary_search.rb` | universal sorted-table partition, ranking | return 3 |
| `examples/countdown.rb` | ranking theorem | return 0 |
| `fixtures/signed_overflow.rb` | signed maximum increment rejection | Refuted overflow |
| `fixtures/unsigned_overflow.rb` | unsigned maximum increment rejection | Refuted overflow |
| `examples/negative/off_by_one.rb` | explicit failed postcondition witness | Refuted, x=1 |
| `examples/negative/out_of_bounds.rb` | rejected read | Refuted bounds |

This is intentionally **case-level agreement between independently phrased
mathematics and implementation**, not validation of individual SMT proofs or
an automatically verified translation from arbitrary Rable source to Lean.

## Verified baseline and trust

The first full run used the official distribution:

```
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
```

All **33 declarations (31 theorem proofs, 2 dependent definitions)** elaborated
and were kernel checked. Each report lists only the standard Lean dependencies
`propext`, `Quot.sound`, and/or `Classical.choice`, or no axioms at all. No
unfinished proof placeholders or additional axioms are admitted. The script's
nine paired fixtures passed: five validated native observations and four
refutations. Tactics such as arithmetic decision procedures construct proof
terms which the Lean kernel independently checks; a tactic's success is not
assumed as an additional axiom.

Our trusted base for these theorems is Lean's kernel, its documented standard
logical basis, and the correspondence of the model's definitions to the
intended Rable rules. Separately, the compiler's implementation, solver,
lowering, native emitter and concrete interpreter still require testing and
their own correctness arguments. The mathematical model cannot establish
that source contracts describe the user's actual intended behavior.
