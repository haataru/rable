# Independent formal comparison for named proof modules

The named module surface is checked by elaborating names to explicit closed
terms, then applying Rable's existing experimental dependent proof kernel.
The independently authored Lean 4 model
[`NamedModuleModel.lean`](../../src/formal/lean/NamedModuleModel.lean) provides an
additional statement-level comparison corpus. It uses no proof text from
other verifying compilers, no Mathlib, and no new axioms or unfinished proofs.
It is not a verified elaborator, an extraction from Rable, nor a proof that
its Rust kernel is sound.

## Reproduce

Install Lean 4.19.0 (pinned in `../src/formal/lean/lean-toolchain`) and build the CLI:

```sh
cargo build --locked -p rable-cli
../src/formal/lean/check-modules.sh
```

Set `LEAN=/path/to/bin/lean` or `RABLE=/path/to/rable` to select explicitly
installed tools. For just the independent Lean check, pass `--lean-only`.
The script verifies the exact 26 expected axiom-report lines, rejects any
axiom dependencies or warnings, runs the actual Rable CLI on three accepted
modules (25 declarations), and demands six other modules fail with their
specific diagnostics. It will not count a crash, failure to open a file, or
an inconclusive resource-limit result as a negative-case success.

## Statements and correspondence

The names here correspond to the same declarations in the fixture and the
Lean model unless otherwise noted. The Lean universe `Type` is used as the
counterpart to Rable baseline `(sort 0)`. Lean's built-in `Eq` is
propositional; this is a comparison of these particular statements, not an
identification of the complete type theories or their universe rules.

| Module / declarations | Checked Lean statement and relation |
| --- | --- |
| `transparency.rmodule`: `Carrier`, `genericId`, `one`, `throughId`, `aliasReduces` | `Carrier := Nat`; `genericId : (A : Type) → A → A`; `one := 1`; `throughId := genericId Carrier one`; `throughId = one`. This compares transparent definition expansion and reuse across a chain. |
| `n`, `chooseInner`, `nearestBinder` | `n := 0`; `chooseInner : Nat → Nat → Nat` selects its inner argument, so `chooseInner n one = one`. Both source forms use shadowed lexical binders. |
| `shadowDomain`, `domainScope` | `shadowDomain : Carrier → Nat` maps its argument unchanged; `shadowDomain one = one`. The domain name refers to the global type, before the binder named `Carrier` exists. |
| `retainGlobal`, `globalStaysClosed` | `retainGlobal : Nat → Nat` returns the previously defined `throughId` for any argument; `retainGlobal n = one`. Rable's binder `one` must not capture the global reference already resolved inside `throughId`. |
| `dependent_pairs.rmodule`: `pack`, `selectSecond`, `sigmaReuse` | For `A : Type`, `B : A → Type`, `a : A`, `b : B a`, `pack A B a b : Sigma B`. For `p : Sigma B`, `selectSecond A B p : B p.1`; after dependent specialization, `selectSecond A B (pack A B a b) = b`. A genuinely dependent type is preserved through projection and substitution. |
| `constFamily`, `packet`, `packetPayload`, `packetProjection` | `constFamily : Nat → Type` is the constant Nat family; `packet` is the pair of 1 and 0; `packetPayload = 0`. The conclusion explicitly reuses the already checked `sigmaReuse` statement. Lean uses the earlier names `one` and `n` where the fixture spells the definitionally equal numerals. |
| `nat_induction.rmodule`: `addRight`, `rightZero`, `leftZero` | `addRight : Nat → Nat → Nat` recurses with constant Nat motive over its second input. `∀ a, addRight a 0 = a` follows by computation, whereas `∀ n, addRight 0 n = n` uses an actual Nat eliminator with equality motive, reflexive base, and explicit transport of the induction hypothesis in the step. |
| `two`, `useInduction`, `useRightZero` | `two := 2`; `addRight 0 two = two` and `addRight two 0 = two`, proved by specializing the two prior theorems rather than using a new proof-search engine. |
| `negative/false_reuse.rmodule` | Lean separately proves `zeroNotOne : ¬ (0 = 1)` by Nat constructor disjointness. Rable rejects a falsely declared equality before any subsequent declaration can reuse it. |

The five other rejected fixtures identify syntactic/elaboration invariants
rather than Lean propositions: forward references, self-reference, duplicate
global labels, use of escaped binders and reserved identifiers. They have no
corresponding positive Lean declaration; the script checks actual Rable
diagnostics for those cases.

The Lean proofs are checked with no reported axioms, including `sorryAx`,
`Classical.choice`, or any custom declaration admitted without proof. Lean
theorems are not relied upon for computational reduction of proof terms
in this corpus. Rable's named declarations may be transparent checked values;
the comparison uses earlier theorem *statements* via ordinary applications,
not Lean theorem-opacity behavior.

## Limits of this evidence

The positive Lean cases each have a corresponding accepted named module
declaration. These two independently checked corpora support specific
statements and expected name-resolution behavior. They do not prove that the
name elaborator, substitution engine, kernel normalization or resource
accounting is correct for arbitrary inputs. In particular, module fixtures
are not generated from the Lean file, nor are their checked terms exported
to Lean. No equivalence between the two languages, proof of compiler
correctness, or link between this dependent-fragment checker and Rable's
SMT-based MIR verification is established by this check.
