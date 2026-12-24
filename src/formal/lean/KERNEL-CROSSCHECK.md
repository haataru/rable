# Dependent proof-kernel comparison

[`KernelModel.lean`](KernelModel.lean) contains a second, separate Lean model
for Rable's explicit dependent-term checker. It does **not** import
[`RableModel.lean`](RableModel.lean) or the Rable implementation. Each
definition or proof was written locally using ordinary typed lambda terms,
dependent pairs, equality elimination, natural number elimination and
computation rules. No other verifying compiler or theorem source was copied.

## Reproduce

Use the pinned official Lean 4.19.0 binary distribution. From the repository
root, after building the CLI:

```sh
cargo build --locked -p rable-cli
../src/formal/lean/check-kernel.sh --lean-only
../src/formal/lean/check-kernel.sh
```

Set `LEAN=/absolute/path/to/lean` and/or
`RABLE=/absolute/path/to/rable` to select explicit binaries. Both the Lean
compiler's diagnostics and the axiom reports are checked. **All 31
declarations must be axiom-free** in this model; unlike the more general
mathematical model, even Lean's standard optional axioms are not required
for these explicit terms. Warnings fail the run.

## Original statements paired with Rable proofs

The following pairs were reviewed independently for the same statement and
constructor/eliminator structure. Names are linked to the explicit
[`.rproof`](../../../rable/examples/proofs) files rather than automatically derived
from their contents. Here `A : Type` is Lean's type universe corresponding
to Rable's `sort 0` in these examples, and `B x` denotes a dependent type.

| Rable proof | Lean declaration and statement | Construction checked |
| --- | --- | --- |
| [dependent_identity](../../../rable/examples/proofs/dependent_identity.rproof) | `dependentIdentity : (A : Type) → (B : A → Type) → (x : A) → B x → B x` | Lambda abstractions return the indexed payload unchanged. |
| [dependent_composition](../../../rable/examples/proofs/dependent_composition.rproof) | `pointwiseComposition`: for `B C D : A → Type`, `f : (x : A) → B x → C x`, `g : (x : A) → C x → D x`, obtain `(x : A) → B x → D x`. | Explicit body `fun x b => g x (f x b)`. |
| [indexed_reflexivity](../../../rable/examples/proofs/indexed_reflexivity.rproof) | `indexedReflexivity`: for `B : A → Type`, `x : A`, `b : B x`, show `b = b`. | Equality reflexivity at the instantiated indexed type. |
| [dependent_transport](../../../rable/examples/proofs/dependent_transport.rproof) | `dependentTransport`: for `B : A → Type` and `e : a = a2`, obtain `B a → B a2`. | Equality transport via explicit `Eq.ndrec` and a dependent family. |
| [sigma_second](../../../rable/examples/proofs/sigma_second.rproof) | `sigmaProjectSecond`: for `p : Sigma B`, obtain `B p.1`. | Dependent projection `p.2`, not a plain unindexed component. |
| [sigma_beta](../../../rable/examples/proofs/sigma_beta.rproof) | `sigmaPairSecond`: for `a : A`, `b : B a`, show `(sigmaPair A B a b).2 = b`. | Pair formation followed by projection reduces to the original payload, so reflexivity suffices. |
| [nat_add_zero](../../../rable/examples/proofs/nat_add_zero.rproof) | `addRightZero : (a : Nat) → addRight a 0 = a`. | Definitional reduction of the Nat eliminator's zero case. |
| [nat_zero_add](../../../rable/examples/proofs/nat_zero_add.rproof) | `addLeftZero : (n : Nat) → addRight 0 n = n`. | Explicit Nat elimination, reflexivity at zero, and equality transport of the induction hypothesis through successor. |
| [beta_conversion](../../../rable/examples/proofs/beta_conversion.rproof) | `betaSuccessor : (fun n : Nat => n) (Nat.succ 0) = Nat.succ 0`. | Beta reduction followed by reflexivity. |

The addition definition in these comparisons is precisely

```lean
def addRight (a b : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) a (fun _ ih => Nat.succ ih) b
```

It recurses on the second argument. Therefore `addRight a 0 = a` is
judgmentally true, while `addRight 0 n = n` requires induction for arbitrary
`n`. The latter proof explicitly applies Nat elimination with motive
`fun n => addRight 0 n = n`, and its successor proof transports reflexivity
along the induction hypothesis. This is the same arithmetic recursion and
induction principle encoded in the paired Rable proofs, without invoking
a previously proved addition lemma.

## Additional Lean examples

The 31 declarations include the nine mapped above as well as:

- Ordinary and dependent identity; dependent composition in which the return
  family is indexed by the first function's result.
- Sigma construction, both projections, both pair-reduction laws, and a
  family of reflexivity witnesses indexed by Nat. Lean's `PSigma` is used for
  the latter because its equality lives in `Prop`.
- Reflexivity and equality transport, symmetry, congruence, transport along
  reflexivity, and a Nat-specific equality motive.
- Nat successor reduction and a second induction proof of reflexivity.
- Closed beta reduction plus open-binder beta examples that distinguish an
  outer variable from a newly introduced variable.
- A proof of `¬ (0 = Nat.succ 0)` via Nat no-confusion.

The script also checks that Rable rejects the five intentionally invalid
examples: wrong reflexivity, ill-typed pair, self-typing universe, free
variable, and proof hole. These are rejection regressions, not five valid
Lean theorem counterparts. The wrong-reflexivity mathematical assertion
is explicitly refuted by `zeroNotSuccessor`.

## Verified result and claim boundary

On Lean 4.19.0 (x86-64 Linux, commit `6caaee842e94`):

- 31 declarations elaborated and kernel checked, each reporting
  **no axiom dependencies**.
- Nine explicitly supplied Rable proofs accepted.
- Five malformed or ill-typed Rable proofs rejected with the expected
  diagnostics.

This comparison provides evidence that selected independently authored proof
examples have matching mathematical content and are accepted by their
respective checkers. It does **not** prove that the two calculi are identical.
Lean has its own hierarchy of sorts and a special `Prop` universe; Rable's
experimental checker uses explicit predicative universes and homogeneous
equality, with no claimed equivalence to all of Lean's judgmental equality
or proof irrelevance. The base universe notation is shifted in this
statement-level translation (`sort 0` is compared with Lean `Type`). A
Lean `def` returning a type is kernel checked just as a theorem proof is,
but it is not itself a proposition.

There is no implementation of a general Rable-to-Lean translator, no
extraction of checked proof terms from one system into the other, no proof
that the Rust proof kernel is sound or complete, and no implication that
Rable's SMT MIR verification is certified by this proof kernel. The
[`RableModel`](RableModel.lean) mathematical cross-check remains a separate
experiment. No equivalence to AnTT or to any external verifying compiler
is asserted.
