# Dependent kernel independent checks

The integration tests in [Tessera's kernel test suite](../../tessera/tests/kernel.rs) are constructed
with explicit public `Term` constructors and checked against types chosen
independently of the implementation's inference/normalization helpers.
The relevant binder domains are written in their preceding context; variable
indices in the body are calculated after all intervening binders.

| Test group | Independent typing/normalization obligation |
|---|---|
| Universes | `Sort i : Sort (i+1)`, max-universe Pi/Sigma, no cumulative coercion |
| Dependent application | Composition returns `C(f x)`, identity returns an arbitrary indexed type, family application specializes by beta |
| Sigma | Second projection of a dependent pair has its codomain instantiated with the first projection |
| Nat elimination | Step has `P n -> P (succ n)`, base has `P zero`, zero/successor computation preserves the result type |
| Neutral recursion | Addition over an unknown Nat remains neutral; induction along it establishes zero-plus with a genuine transport step |
| Equality | Reflexivity requires endpoints of the annotated type, including an indexed type family; transport changes precisely the destination index |
| Generic transport | Abstract `A : Sort 0`, `P : A -> Sort 0`, equality of `a,b : A` and evidence of `P a` produce evidence of `P b` |
| Binder conversion | Under `y`, substituting it into `λ x. λ z. x` yields `λ z. y`, not `λ z. z`; lookup of older dependent evidence preserves its original subject |
| Negative terms | Malformed motives, wrong induction step, mismatched equality endpoints and transport arguments, unbound variable, nonfunction application, ill-formed pair |
| Resource limits | Node/depth/fuel bounds and illegal universe limits never admit a theorem |
| Parser | Exact single theorem; reject missing/trailing/unknown constructors and invalid integer indices |

Corresponding original mathematical statements are present in
`../src/formal/lean/KernelModel.lean`, notably dependent composition, Sigma
projection, equality transport, indexed reflexivity and addition induction.
Their statement-level comparison is useful but not a proof of implementation
equivalence: Lean uses its own calculus, representation and reduction rules.
The additional checks do not prove normalization, consistency or soundness of
the Rust implementation, and do not yet justify admitting executable MIR
or native machine code through the explicit kernel.

From the repository root, reproduce with `cargo test --locked --manifest-path tessera/Cargo.toml --test kernel` (11 grouped tests).
