# Independent generic-function mathematical cross-check

[`../src/formal/lean/GenericFunctionModel.lean`](../../src/formal/lean/GenericFunctionModel.lean)
contains an original mathematical model of polymorphic functions and finite
bound-type substitution. It is separate from the Rust preprocessing pass
described in [generic-functions-design.md](generic-functions-design.md).
The model does not read or translate Rable source or MIR.

## Reproduce

Use the official Lean 4.19.0 binary pinned by `../src/formal/lean/lean-toolchain`.
From the `rable/` Cargo workspace:

```sh
cargo build --locked -p rable-cli
../src/formal/lean/check-generic-functions.sh --lean-only
../src/formal/lean/check-generic-functions.sh
```

Set `LEAN=/absolute/path/to/lean` and/or `RABLE=/absolute/path/to/rable` to
choose installed binaries. The script checks exactly 17 Lean theorem
reports with warnings rejected and a fixed allowed axiom basis; the full
run checks concrete source fixtures separately.

## Mathematical statements

Lean's `Type` permits polymorphic function definitions. The model's
`identity`, `identityTwice`, `compose`, `makeBox`, and `swapPair` are
specific mathematical implementations. Their proofs quantify over arbitrary
Lean types. **This does not make a Rable generic function universally
verified.** Rable's design verifies each used concrete instantiated function
with its actual types and contracts.

The separate `Shape n` model has explicit integer-width/Boolean labels,
parameters indexed by `Fin n`, and mathematical box/product structure.
`instantiate env` recursively substitutes scalar labels from a finite
environment, producing a closed `Shape 0`. `Interpret env` maps each scalar
label to its mathematical carrier and each box/product to its corresponding
Lean type. The substitution theorem proves the interpreted type is
unchanged when first substituting all bound parameters rather than using
the environment directly.

| Lean statements | Independent property |
| --- | --- |
| `identity_contract`, `identity_twice_contract`, `composition_contract` | Explicit polymorphic identity and composed functions satisfy the expected application equations. |
| `box_result_contract` | A polymorphic box constructor stores exactly its argument. |
| `swap_result_contract`, `swap_twice` | Swapping a product exchanges both types and values; swapping twice recovers the original mathematical product. |
| `type_substitution` | For every finite parameter environment and modeled type shape, interpreting after closed substitution equals interpretation in the original environment. |
| `distinct_width_instances`, `repeated_instance`, `swap_concrete_type_order` | Explicit scalar constructor labels distinguish signed/unsigned instances, equal choices give repeated shape identity, and a swapped pair's argument order is preserved. |
| `identity_concrete_signed_bound`, `identity_concrete_unsigned_bound` | Identity on a mathematically representable i16/u8 value preserves its respective integer range. |
| `mixed_identity_fixture`, `nested_identity_fixture`, `swap_fixture`, `box_fixture` | Concrete mathematical observations are 7, 9, 7 with the Boolean field true, and 42 respectively. |
| `false_instance_witness` | A function returning its second argument refutes an identity-on-the-first contract on the i16 domain: x=1, y=2 is an explicit witness. |

All 17 proofs elaborated and were kernel checked with official Lean 4.19.0
(x86-64 Linux, commit `6caaee842e94`, Release). Reports contain no
unfinished proof or custom axiom, only a subset of the standard Lean
dependencies or no axioms at all. In this model, all integer width labels
interpret to the same mathematical `Int` carrier; representation checks
and distinct syntactic labels are modeled separately. The proofs do not
establish actual Rust mangling uniqueness, worklist behavior, name
resolution, generated layouts, or native ABI.

## Paired concrete Rable cases

The [fixture directory](../../src/formal/lean/fixtures/generic-functions/) contains
the following paired source programs. The full script requires both
verification and strict validation (MIR return, full decoded ELF result,
actual native process exit) for positive cases.

| Fixture | Independent expectation |
| --- | --- |
| `mixed_identity.rb` | Distinct i16 and u8 instances preserve values, then explicit widening and addition yield 7. |
| `nested_identity.rb` | A nested generic caller explicitly supplies a bound type parameter; concrete bool and i64 calls validate, with scalar result 9. |
| `swap_product.rb` | `Pair<i16,bool>` becomes `Pair<bool,i16>`, preserving the values in opposite fields and yielding 7. |
| `box_result.rb` | Generic function returns a concrete box by value; direct field projection yields 42. |
| `false_instance.rb` | Concrete i16 instance refutes its postcondition, with a replayed counterexample (the model has a fixed witness; the solver may choose another). |
| `owned_instance.rb` | A closed `Box<i64>` specialization returns the owned record; projecting the field yields 1. This is a concrete frontend/ABI regression, not an additional Lean theorem. |
| `unsupported_instance.rb` | A borrowed phantom type argument must be rejected before admission. |
| `recursive_instance.rb` | Recursive instantiation/call cycles must be rejected. |

The full script passed after merging the working generic MIR frontend
(revision `b2a718a`) and building a fresh CLI. All four positive cases
returned the listed values in MIR, the decoded ELF's full return argument,
and the actual Linux process exit. The false i16 instance was independently
refuted with replayed solver witness `x=0, y=1`; the aggregate type argument
and recursive call were rejected at MIR lowering. The fixed Lean witness
`x=1, y=2` demonstrates the same false contract, not the solver's choice.
The integrated revision should rerun the script after any frontend changes.
This case-level agreement does not prove that the generic MIR frontend
is implemented correctly for all programs.

## Claim boundary

The Lean theorems model explicit scalar type substitution and specific
polymorphic pure functions. They do not prove universal validity of
arbitrary Rable generic bodies, the adequacy of the actual contracts,
correct mangling of internal nominal identities, memory ownership,
termination of a compiler's preprocessing worklist, native code generation,
or equivalence of the two systems. The Rable frontend instantiates and
checks concrete functions; a Lean proof over arbitrary types is not a
certificate for the implementation of that frontend.
