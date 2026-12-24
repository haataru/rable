# Independent generic sum specialization and layout model

`GenericSumModel.lean` checks 39 mathematical theorems under Lean 4.19.0
with the standard logical basis only. The runner rejects unfinished
proofs, unexpected axioms, missing theorem reports and all Lean warnings.
The model is original and independent of Rable's Rust implementation.

* A specialization key pairs an entire template identity (module path,
  name, arity) with ordered concrete scalar arguments. Assignment of a
  successful key uniquely determines all those constituents, even where
  two instances have the same private ABI word count. Wrong arity fails.
* Typed generic Option and Result values map to concrete distinct variant
  tags with exact active payload, and canonical default values in
  inactive slots. Here defaults are explicit values of the parameter
  types; e.g. integer zero and Boolean false. Both encode/decode
  directions are established: encoding round-trips and a successful
  decode must reconstruct exactly its canonical original slot tuple.
  Malformed tags/noncanonical inactive fields reject. Different result
  variants have distinct tags even when payload values coincide.
* Projection yields only the active variant's typed payload. A two-arm
  exhaustive match always returns precisely the selected arm's
  function, for all inhabitants of the abstract generic type. Nat
  inequalities establish disjoint flattened payload ranges, strict
  tag separation, in-bounds offsets, and absence of a payload slot
  for a zero-field variant.
* Checked arithmetic and finite-list lookup models provide concrete
  success/error and present/absent contract cases. The fixture
  composition returns 42; a deliberately incorrect payload postcondition
  has a genuine mathematical witness.

The generic types in Lean are arbitrary types with decidable equality
where necessary, not a claim that Rable accepts non-scalar payloads. The
offset lemmas allow arbitrary length arithmetic in natural numbers, not
that the native backend supports arbitrary or recursive layouts. The
model does not verify the specialization renderer, parser, machine
integer representability, concrete solver, native ABI, or compiler.
These implementation properties must be checked separately. No proof
for an unspecialized executable template is admitted by this model.

## Compiler cross-check fixtures

| Fixture | Expected result |
| --- | --- |
| `option_result.rb` | Explicit generic constructors, predicates, projections and exhaustive matches; validated return 42 |
| `api/main.rb` | Multi-module Option/Result, renamed types, checked increment and lookup; validated return 42 |
| `nominal_mismatch.rb` | Different equal-width concrete nominal types reject |
| `wrong_accessor.rb` | Incorrect generic variant accessor identity rejects |
| `nonexhaustive.rb` | Missing match variant rejects |
| `false_payload.rb` | False concrete payload postcondition refuted |
| `wrong_arity.rb` | Incorrect type argument count rejected |
| `invalid_unused.rb` | Unused malformed generic declaration rejected |
| `audit_full_width.rb` | Full-width u64 payload and copied old value; native/decoded bits ffffffffffffffff, exit 255 |
| `audit_modules/main.rb` | Same bare enum name in distinct modules, alpha-renamed type binder and explicit aliases; return 42 |
| `audit_lazy_guard.rb` | Guarded mathematical payload projections and concrete success/error; return 42 |
| `audit_undefined_guard.rb` | Unguarded inactive payload refuted with exact named Err(false) witness |
| `audit_unused_match.rb` | Unused generic match with definitely incompatible concrete arms rejected structurally |
| `audit_bound_name.rb` | Bound scalar name cannot capture a nominal constructor |

Run `../src/formal/lean/check-generic-sums.sh --lean-only` for the standalone
mathematical check. After phase 21 is integrated, build Rable and run
the full script to verify actual compiler outputs and compare decoded
ELF and native observations on admitted fixtures. This is case-level
cross-checking, not a verified translation of source terms into Lean.


Unused generic function templates are checked structurally, not proved for
all scalar substitutions. Match arms with incompatible explicitly
concrete scalar arguments are rejected even in unused templates. Bound
arguments can agree upon specialization (e.g. separate parameters A and
B instantiated with the same scalar); these are checked at the actual
concrete instance rather than categorically rejected.
