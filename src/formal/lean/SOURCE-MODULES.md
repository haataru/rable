# Independent source module namespace model

`SourceModuleModel.lean` checks 26 mathematical statements in the Lean
4.19.0 kernel. No unfinished proofs, postulated custom axioms, or copied
compiler implementation are used. The theorem-report runner allows only
Lean's standard logical dependencies.

The symbol model is the pair (full lexical module path, item name); equal
final spellings in different paths are **not** equal identities. The
abstract byte-token mangling frames each component with its length.
Induction on component lists proves framing injectivity; decomposition
of the final item proves full symbol injectivity. Root names occupy a
separate modeled namespace from generated child keys. This captures the
intended collision-free scheme under the separate assumptions that the
Rust renderer encodes each length unambiguously, preserves complete
component bytes, and source identifiers cannot inhabit the reserved
generated prefix. The model does not itself prove the Rust string
renderer or parser implements these assumptions.

A catalog is a finite list with unique canonical identities. The lookup
proofs establish exact identity, completeness given membership, and
invariance under arbitrary permutations of that catalog. The visibility
model permits same-module private items and public cross-module items,
rejects private cross-module access, and cannot resolve missing items.
The alias model associates a spelling with a canonical symbol after
visibility and collision checks; inserting it preserves all other
spellings and cannot capture an already-resolved lexical binder.
Nearest-binder and unrelated-binder index shifts are checked separately.

The tiny linked expression model supports literals, bound de Bruijn-style
indices, unary calls, addition, and let bindings. A structural induction
establishes that identity renaming commutes with evaluation when the
renamed global environment denotes the same function for each canonical
identity. A concrete witness demonstrates why collapsing distinct module
identities to the unqualified spelling is unsound; an arbitrary-argument
composition theorem and observation at 10 give the distinct-wrapper
fixture's expected 23. This is a semantic property of the abstract
renaming model, not an automated proof of the complete Rable compiler.

## Cross-checks

| Paired multi-file project | Expected result |
| --- | --- |
| `distinct/main.rb` | distinct same-name private functions; aliases and local binding; validated return 23 |
| `nested/main.rb` | nested generic record/function and enum aliases; validated return 42 |
| `private/main.rb` | cross-module private item rejected |
| `unknown/main.rb` | nonexistent item rejected |
| `duplicate_alias/main.rb` | ambiguous alias rejected |
| `false_contract/main.rb` | false imported helper postcondition refuted; caller not admitted |

After the source module implementation is integrated:

```sh
cargo build --locked -p rable-cli
../src/formal/lean/check-source-modules.sh
```

The independent model can be checked now with
`../src/formal/lean/check-source-modules.sh --lean-only`. The real compiler
fixture checks run verification and, where admitted, validation against
both native execution and the decoded ELF model. Filesystem loading,
canonical path containment, source offsets, generic specialization,
actual resolution and module contract translation are implementation
properties and need their own tests. The Lean model does not certify
these components or convert arbitrary Rable source to Lean terms.

The full integrated check has passed: 26 Lean declarations, two validated
projects and four expected rejections. An independent integration audit
also found and fixed capture of imported root nominal types by generic
binders after flattening, with actual source and native regressions.
