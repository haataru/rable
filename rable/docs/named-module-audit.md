# Named proof module independent integration audit

The public test suite in [Tessera's named module tests](../../tessera/tests/surface_modules.rs)
checks literal named source modules against independently chosen theorem
statements. Accepted returned declarations are *rechecked individually* by
the closed kernel, using only the elaborated `Term` value and type, without
a module environment. This tests that global reuse does not introduce any
open assumptions. Two scope tests compare the returned de Bruijn syntax
directly to the independently constructed expected tree.

| Group | Cases |
|---|---|
| Scope | Nested lexical shadowing; binder domain resolves in preceding environment; global alias unaffected outside binder; nearest binder wins |
| Transparent definitions | Closed functions expanded beneath new binders; theorem reuse preserves value rather than type; each module starts from an empty environment |
| Dependent terms | Abstract family composition, polymorphic identity, Sigma construction and projections, generic transport, Nat induction with a transported hypothesis for zero-plus |
| Invalid declarations | Forward/self/mutual reference, recursive function, unknown identifier, attempted holes/imports, invalid unused definition and theorem, equality/term mismatch, self-universe, explicit numeric variable |
| Grammar and diagnostics | Duplicate or reserved names, invalid identifier bytes, extra/missing structure, source offsets for malformed or unbound names, declaration name on kernel errors |
| Limits | Compact name-based duplication graph exhausts retained expanded-node budget rather than silently accepting; nested expansion exhausts depth budget; zero fuel is inconclusive |

In the reviewed implementation the parser bounds the source/tree before type
elaboration. Binder domains are elaborated before pushing the binding, and
lookup selects the nearest lexical binder before the map of prior closed
values. Global expansion is charged before cloning. The module driver checks
each explicit type and value with the empty-context kernel before inserting
that value into the global environment. The environment and returned
declarations are charged separately against an aggregate budget. No
declaration is admitted just because unused by later theorems.

These checks support the intended admission boundary for the named surface
but do not prove consistency, normalization, implementational correctness
or semantic equivalence with Lean. No explicit kernel proof certificate is
yet consumed by MIR verification or native generation.

Reproduce from the repository root:

```sh
cargo test --locked --manifest-path tessera/Cargo.toml --test surface_modules
cargo clippy --locked --manifest-path tessera/Cargo.toml --test surface_modules --no-deps -- -D warnings
```

Ten integration tests passed at this audit.
