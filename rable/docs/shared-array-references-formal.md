# Independent shared fixed-array reference model

[`../src/formal/lean/SharedReferenceModel.lean`](../../src/formal/lean/SharedReferenceModel.lean)
defines original mathematical observations for pure shared fixed-array
reference parameters. The model is separate from the Rust compiler and
[shared-reference design](shared-array-references-design.md). It is not
a proof of the ownership checker, native pointer validity or correctness
of the new internal ABI.

## Reproduce

With pinned official Lean 4.19.0, from the integrated workspace root:

```sh
cargo build --locked -p rable-cli
../src/formal/lean/check-shared-refs.sh --lean-only
../src/formal/lean/check-shared-refs.sh
```

Set `LEAN=/absolute/path/to/lean` and `RABLE=/absolute/path/to/rable` to
choose installed binaries. The script checks exactly 16 Lean theorem reports
with warnings rejected and a fixed allowed axiom basis, then independently
checks the concrete Rable examples.

## Mathematical statements

`Fixed n = Fin n → Int` models a finite mathematical array. A shared
reference denotation contains that array's immutable observable contents,
not a raw address. Forwarding preserves the denotation, and dereferencing
observes the same finite value. A checked read from the reference requires
the mathematical index to lie in its fixed shape.

| Lean statements | Independent property |
| --- | --- |
| `share_referent`, `share_read_exact` | Sharing an array retains the referent and preserves its observed elements. |
| `checked_read_valid`, `checked_read_invalid` | Checked indexing returns the corresponding element for a valid finite index and no value for an out-of-range index. |
| `forwarded_referent`, `forwarded_read` | Forwarding a shared reference preserves its immutable referent and reads. |
| `shared_alias_pair` | Two shared-reference arguments denoting the same owner observe the owner's associated elements. |
| `read_preserves_referent`, `read_preserves_owner`, `copy_of_referent` | Pure read operations preserve mathematical contents; an explicit value copy has the same observed element. |
| `exact_shape_denotation`, `incompatible_fixture_shape` | The denotation's length is indexed by the original shape; lengths three and four are unequal. |
| `direct_fixture`, `alias_forward_fixture`, `large_fixture` | Concrete expected observations of a direct read, aliased forwarded reads plus an owner read, and a 20-element array are 3, 13 and 20. |
| `out_of_bound_fixture` | Index four of a four-element array has no checked result. |

All 16 theorem declarations elaborated and were kernel checked using
official Lean 4.19.0 (x86-64 Linux, commit `6caaee842e94`, Release).
The reports contain only standard Lean `propext` dependencies or no axioms at
all. No unfinished proofs or custom axioms are admitted.

## Paired source fixtures

The [fixture directory](../../src/formal/lean/fixtures/shared-refs/) contains
the following intended observations:

| Rable fixture | Independent expectation |
| --- | --- |
| `direct_read.rb` | A direct shared borrow at a call site, valid indexing in a helper and immutable referent entry postcondition, scalar result 3. |
| `alias_forward.rb` | A lexical shared loan is forwarded and reused as two shared arguments, with subsequent owner read, result 13. |
| `large_array.rb` | A 20-element array is passed through one conceptual shared reference, fixed length observed and last element read, result 20. |
| `bad_shape.rb` | Passing a three-element array where a four-element reference is expected is rejected at MIR lowering. |
| `out_of_bound.rb` | Index four in a four-element shared referent is refuted with i=4, not merely unsupported. |

The full script verifies all positive source cases, checks exact MIR,
full decoded ELF and native process observations, and requires the expected
two negative outcomes. Its full run on the integrated revision remains
necessary to establish actual compiler results.

## Claim boundary

The Lean carrier is mathematical integer data, not a byte buffer or
pointer, and does not model actual native layout or element representation.
`Shared n` deliberately has no writable memory operation. This models what
a shared reference denotes during a pure read-only invocation, not the
implementation's enforcement of aliasing, ownership, lexical scope,
absence of pointer escape, or its ABI. The length-indexed type proves
mathematical indexing facts, not that Rust lowering or native execution
correctly constructs the referent. The implementation and the native test
harness still require their own evidence. This is not a general
memory-safety proof or AnTT equivalence.
