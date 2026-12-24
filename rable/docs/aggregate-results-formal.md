# Independent aggregate-result mathematical cross-check

[`../src/formal/lean/ReturnedAggregateModel.lean`](../../src/formal/lean/ReturnedAggregateModel.lean)
is an original, separately written Lean model of selected mathematical
properties of pure returned values. It compares with the supported
[aggregate return design](aggregate-results-design.md) at the level of finite
values and postconditions, not through an extracted MIR or native ABI proof.

## Reproduce

With the pinned official Lean 4.19.0 binary, from the workspace root:

```sh
cargo build --locked -p rable-cli
../src/formal/lean/check-aggregate-results.sh --lean-only
../src/formal/lean/check-aggregate-results.sh
```

Set `LEAN=/absolute/path/to/lean` and/or `RABLE=/absolute/path/to/rable` to
choose explicitly installed binaries. The script rejects any Lean warning,
unexpected axiom, missing theorem report, failed expected proof, wrong
observable output or failure to refute a negative fixture.

## Theorems and corresponding rules

Lean models fixed arrays as `Fin n → Int`. A `Fin n` index already contains
its mathematical range evidence; real Rable indexing has a separate
definedness/bounds obligation. A record is a heterogeneous product
`PairValue` with integer and Boolean fields. A pure returned value cannot
expose or alias a hidden result slot in this model; real compiler code must
implement that property.

| Lean statements | Independent mathematical property |
| --- | --- |
| `copyFixed_projection`, `copyFixed_identity` | Returned array copy preserves each element and the whole mathematical value. |
| `replace_copy_selected`, `replace_copy_unselected`, `returned_copy_independence` | Replacing one element in a copy returns a new mathematical value; all other elements agree with the source, and the original projection still agrees with it. |
| `empty_copy`, `empty_fixed_unique` | A fixed zero-length result has no inhabitants of its index type and all such purely functional arrays are equal. |
| `pair_array_posts`, `make_pair_verified` | For every mathematical input on the specified representable domain, constructing a pair returns exact element values and its checked increment fits signed 64-bit representation. |
| `direct_index_fixture`, `copy_fixture` | Two closed mathematical observations of returned and copied arrays are 5 and 14 respectively. |
| `record_make_posts`, `record_copy_identity`, `record_recompose_posts`, `record_recompose_bounds`, `record_return_composition` | Constructing a heterogeneous record preserves the declared fields; copying preserves its nominal product value; recomposing increments one field without changing the Boolean field, and on the stated domain the increment fits i64. |
| `record_copy_fixture`, `direct_record_fixture` | Closed record-copy and nested direct projection observations are 17 and 6. |
| `collect8_posts`, `collect8_independent_results` | For all eight mathematical arguments, the ordered eight-element returned value preserves all arguments in their corresponding indices; two independently computed returned arrays give the fixture result 78. |
| `invalid_array_post`, `invalid_record_post` | At x=1 the checked array's second element is 2, not x; the returned record's field x can be 2, not the falsely claimed 1. |

We separately establish that the pure result's expected values are
representable where modeled. We do not infer correct runtime representation
or the exact number of stack writes from these abstract functions.

## Paired actual compiler observations

The fixture directory is
[`../src/formal/lean/fixtures/aggregate-results/`](../../src/formal/lean/fixtures/aggregate-results/).
The two independently implemented checkers accept/refute statements in the
corresponding cases, and the actual Rable CLI additionally compares the
MIR result with the decoded ELF's full return argument and the real Linux
process exit.

| Rable fixture | Paired independent property | Verified result |
| --- | --- | --- |
| [direct_index.rb](../../src/formal/lean/fixtures/aggregate-results/direct_index.rb) | `make_pair_verified`, direct returned-call indexing | 5 |
| [copy_array.rb](../../src/formal/lean/fixtures/aggregate-results/copy_array.rb) | Copy/update independence | 14 |
| [empty_array.rb](../../src/formal/lean/fixtures/aggregate-results/empty_array.rb) | Zero-length array result | 0 |
| [record_copy.rb](../../src/formal/lean/fixtures/aggregate-results/record_copy.rb) | Record recomposition and independent copy | 17 |
| [direct_record.rb](../../src/formal/lean/fixtures/aggregate-results/direct_record.rb) | Nested returned record passed to a helper then projected | 6 |
| [wide_abi.rb](../../src/formal/lean/fixtures/aggregate-results/wide_abi.rb) | Eight ordered returned elements and two independent call results | 78 |
| [bad_array_post.rb](../../src/formal/lean/fixtures/aggregate-results/bad_array_post.rb) | Incorrect aggregate-index postcondition | Refuted, x=1 |
| [bad_record_post.rb](../../src/formal/lean/fixtures/aggregate-results/bad_record_post.rb) | Incorrect aggregate-field postcondition | Refuted |

The wide native fixture passes eight ordinary scalar arguments and an
additional compiler-generated hidden result pointer, crossing the six
register argument positions of x86-64 System V. Its two returned aggregate
values are used afterward. Successful strict validation confirms that these
actual compiled observations agree; the Lean theorem **only** establishes
the mathematical order of the eight returned elements and their expected
observed sum. It does not specify or prove the machine calling convention,
slot lifetime, alias behavior, stack bounds, ABI preservation, or memory
safety of the emitted instructions. A zero-length array is legal; an empty
nominal record is outside the supported language.

## Checked baseline and trusted assumptions

The suite passed on official Lean 4.19.0 (x86-64 Linux, commit
`6caaee842e94`, Release). All **22 original theorem statements** elaborated
and were kernel checked. The axiom reports contain no unfinished proof
placeholder or custom axiom, only a subset of the standard Lean dependencies
`propext`, `Quot.sound`, and `Classical.choice`, or no axioms at all.
The independent compiler cross-check passed all six positive native
observations and both negative refutations with a freshly built Rable CLI.

These are independently phrased finite-value theorems and observed compiler
fixtures, not a certificate for every aggregate-return VC, not a
machine-checked proof of the Rust compiler or its ABI, and not a proof of
equivalence to AnTT. The general correspondence between arbitrary MIR,
the SMT emitter, and Lean remains outside this model.
