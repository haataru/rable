# Independent lexical slice mathematical cross-check

[`../src/formal/lean/LexicalSliceModel.lean`](../../src/formal/lean/LexicalSliceModel.lean)
defines original finite-array and half-open interval mathematics for the
[lexical slice design](lexical-slices-design.md). It is independent of the
Rust compiler, not extracted from Rable's MIR and not a proof of its
ownership implementation.

## Reproduce

From the `rable/` Cargo workspace with the pinned official Lean 4.19.0 distribution:

```sh
cargo build --locked -p rable-cli
../src/formal/lean/check-lexical-slices.sh --lean-only
../src/formal/lean/check-lexical-slices.sh
```

Set `LEAN=/absolute/path/to/lean` and/or `RABLE=/absolute/path/to/rable`
to select binaries. The script requires exactly 19 Lean theorem reports,
rejects warnings and unexpected axioms, and separately checks the expected
concrete compiler outcomes.

## Mathematical model

A backing array is a mathematical function `Fin n → Int`. A slice descriptor
stores natural offset and length with evidence `start + len ≤ n`.
A valid half-open interval `lo..hi` captures the offset and computes
`hi - lo`. Its logical index must be smaller than its captured length
before it is converted to a backing-array index.

| Lean statements | Independent property |
| --- | --- |
| `captured_length`, `captured_end` | Valid half-open intervals capture their length and recover their original exclusive endpoint. |
| `physical_bound`, `checked_u64_addition` | Given index < captured length, start+index is within the backing array and representable as u64 when the backing length is representable. |
| `outside_slice_inside_backing` | Backing-array bounds do not imply logical slice bounds: index 2 of slice 1..3 is invalid even though physical position 3 is in a four-element backing array. |
| `shared_read_relation`, `checked_read_valid`, `checked_read_invalid` | Valid shared reads equal the mapped backing element; out-of-slice reads have no result. |
| `empty_slice`, `empty_read_rejected` | Equal endpoints construct an empty slice; no read at any index is accepted. |
| `saved_offset_length` | Captured offset and length are independent values, unaffected by replacing source endpoint values. |
| `selected_write`, `physical_injective`, `unselected_slice_write`, `outside_interval_write_unchanged` | A valid slice update changes exactly the selected backing element; other slice indices and backing indices outside the interval retain their prior value. |
| `shared_snapshot_fixture`, `exclusive_write_fixture` | Concrete shared snapshot and interior write yield observed mathematical sums 60 and 28. |
| `out_of_slice_fixture`, `invalid_interval_fixture` | Concrete out-of-slice index is rejected and reversed interval 3..2 cannot satisfy ordered bounds. |

All 19 theorem declarations were elaborated and kernel checked with official
Lean 4.19.0 (x86-64 Linux, commit `6caaee842e94`, Release). Reports list no
unfinished proof or custom axiom, only dependencies from the standard Lean
basis or none at all.

## Paired source fixtures

The [fixture directory](../../src/formal/lean/fixtures/lexical-slices/) contains
three positive and two negative programs. Full validation is required on
the integrated compiler revision.

| Fixture | Independent expectation |
| --- | --- |
| `shared_snapshot.rb` | Captured offset/length survive changing source endpoint variables; projected values and backing read produce 60. |
| `exclusive_write.rb` | An exclusive interior write updates its selected backing element without changing the others; after scope release the backing sum is 28. |
| `empty_slice.rb` | Equal endpoints produce an empty shared slice, observed result 0. |
| `out_of_slice.rb` | Index 2 of logical slice 1..3 is illegal despite physical index 3 being in the backing array; refuted bound with i=2. |
| `invalid_interval.rb` | Reversed interval lo=3, hi=2 violates borrow bounds; refuted bound. |

The full script verifies, validates real native/decoded ELF and MIR results
for the positives, and requires concrete refutations for the negatives.
The Lean-only result establishes independent mathematical facts, not that
the integrated compiler already passed these fixture checks.

## Claim boundary

The Lean model is pure: its update produces a mathematical function with
the specified changed element. This proves which element changes, not
that the Rust borrow checker, lexical alias/lifetime rules, source
evaluation order, compiler representation, proof erasure or machine writes
are sound. Captured interval bounds are explicit assumptions proved from
ordered endpoints, never inferred merely from a backing index. Rable's
actual checked range arithmetic, conservative whole-owner conflicts,
definedness in specifications and emitted execution require separate
implementation checks. No general memory-safety proof or AnTT equivalence
is claimed.
