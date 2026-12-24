# Independent compositional record layout model

`../src/formal/lean/CompositionalRecordModel.lean` defines mutually recursive,
finite value and ordered field-list trees with abstract nominal and
scalar-kind identities. It independently computes recursive word counts
and flattened scalar words, in declaration order. The model has no
machine pointers or padding. Its integers are mathematical words,
not a proof of machine-width encoding.

Thirty original theorems are checked with Lean 4.19.0 (commit
`6caaee842e94`, warnings as errors). Each reported axiom dependency
is absent or drawn from `propext` and `Quot.sound`. The statements include:

- Recursive word counts equal the length of flattening, and field-list
  concatenation preserves both the sequence of words and summed widths.
- A child starts at the word count of preceding fields and fits
  within the parent's words. Distinct ordered child intervals do not
  overlap. Taking exactly the child's recursive width after dropping
  its prefix offset returns its flattening; this also works one level
  deeper with a summed nested offset.
- Record depth strictly exceeds each child depth; a child inherits
  a parent's word budget. A hidden aggregate-result pointer consumes
  one additional argument word, so a fully occupied 32-word argument
  budget cannot also carry that pointer.
- Recursively reconstructing a copy produces the same mathematical
  value, width and projections. Identical flattened words alone do
  not imply the same nominal or scalar-kind identity.
- In a pure constructor-order model, an earlier nested value
  snapshot survives a later effect and is assembled in declaration
  order. Concrete examples cover a multi-module generic child,
  deep copy, a nested eight-word return and this ordering distinction.

The model allows finite arbitrary ordered trees; real source layout
admission additionally excludes recursive nominal-by-value layouts,
unsupported field types and empty or oversized records. It does not
prove that source name resolution, specialization, compiler layout
validation, ABI lowering or machine execution enforce these laws.
The model's evaluation-order observation is about pure value state,
not a proof of the Rust compiler's ownership checker.

## Paired source regressions

```sh
LEAN=/path/to/lean bash ../src/formal/lean/check-compositional-records.sh --lean-only
```

With the integrated compiler, run:

```sh
cargo build --locked -p rable-cli
LEAN=/path/to/lean RABLE=/absolute/path/to/target/debug/rable \
  bash ../src/formal/lean/check-compositional-records.sh
```

Three positive programs require actual MIR, decoded ELF full-return
and native Linux agreement: nested records with a concrete generic
child and helper across multi-file module aliases (53), a nested
constructor capturing the earlier value before a later exclusive
mutation (29), and a returned eight-word nested record crossing the
register/stack argument boundary (8). The multi-file entry is also
compiled to the existing closed freestanding object ABI, inspected
for ELF64 and sole global defined text export, linked to a simple
hosted C caller and observed to return 53. This is not a boot or C
aggregate interoperability claim.

Negative fixtures require rejection of a wrong nominal type despite
identical shape; self/mutual layout cycles; missing/duplicate fields;
contained references, record arrays and sums; word, depth and ABI
budget violations; and a refuted nested-field postcondition with a
concrete field-labelled input witness. The syntax crate successfully
parses all 18 source files before semantic admission.

The full integrated check passes: thirty Lean theorems, three native
full-return validations, one hosted closed-entry object and twelve
rejections. An additional independent regression exercises an exact
32-word mixed nested-record and shared/exclusive-slice ABI and rejects
the 33-word variant.
