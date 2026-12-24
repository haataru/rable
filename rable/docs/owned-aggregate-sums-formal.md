# Independent aggregate sum layout and guarded payload model

`../src/formal/lean/OwnedAggregateSumModel.lean` checks 38 original theorems under
Lean 4.19.0 (official Linux release, commit `6caaee842e94`).
It represents typed integer/Boolean leaves, empty owned arrays and recursively
concatenated product shapes. Array repetition accounts for the complete
element word count. Typed values encode to exactly their shape's word
length, and the recursively constructed inactive value encodes to all zeros,
including Boolean false, every nested record/array field and zero extent.

The absolute payload offset includes the tag, every preceding variant's
complete fields and preceding fields of the current variant. Theorems prove
exact flatten word count, disjoint ordered field and variant intervals,
the 32-word cap, and that hidden aggregate return storage counts an additional
ABI word. An interior field's exact guarded extraction recovers its
recursive typed encoding, not an overlapping variant or partial field.
The guard checks the expected tag even when the payload is zero width; a
different tag cannot produce an apparent valid empty value. Equal word
counts and zero extent do not make different tags equal.

A dependent typed match model selects the payload at its actual tag's shape;
the wrong tag returns no value. Copying an owned payload keeps its previous
value, and an earlier constructor argument snapshot is independent of later
effects. The equality gate checks exact nominal identity and scalar-only
fields; it rejects aggregate shapes, including a zero-word array. This
models the deliberately conservative equality boundary, not a proof that
general aggregate comparison would necessarily be unsafe.

The model abstracts finite integer leaf ranges, exact nominal shape
resolution and validation of packed values. Its projection theorems apply
to well-formed values produced by `pack` and calculated field offsets,
not arbitrary bytes. No theorem here establishes correctness of the Rust
MIR layout checker, SMT normalization, full source proof generation, ABI
lowering or native machine decoder; those have separate implementation tests.

Run the independent proof check:

~~~sh
LEAN=/path/to/lean-4.19.0/bin/lean bash ../src/formal/lean/check-owned-aggregate-sums.sh --lean-only
~~~

After compiler integration:

~~~sh
cargo build --locked -p rable-cli
LEAN=/path/to/lean-4.19.0/bin/lean bash ../src/formal/lean/check-owned-aggregate-sums.sh
~~~

The script requires all 38 theorem axiom reports with only standard Lean
axioms (`propext`, `Quot.sound`, `Classical.choice`) or none. All 18 source
fixture files parse. On feature base `47b5923`, three positive fixtures
independently verify and validate native/decoded ELF: snapshot order
(full result `0x8000000000000000`), exact 32-word hidden-return ABI (42),
and two distinct zero-width variants (42). The ten negative fixtures reject
inactive record/zero-array access, nominal or extent mismatch, equality of
aggregate sums, ABI or layout overflow, immutable match binding, unsupported
generic aggregate payload and a false postcondition with active fields in
its concrete counterexample.

The original multi-module record/array response program exposed a backend rejection of a legitimate verified program (missing proof for a check in an unreachable match arm). The preserved minimal scalar and aggregate cases reproduced this. The repair tracks exact proven-unreachable CFG blocks separately from individual check evidence during successful verifier traversal, including portable replay. Native code emits a trap ahead of all effects in such blocks, never grants absent check proofs, and continues structural validation. A missing proof in a visited block still rejects emission. The full runner now passes all six native/reference fixtures and rejects all ten negative cases. This is a checked local compiler regression, not a universal proof of native equivalence.
