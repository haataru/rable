# Independent owned scalar-array field and bounded queue model

`../src/formal/lean/OwnedRecordArrayModel.lean` describes a finite record extent
as prefix words, contiguous scalar array cells and suffix words. The
whole extent must have between one and 32 words. The field itself may
be empty. All indices into a finite mathematical value are represented
by `Fin n` with a proof of the corresponding range.

Thirty-one original Lean theorems check under Lean 4.19.0 (commit
`6caaee842e94`, warnings as errors). Printed dependencies are absent
or drawn from `propext` and `Quot.sound`. They establish:

- Relative array indices map injectively to physical owner slots
  inside the total extent and 32-word cap. A physical position
  somewhere in the parent is not evidence that the relative index
  is in the array. Empty fields have no relative index, and an
  all-zero-word record is excluded by the extent premise.
- Flattening independent enclosing siblings and array cells produces
  an exact projected array; updating one relative cell and flattening
  is exactly the same as updating the corresponding physical slot in
  the flat owner. Other active cells, outside siblings and earlier
  mathematical snapshots are preserved. Empty arrays flatten
  independently of their vacuous cell denotation.
- Right-hand-side results are captured before an effectful index
  computation observes the new abstract state. The concrete sequence
  reads old value 2, changes state to 9, then selects relative index
  1 and changes state to 10, preserving the captured value 2.
- For a fixed-capacity queue, the one-wrap slot calculation is bounded
  for valid head and offsets. Distinct live offsets map to distinct
  slots; appending at a valid free tail preserves previously enqueued
  cells, and moving the head shifts the remaining logical order
  without moving stored elements. Full enqueue and empty peek are
  rejected by the abstract queue gate. A concrete wrap starting at
  head 3 of capacity 4 preserves FIFO values 11, 22, 33, 44 (sum 110).

This mathematical model assumes well-formed extents and exactly
representable scalar slot values; it does not prove source layout
checking, alias/lifetime rules, arithmetic machine code, native ABI
or pointer safety of the Rust compiler. The queue is a finite owned
value, not concurrent, lock-free or heap-backed storage. The
assignment-order model has abstract state effects, not arbitrary
external memory.

## Paired source regressions

```sh
LEAN=/path/to/lean bash ../src/formal/lean/check-owned-record-arrays.sh --lean-only
```

With the integrated compiler, including the scalar object ABI:

```sh
cargo build --locked -p rable-cli
LEAN=/path/to/lean RABLE=/absolute/path/to/target/debug/rable \
  bash ../src/formal/lean/check-owned-record-arrays.sh
```

Five ordinary positive programs require actual MIR, decoded ELF
full-return and native Linux agreement: a multi-file bounded queue
with wrap-around, full and empty cases and FIFO observation (110);
nested indexed replacement preserving enclosing cells and a prior
copy (79); effectful RHS before index (30); zero-length field and
whole empty-array replacement (0); and complete owned subarray
replacement (42). The queue deliberately uses `count` as its
occupancy field; `.len()` remains the built-in array length syntax.
The selected root queue observation is also checked with the
zero-argument scalar object ABI and a hosted C two-word return
caller, requiring status 0 and value 110.

Negative fixtures require rejection of relative and signed bounds,
zero-length indexing, wrong field extent or element type, zero-word
record, over-cap layout, nested arrays or arrays of records, immutable
or forbidden loaned roots, and refutation of an incorrect nested
old-field postcondition with a labelled input witness.

The full integrated check passes: 31 Lean theorems, five verified native
full-return observations, one actual hosted scalar-object observation
and twelve expected rejections. The separate real FIFO example also
passes native and hosted tests of wrap-around, full/empty and exact
logical order and physical frame.
