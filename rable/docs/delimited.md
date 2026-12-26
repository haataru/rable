# Const-generic delimiter accumulation

[`delimited.rb`](../library/delimited.rb) extends the bounded line idea to
`Delimited<const N:u64>` with a caller-selected delimiter byte. It is an
ordinary, copyable value type:

```text
Delimited {
    bytes: [u8;N], used: u64,
    delimiter: u8, overlong: bool, ready: bool
}
```

All storage is initialized. `empty::<const N>(backing, delimiter)` clears the
supplied array and sets an empty state; no default-array syntax, allocation,
runtime handle, or external interface is needed. The compiler verifies
concrete specializations of the generic source under its current ordinary
array and aggregate ABI limits; this is not a claim that arbitrary capacities
are natively admitted.

- `feed` appends one non-delimiter byte if there is space; otherwise the first
  N bytes remain intact, and overlong stays set until reset.
- A delimiter sets ready, even for an empty sequence. It never uses capacity.
- `finish` emits a partial sequence exactly when there were data bytes.
  At zero capacity, non-delimiter input is indicated solely by overlong;
  EOS still emits that event. A completely empty EOF does not emit.
- `reset` consumes a ready event, retains delimiter choice, and clears both
  metadata and all storage. Feeding or finishing an already ready state
  violates the transition precondition. Resetting a non-ready state violates
  the reset precondition. Constructing a fresh empty value is always explicit.

Representation contracts require an in-bounds used length, overlong only at
capacity, no delimiter within the active prefix, zero padding, and no pending
event when adding/finalizing input. The fields are public ordinary values, not
unforgeable handles. The postconditions establish these invariants and exact
byte preservation outside the one appended position.

For a concrete example see [`delimited_example.rb`](../library/delimited_example.rb).
The [native checks](../tests/integration/check-delimited.sh) compare the
MIR/model/ELF result and one executable scalar object against a byte-string
model at capacities 0, 1, 3, 8 and 16 and delimiters 0, LF, comma and 255.
They check every possible next byte plus EOF at representative partial/full/
overlong lengths, actual multi-frame state transitions, and initialized/reset
buffers. Incorrect zero-capacity EOF, delimiter and reset assertions are
refuted before build.

The original fixed-size
[`line_accumulator.rb`](../library/line_accumulator.rb) remains source-compatible
for the existing temperature example; new applications can choose a capacity
and delimiter through this generic module. The tests exercise concrete native
specializations, not an arbitrary-stream theorem or an I/O implementation.
