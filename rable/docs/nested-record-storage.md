# Compositional owned metadata state

The local [storage-state example](../examples/nested-records/storage_state) is
a private bounded metadata subsystem, not a disk driver or allocator. It uses
nested records to keep related address, generation and counter fields together
instead of flattening them into unrelated scalar arguments.

- `types.rb` declares a `PageAddress`, a scalar generic `Stamp<T>`, a
  `PageMeta` containing both, counters, and a `PageState`.
- `transition.rb` verifies a metadata refresh and a public commit transition.
  It preserves address/slot and retry count, updates the modeled payload size,
  increments generation/write count only under explicit overflow bounds and
  sets valid/dirty flags. Nested current, result and old fields appear directly
  in contracts. `address_of` returns the nested address as another owned
  record.
- `main.rb` constructs a state, takes deep snapshots, replaces a whole local
  with the independently returned state, and proves both the original and new
  nested fields. The exported scalar `inspect(u32)` entry accepts all
  canonical u32 inputs, treating a logical size greater than 4096 as an
  ordinary rejected result rather than hiding a source precondition.

```sh
rable validate examples/nested-records/storage_state/main.rb
rable validate examples/nested-records/snapshot_order.rb
rable validate examples/nested-records/word_cap.rb
rable build-scalar-object examples/nested-records/storage_state/main.rb --entry inspect -o out/state.o
bash tests/integration/check-nested-records.sh target/debug/rable
```

The independent C harness calls only the documented scalar transport entry:
a valid input of 41 returns status 0 and value 42, 4096 returns 4097, a
representable but logically rejected size returns status 0/value 0, and a
noncanonical transported u32 word returns status 1/value 0. No C type is
declared for the private nested record layout. The internal call ABI recursively
flattens canonical scalar words, includes a hidden owned result slot for
aggregate return, and counts all words toward the existing 32-word argument
budget.

The `snapshot_order.rb` fixture explicitly captures a nested record in one
constructor field before a later field initializer mutates its original scalar
array. The resulting nested snapshot must not be changed by this mutation,
even though storage order differs from evaluation order. `word_cap.rb`
passes exactly 32 recursively flattened words to a scalar-returning helper and
observes the full 64-bit tail value; it also accepts precisely 31 words when the hidden returned-value slot is counted. The negative cases reject record cycles,
nominal mismatch, malformed nested fields, excessive nesting and flattening,
and a 32-word argument when a hidden returned-record slot would exceed the
private signature budget. A false nested postcondition provides a concrete
field-path witness.

The admitted layout is a bounded tree of owned named records with integer/Bool
leaves; a concretely specialized scalar-generic record can be a child. This
milestone does not admit contained arrays, contained sums, references, cyclic
records, arbitrary pointers. Whole-record assignment replaces an owned value. The later [mutable state extension](owned-record-field-state.md) admits direct typed field paths on mutable initialized locals; this original artifact remains a by-value example. There is no general C layout or memory
interop claim, universal translation theorem, or external aggregate ABI.
