# Verified bounded owned circular queue

The [owned queue example](../examples/owned-queue) is a practical finite-state
buffer, not a heap allocator, concurrent lock-free ring, disk driver or
external pointer interface. It uses a four-cell scalar array field nested
inside a record and separate head/count metadata:

```rust
struct Cells { data: [u16; 4] }
struct Cursor { head: u64, count: u64 }
struct Queue { storage: Cells, cursor: Cursor }
struct Push { state: Queue, accepted: bool }
struct Pop { state: Queue, value: u16, present: bool }
```

The field is named `count` because `len` is the language's length built-in.
Queue validity is the explicit invariant `head < 4 && count <= 4`. No
operation assumes this of arbitrary values without a proved precondition.

## Modules and transitions

- `types.rb`: ordinary owned nominal records. The Push and Pop outcome
  records pair a returned owned queue with typed Bool flags and (for Pop)
  a scalar value; they are not nested generic sum payloads.
- `queue.rb`: `empty` creates a known zeroed queue. `enqueue` rejects a
  full queue without modifying its state, otherwise writes the single
  physical cell congruent to `(head + count) % 4` and increments count. The actual implementation and contracts use the equivalent bounded two-branch wrap (less than four, otherwise subtract four) because specification remainder is not admitted. Its contracts
  establish success exactly, new metadata, the selected value, preservation
  of every unrelated backing cell, and all prior logical entries.
  `dequeue` returns the logical head if present, advances the head modulo
  four, decrements count, preserves the backing cells, and specifies the
  remaining logical order. Empty dequeue returns a distinct absent flag.
  `peek` requires a proved active logical offset, then returns that element.
  Bounds are checked relative to the owned field's extent, not the parent
  record's flattened storage.
- `consumer.rb`: fills to capacity, tests a fifth insertion rejection,
  removes two items, inserts two new items across the physical wrap, and drains
  in FIFO order. Each transition's contract composes without a dependence on
  hidden implementation details.
- `main.rb`: checks initial empty behavior, retains an earlier full by-value
  snapshot, proves the wrapped order 30, 40, 50, 60 and final empty result,
  and checks that the original snapshot's data remains unchanged.

Logical removal deliberately does not clear backing cells; those cells are
not active queue elements. Neither empty Pop nor unsuccessful Push implies
an error outside the explicit outcome flag.

## Owned field-array behavior

`field_index_order.rb` proves that an effectful RHS runs before the index
expression (two sequential effects on an unrelated scalar-array owner). The
selected nested field cell is updated, the other cells and record tag remain
unchanged, and both prior array snapshots and whole-array replacement are
independent. `empty_field.rb` exercises a zero-length field alongside a
nonzero bool tag; indexing such a zero-length field is intentionally rejected.

```sh
rable validate examples/owned-queue/main.rb
rable validate examples/owned-queue/field_index_order.rb
rable validate examples/owned-queue/empty_field.rb
rable build-scalar-object examples/owned-queue/main.rb --entry exercise -o out/queue.o
bash tests/integration/check-owned-queue.sh target/debug/rable
```

The independent C harness calls only the documented scalar interface. It
supplies a canonical u16 first value; expected successful full-width result
is that value plus 41, including 65576 at the largest u16 input. Noncanonical
u16 transported words are rejected with status 1 and zero value. No C
declaration exposes the private nested queue representation.

Negative cases include inconsistent queue head/count, full-buffer overwrite
despite an old-state frame claim, index past the relative field bound even
inside the parent flattened record, immutable/record-reference roots,
zero-word records, length/extent/type mismatches and stale old/snapshot
claims. The field profile permits scalar arrays with length 0–32, a bounded
recursive owned record layout and the existing 32-word private ABI cap.
It does not permit arrays of records, nested arrays, sum-contained arrays,
reference fields, arbitrary external pointers or general dynamic capacity.
