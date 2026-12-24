# Verified bounded slot table with generation handles

The [slot-table example](../examples/slot-table) is an ordinary structured
finite-storage artifact. It is not a heap allocator or kernel, and never
exposes native addresses. A four-element array of owned nominal Slot records
lives inside another owned table:

```rust
pub const CAPACITY: u64 = 4;
pub struct Slot { occupied: bool, generation: u16, value: u16 }
pub struct Handle { index: u64, generation: u16 }
pub struct Table { slots: [Slot; CAPACITY], tag: u16 }
```

The example imports named capacities and bounds from `config.rb` rather than
repeating them in type lengths or dynamic bounds. Operations take and return
independent owned table values; result records include typed success flags
and a handle or value. A handle is an ordinary pair of index and generation,
not an address or unforgeable capability.

## Exact transitions

- `empty` establishes all cells unoccupied, generation/value zero, and a
  fixed tag.
- `first_available` is a bounded first-fit scan. Its invariant says every
  earlier slot is occupied or generation-exhausted; its decreases measure
  proves termination. It returns capacity as an out-of-band sentinel, never
  an index into the array.
- `allocate` replaces exactly one selected whole Slot record, increments its
  generation only when representable, sets occupancy and value, and returns
  the new handle. The first-fit and exact frame contracts cover every other
  slot and the table tag. If none are available, the state is unchanged.
- `release` first checks the index bound, occupancy and generation match.
  A valid release clears the value and occupancy, preserves generation, and
  leaves every other cell and tag unchanged. A stale/invalid release is an
  ordinary unsuccessful outcome with unchanged storage.
- `lookup` validates the same handle conditions. An absent value has
  `present:false` and zero payload; a valid value comes from the exact
  active slot.

Generation exhaustion is explicit and fail-safe: a free slot at maximum u16
generation is no longer reusable, rather than wrapping and accidentally
matching an earlier handle. Occupied maximum-generation slots may be
released, after which allocation skips them.

The module consumer fills to capacity, tests rejection without overwriting,
releases the first slot, reallocates it with a new generation, rejects the
stale former handle, observes the valid new value and an earlier independent
snapshot, rejects an invalid index, and rejects repeated release. An additional
fixture verifies an unavailable table with an exhausted but unoccupied slot.
The `cell_order.rb` fixture tests whole-cell value copying and the RHS before
an effectful index; its earlier record snapshot stays unchanged. A zero-length
record array field with a nonzero tag is also covered.

```sh
rable validate examples/slot-table/main.rb
rable validate examples/slot-table/exhausted.rb
rable validate examples/slot-table/cell_order.rb
rable validate examples/slot-table/empty_cells.rb
rable build-scalar-object examples/slot-table/main.rb --entry exercise -o out/slots.o
bash tests/integration/check-slot-table.sh target/debug/rable
```

The independent C harness calls only the documented scalar boundary:
the internal first allocation receives a u16 value and the observed original
snapshot value plus 41 is returned as full u64 (including 65576 at the largest
canonical u16 input). Invalid transport words are rejected with status 1 and
zero value. C has no definition for Table, Slot or Handle.

The negative fixtures reject out-of-field relative bounds, partial dynamic
field updates, wrong nominal elements, immutable tables, generation overflow,
false frames/stale snapshots, stale-handle success claims, record-array
references, cycles through even zero-length element arrays, invalid zero-length
stores, unsupported record-array equality and excessive flattened word budget.

This is bounded ordinary owned record-array memory with exact layouts and
checked whole-cell stores. It is not a concurrent allocator, raw-memory
region, external aggregate ABI, arbitrary pointer interface or OS proof.
