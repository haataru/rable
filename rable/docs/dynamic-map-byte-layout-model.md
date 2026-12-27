# Bounded map byte layout and growth transaction model

This independent Lean file models the first planned native Copy map layout
for `u64 → u64`, with logical capacities 0, 2, 4 and 8. It deliberately does
not change the existing generic abstract placement theorem or the dynamic
reference's previous packed 17-byte accounting. The new machine-layout
proposal uses three aligned u64 words per occupied or vacant slot:

| Relative address | Initialized u64 lane |
| --- | --- |
| `24*i + 0` | tag (0 vacant, 1 occupied) |
| `24*i + 8` | key |
| `24*i + 16` | value |

The entire backing is initialized to zero on allocation. Even vacant
slots have initialized payload lanes; they are not logically present.
Lookup scans occupancy and compares key only for occupied slots. New
insertion writes the key and value before publishing tag 1; replacement
writes only the value word; removal clears only the tag and preserves
initialized stale payload. Existing storage is distinct from a new
temporary allocation while growth rebuilds the table.

## Checked mathematical claims

[`DynamicMapByteLayout.lean`](../formal/lean/DynamicMapByteLayout.lean)
checks 60 theorems under Lean 4.19.0, including:

- `24*cap ≤ 192` and fits in a u64 for the four supported capacities.
  Every byte of every admitted word is in the extent; slots and their
  three aligned lanes do not overlap. These are **relative byte offsets**,
  not a theorem about raw process pointers.
- Word-level `key & (cap-1)` equals unsigned remainder exactly for
  cap 2/4/8; zero capacity admits no slot. The mathematical cyclic
  first-free scan's offsets stay in bounds and never repeat within one
  circumference. This uses standard arithmetic/bitvector theorems, not
  a native-reduction axiom or a search for a suitable collision trace.
- A u64 is reconstructed from each of its eight exact little-endian
  bytes by the recursive read operation. Zero backing contains exactly
  initialized zero bytes within its extent and none outside. Writes
  preserve all bytes outside the selected lane/slot. A successful
  replacement retains tag/key; deletion retains payload and other
  addresses. Writing payload cannot publish the occupied tag early.
- Placement requires a valid in-bounds vacant tag. A successful
  occupied insertion cannot be repeated at the same slot; successful
  arbitrary finite placement replay from zero backing retains complete
  initialization and never alters addresses outside the target extent.
- Growth preparation has a strict supported target and fresh backing ID,
  distinct from old and peer mappings and not previously retired.
  No-op, unsupported capacity and denied allocation preserve the entire
  modeled world. Prior owner/backing/peer remain unchanged during the
  fresh temporary allocation. On failed placement or rejected entry
  correspondence, the abstract abort retires only that temporary and
  preserves the previous active mapping. On accepted successful replay,
  publication keeps the logical owner and peer, transfers to the new
  initialized backing, and retires only the previous backing (if any).
  Fresh publication cannot refer to an already retired backing; when the
  prior active backing was not retired, its retirement occurs once.

The model accepts a finite placement trace and an explicit
`relationAccepted` premise. The separate
[`DynamicMapRehash.lean`](../formal/lean/DynamicMapRehash.lean)
establishes preservation of exact predicate counts and unique keys for
accepted logical rebuild traces. Neither Lean file proves that the
native emitter, Rust reference, allocator or x86 bytes implement the
abstract transitions or supply an honest relation witness. The independent
decoder and real fixed-fixture acceptance remain distinct obligations.
In particular, the abstract abort models rollback bookkeeping, not a
claim that an arbitrary machine trap during a physical partial rehash is
recoverable. This is not a concurrency or crash-consistency model.

Run from the `rable/` directory:

```sh
bash formal/lean/check-dynamic-map-byte-layout.sh
```

The runner pins Lean 4.19.0, makes warnings errors, requires every unique
theorem report, rejects unapproved axioms (including native reduction and
sorry), and performs no generated-code execution.
