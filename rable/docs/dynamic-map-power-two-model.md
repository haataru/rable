# General bounded map layout arithmetic

The independent Lean file [DynamicMapPowerTwo.lean](../formal/lean/DynamicMapPowerTwo.lean)
extends the mathematical geometry of aligned 24-byte entries, not the
admitted compiler profile. The initial native profile's capacities remain
0, 2, 4 and 8 until separately changed and validated. In this arithmetic
model a capacity is either empty (0) or a mathematical power of two
2^k with exponent 0 through 12 (including 1). The positive range is
not an assertion that any additional runtime capacity is supported.

Under these capacity premises the 31 checked theorems establish:

- The exact byte extent 24*cap is at most 98,304; it fits a
  u64 and is divisible by eight. The sum of two live and one temporary
  such extents is at most 294,912 and also fits a u64.
- Unsigned 64-bit key masking with `capacity - 1` is exactly unsigned
  remainder for every positive admitted **mathematical** capacity, using
  the general natural-number bitwise theorem. Zero capacity admits no
  slot. The cyclic sum fits, a single conditional subtraction computes
  exact remainder, and distinct bounded scan positions remain distinct.
- Every lane byte is inside its slot allocation, the slot and lane
  byte ranges do not overlap, and aligned allocation bases imply
  aligned word addresses. Absolute addresses require a supplied aligned
  base and a strict representable one-past-end bound; no assumption
  about an actual allocator address is proven here.
- Separate half-open old, peer and temporary allocation regions are an
  explicit premise. Given that premise, modeled zero-initialization
  affects only the fresh region, clearing the temporary preserves old
  and peer bytes, and retiring old preserves new and peer bytes.
  Whole-memory abort restoration additionally requires every byte in
  the fresh region to have been absent initially.

The memory updates here are functional mathematical byte-map updates.
They neither allocate process memory nor establish real allocator
freshness/disjointness, descriptor identity, source/target correspondence,
or actual failure recovery. The existing
[layout and transaction model](dynamic-map-byte-layout-model.md) and
its logical rehash relation remain separate obligations; the new
geometry is reusable for later capacity expansion only after the
emitter, verifier, independent decoder, allocator and runtime limits
are separately updated and validated.

Run from the `rable/` directory:

```sh
bash formal/lean/check-dynamic-map-power-two.sh
```

The check pins Lean 4.19.0, requires 31 unique theorem reports, fails
warnings and unapproved axioms, and never executes emitted code.
