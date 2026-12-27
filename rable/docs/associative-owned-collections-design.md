# Associative collections and iteration: staged model

Rable already has [`BoundedMap<T,N>`](../library/bounded_map.rb) with a dense
unique prefix of up to eight keys and Copy values. It supports stable remove,
replacement and capacity-limited insertion; it is not a dynamic hash map.
This separate candidate [`HashMapModel`](../library/hash_map_model.rb) starts
with exact `u64` keys and `u64` Copy values, four initialized inline backing
slots and a logical capacity from zero to four. It has no heap allocator,
clock, actual I/O, native admission or host callbacks. The source contracts and 540-history pure MIR oracle pass in the isolated
model candidate; this is not native or heap evidence.

## Model contract

- Occupancy words are exactly 0 or 1; cells beyond logical capacity are
  vacant; all occupied keys are unique. Stale vacant fields are initialized
  but never interpreted as an entry. Zero and `u64::MAX` are valid keys and
  values, never sentinels. An absent result has a separate Boolean or tag.
- `hash_get` scans the full logical table. `hash_put` replaces an existing
  key even in a full table; if new, it begins at `key % cap` and searches
  the exact cyclic first-free order, without modulo by zero. The inserted
  result carries an exact quotient/remainder witness (no division/remainder
  in specification syntax). No free slot
  returns status 2 and preserves all fields. Replacement returns the exact
  previous value and changes only the selected value; new insertion changes
  only the selected slot. `hash_remove` clears occupancy, returns the old
  value iff found, and preserves every other slot, including stale fields.
- Full scan lookup is deliberate: deletion does not require tombstones and
  cannot hide a collided key. This is a linear-time baseline, not a
  performance claim for a production `HashMap`.
- `hash_grow` checks strictly increasing capacity first (max four), then an
  explicit modeled allocation response. On either invalid capacity or
  denied allocation, all old fields are retained. For an available valid
  growth, rebuild on a separate empty table using the new modulus; insert
  each old occupied entry in old slot order. Strict growth within four slots
  means old slot 3 is vacant; the verified source makes the remaining three
  possible fresh insertions explicit rather than using nested quantified
  loop invariants. The proved obligations are that
  every insertion has fresh capacity and no duplicate, the result has unique
  initialized entries, and there is exact bidirectional key/value relation
  with the previous map. No entry may disappear, duplicate or change value.
  No physical allocation, pointer, move or drop is modeled by this operation.
- `hash_next` is pure snapshot iteration by increasing occupied slot index.
  An item carries the exact key/value and strictly advancing next cursor;
  at exhaustion no item is reported. It is not a borrowed iterator and makes
  no guarantee when the caller supplies a different snapshot next time.

The independent Rust `BTreeMap` oracle in `compiler/rable-logic/tests/hash_map_model.rs`
checks 540 histories (all five initial capacities, repeated/maximal keys),
checks the logical map separately from cyclic physical placement, repeats
colliding/maximal keys, observes all initialized fields, checks old values,
checks denial and invalid requests leave stale fields intact, and compares
iteration's full key/value map. A false allocation-denial success contract
must be refuted. Tests use typed source/MIR and no generated executable.

## Owned `HashMap<K,V>` / `HashSet<T>` milestones

1. Reuse typed owner layout and allocation semantics rather than add a
   second arbitrary allocator. Start with fixed nonzero-sized Copy key and
   value shapes. A table owner binds allocation identity, slot capacity,
   initialized occupancy/state lanes and entry layout. Only occupied slots
   can expose a key/value; check alignment, slot offset/stride and overflow
   before memory access. No user pointer or byte cast may forge identity.
2. Define static `Eq` and `Hash` laws for admitted types (equality equivalence,
   `eq(a,b) => hash(a)==hash(b)`, exact shape and deterministic evaluation).
   Use a simple admitted hash initially and test deliberately constant hashes;
   a production hash will need separate performance and adversarial-input
   review. Collision resolution must terminate and preserve exact unique
   membership. A future early-stop probe requires a proved tombstone or
   backward-shift invariant; do not silently reuse the full-scan deletion.
3. `try_insert` returns existing value on replacement; new insertion must
   preserve unique key and exact value, with typed error for capacity overflow
   or allocation denial. On non-Copy future errors return the unconsumed key
   and value, not just a Boolean. `remove` transfers exactly one occupied
   value; no absent deletion or double drop. `HashSet<T>` is the same key
   model with no logical payload; absence, replacement, cardinality and
   duplicate insertion follow from the map semantics, not duplicated tables.
4. Rehash requires an isolated allocation transaction: validate new capacity
   and byte extents before allocation; build only initialized slots in the
   new owner; retain old state through failure; on any failed intermediate
   step drop only initialized temporary entries and release the temporary
   allocation once. Commit new table only after proving an exact bijection
   of old key/value entries, then release old storage once. For non-Copy
   elements a move journal or rollback protocol must prevent simultaneous
   ownership; this is deliberately beyond the Copy model. OOM can never
   be conflated with absence or a collision; capacity overflow precedes OOM.
5. Add shared `iter` borrowing the exact live table/version; prohibit
   resize/move/drop while live. Its full cursor traversal yields each
   occupied entry exactly once with no fixed order guarantee across rehash.
   Mutable iteration returns disjoint value loans while keys remain
   immutable; prohibit duplicate mutable alias and escaping borrow. Owned
   `into_iter` consumes the owner, transfers each remaining entry at most
   once, drops all untouched entries once on early iterator drop and releases
   storage once. These require explicit MIR lifetime/loan and Drop proofs.
6. Admission requires independent typed/reference, byte-layout and decoded
   machine correspondence for empty/full/zero-capacity, equal-hash distinct
   keys, arbitrary key/value widths, modulo overflow guards, replacement,
   remove at cluster head/tail, repeated growth, denial of each allocation,
   unchanged independent peer, lifetime/alias negatives and cleanup. First
   validate closed model-only fixed programs, then exact approved native
   fixtures; public compiler routes remain separate until that evidence.

No network/host file access is needed for the model. This plan is not a claim
that generic dynamic `HashMap<K,V>`, `HashSet<T>` or owning iterators already
exist in Rable.
