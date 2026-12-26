# Bounded associative values

[`bounded_map.rb`](../library/bounded_map.rb) provides an insertion-ordered
map of `u64` keys to ordinary, copyable scalar values. The representation
`BoundedMap<T,const N:u64> { keys:[u64;N], values:[T;N], used:u64 }`
has a logical prefix of unique keys. All backing storage is initialized,
including inactive cells. The current library restricts `N <= 8` so its
ordinary aggregate and quantified contracts fit the supported checking profile.
It does not allocate, perform hashing, own external resources, or expose a
pointer.

- `empty(keys, values)` retains supplied initialized backing slots, with used
  length zero.
- `find(map, key)` returns the exact active index, or the used length when no
  key matches. `get` returns `Option<T>`, avoiding value sentinels. Both accept
  any u64 key, including zero and the maximum u64.
- `put(map, key, value)` returns `Put { state, accepted, inserted }`. A new key
  appends in insertion order if there is capacity. An existing key is replaced
  at its old position, even when full. A full absent key leaves the entire
  backing state unchanged. Contracts preserve uniqueness and every unrelated
  key/value cell, including inactive storage.
- `remove(map, key, absent)` returns
  `Removal { state, removed, position, previous }`. It removes one matching
  entry and shifts subsequent active entries left without permuting their
  order. The actual previous value and position are returned; when absent the
  whole state is unchanged, position is the used length and previous is the
  supplied initialized fallback. This fallback is meaningful only in
  conjunction with the discriminant. Inactive storage is not zeroized.

The record exposes public fields rather than an unforgeable invariant.
Operations require a bounded used length and unique active keys, and their
postconditions establish the invariants on returned states. Removal uses a
single private, verified stable compaction routine for both aligned arrays.

See [the ordinary example](../library/bounded_map_example.rb) for a full
map updated in place by value, zero capacity, missing lookup, stable removal,
unsigned maximum values and Boolean flags. The
[native integration check](../tests/integration/check-bounded-map.sh)
compiles one scalar probe and compares complete state/result observations
against an independent insertion-ordered Python dictionary and physical
backing arrays at capacities 0, 1, 2, 3 and 8. Histories include repeated keys,
signed extremes, key endpoints, full/absent cases, updates and removal.
Incorrect full insertion, full replacement, duplicate active keys and
removal claims are refuted before build.

Verification is for admitted concrete specializations and pure value
operations in the current model, not an arbitrary-size heap map.
