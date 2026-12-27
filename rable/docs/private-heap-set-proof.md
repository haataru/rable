# Private exhaustive finite heap-set proof

`heap_map_proof::verify_set` accepts only `lower_set_source`'s sealed
standalone Slots8 set graph. All full and shorter allocator response
vectors are checked (at most three positive reserve sites). The elementary
raw state is reused solely as a slot/ownership representation and for
common creation, reserve, move and drop transitions. Insert is a distinct
set operation: test membership and find a vacant rank only on absence,
write key/neutral zero/tag on insertion, retain the exact original table
and revision on duplicate or full. Contains and remove use distinct Bool
results; remove clears only the occupied tag. Every initialized lane,
including stale vacant slots, has a canonical key and inaccessible zero
value. Immutable Set<K> witnesses survive owner move and retirement.

Each proof step produces its own typed state snapshot and exact aligned
lane event trace, then independently compares the whole observation with
`heap_set_footprint::evaluate`. This checks allocation/release, zero init,
old-slot-order growth, occupancy/key/payload order in lookup and writes,
neutral stale lanes, identities/revisions, complete status or precise
unanswered reserve boundary, consumed/unused answers and exact return.
The independent reference Store is not used to compute proof transitions.

No MapPut translation, legacy Map Graph conversion, native linker,
public compilation or host execution is provided. Typed source Bool and
u64 results remain mathematical, not new process exit ABI claims.
