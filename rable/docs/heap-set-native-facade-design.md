# Private typed HashSet facade over the heap-map engine

This design and its pure footprint tests are not a native emitter, a public
profile, or a new allocator. The first proposed native source tier is the
existing closed narrow 0/2/4/8 table profile: one frame, at most two live
owners, at most 64 operation sites and three positive reserve sites. The
pure typed store supports more operations; that does not admit them natively.

## Exact type and result authority

An owner minted as `CollectionType::Set { key: K }` keeps that exact witness
through moves, allocation replacement and retirement. K is one of the
existing canonical Bool, U8, I16 and U64 kinds. A set is not interchangeable
with `Map<K,U64>` even though its inaccessible payload word is always zero.
No shape, width or same-word witness conversion is permitted. Initially
reject stored/escaping loans and cursor composition in source; the existing
pure typed loan/cursor model remains separate evidence. Intrinsic reads and
writes use the same direct scoped permission checks as typed map operations.

Proposed source intrinsics: `set_empty`, `set_try_reserve`, `set_insert`,
`set_contains`, `set_remove`, `set_drop`. Ordinary owner move stays exact
same Set key kind. Separate source result roles:

| Operation | Typed field | Raw pair |
|---|---|---|
| reserve | status: u64 (already 0, grown 1, denied 2) | status, 0 |
| insert | status: u64 (inserted 0, already present 1, full 2) | status, 0 |
| contains | present: bool | 0/1, 0 |
| remove | removed: bool | 0/1, 0 |

No `.value` or previous payload field is available. `Bool(true)` is not the
same typed result as `u64(1)`. A raw pair does not confer source type authority.
The independently checked type catalog binds every owner place and result
role; source return type and contract must match the selected field.

## Shared engine and exact byte chronology

The existing aligned allocation is unchanged: 24-byte slots, three u64
little-endian lanes [tag,key,value], tags exactly 0 or 1. Every initialized
key, even stale vacant keys, is canonical for K. Every value lane, including
stale vacant slots, is exactly zero. Fresh allocation initializes the entire
extent, not just occupied records. No separate set allocation or ownership
ledger is introduced.

The only new primitive needed is a private `rable_set_insert(token,key)` call
with the existing scalar-pair ABI. Reuse the map's internal full `position`
scan. On a hit, read its value lane and require zero; return AlreadyPresent
with canonical neutral second word. Do **not** call map Put or write a same
value: a duplicate set insertion leaves the entire state, including owner
revision and backing, unchanged. On absence, reuse an internal absent-entry
helper shared with map Put after its existing scan: cyclic vacancy tags,
then write key, zero value, and finally publish tag 1. If no vacancy exists,
return Full without writing. This is one full scan followed by vacancy
probing only when absent; the footprint test fixes that exact chronology.

Contains and Remove can reuse the existing map Get/Remove helpers. The
matching neutral word is read only after the full scan; the source role is
present/removed Bool, never the map payload. Remove writes only tag 0 on a
hit. Reserve, allocation denial, transfer and drop use existing runtime
helpers, exact old/new mapping identity and cleanup. Growth zeroes the new
extent, reinserts occupied old slots in ascending order, retires old only
after successful complete rehash. The neutral lane remains zero through all
states. No-op, denial, absence and full preserve the prior state whenever
specified. A missing allocation response is inconclusive, not denial.

## Proof and decoder obligations

A future sealed Set graph must keep collection kinds through type checking,
source lowering, captured owner slots and result roles. Independent source
proof evaluates every complete and shorter allocation response history. Its
set duplicate transition is read-only, unlike map replacement. Compare the
logical proof to the typed Store and this exact footprint. The new decoder
kind must bind actual direct call/return PC, owner token, canonical key,
status and neutral second word; authenticate all full byte accesses and
owner/backing/descriptor state using the existing observer and comparator.
No extra memory writes may be permitted on duplicate, including same-value
writes. Existing map Get/Remove may only serve Set operations under the
exact sealed Set witness and Bool result role. All initialized neutral words
must be canonical at every boundary, not just occupied members. Shared or
exclusive loans and cursors have independent pure rules; do not extend the
native source profile until their actual call/owner observation is proved.

The pure tests cover exact duplicate/full/read-only chronology, hole and stale
lanes, two independent typed sets, growth/denial/move, full/short histories,
wrong same-word types and result roles, and the lack of shared insertion
authority even for an idempotent duplicate. Native model evidence, fixed
physical acceptance, and any public admission remain future distinct gates.
