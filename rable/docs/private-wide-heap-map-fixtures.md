# Private wider heap-map fixtures

These three standalone source files are fixed proposed **model-only** cases
for the separate capacity tiers. They do not change the original narrow
fixture/gate and do not authorize a public profile or execution of the ELF.
Their expected numbers below are literal oracle values derived from the
stated insert/remove/lookup order, not generated from the proof or decoder.

All retain the one-frame u64→u64 map dialect and the existing explicit
owner-drop, bounded exit and allocation-choice rules. In these tables
D = allocation denied, A = allocation available. The response list is
consumed only when a reserve actually needs growth, so an already-sufficient
reserve does not advance it. The complete response lists are ordered
lexicographically with D before A.

| Source in heap_map_gate_fixtures/ | Tier | Operations | Positive reserve sites | Complete list returns |
| --- | --- | ---: | ---: | --- |
| wide_collision16.rb | Slots16 | 25 | 2 | 0,116,116,116 |
| wide_grow64.rb | Slots64 | 29 | 3 | 0,211,0,211,0,0,211,211 |
| wide_peer64.rb | Slots64 | 18 | 3 | 0,0,77,77,0,0,77,77 |

The explicit return contract allows only the respective two literal
values. Model proof and independent reference must still compare the
entire internal state and every exact operation/ABI/byte effect.

## Allocation-history inventory

Zero-based operation site numbers (not source lines).

- **wide_collision16**: seven lists of length 0..2. Empty list is
  missing at site 1; list D is missing at site 2. A alone is complete
  with return 116. Full DD/DA consume two responses; AD/AA consume one
  and leave one unused. Five completed, two missing.
- **wide_grow64**: 15 lists of length 0..3. Missing at site 1 for
  empty, site 2 for D, site 24 for A, DD and DA. AD/AA complete with
  return 0/211 and use both answers. Full D-prefixed histories consume
  three; A-prefixed histories consume two and leave one unused. Ten
  completed, five missing.
- **wide_peer64**: 15 lists of length 0..3. Missing at site 2 for
  empty, site 3 for either one-element list, site 9 for every two-element
  list. Full lists consume all three. Eight completed, seven missing.

Total: 37 model histories, 23 completed and 14 incomplete. No schedule is
omitted on the basis of redundant final results.

## Literal state/effect checkpoints

On either successful 16-slot allocation in wide_collision16/wide_grow64,
all 384 bytes are explicitly initialized before inserts. The initial
u64::MAX key occupies slot 15; keys 15,31,...,239 occupy slots 0..14
respectively, with values 102..116. The initial maximal key has value 101.

- Site 19 (put key255) is full and returns status2:value0, with 16 tags,
  16 occupied keys and 16 vacancy tags read (384 heap bytes), no writes.
- Site 20 removes u64::MAX, returns status1:value101, clears only slot15
  tag at offset360 and keeps stale key/value at offsets368/376.
- Site 21 returns status1:value116 for key239 beyond the hole. Site 22
  replaces that key with the same value116, returns status1:value116 and
  still performs the exact value write at slot14+16 (offset352).
- Site 23 refills slot15 with key255/value201, writing payload before tag.
  With both 16-slot attempts denied all those puts are full without heap
  effects, the lookup/removal misses and capture value is zero.

In wide_grow64, site24 requests 1536 bytes. If successful after full16,
the new table starts entirely initialized to zero, then old slot order
is reinserted into these exact destinations:

| Old physical slot | Key | New slot |
| ---: | ---: | ---: |
| 0 | 15 | 15 |
| 1 | 31 | 31 |
| 2 | 47 | 47 |
| 3 | 63 | 63 |
| 4 | 79 | 16 |
| 5 | 95 | 32 |
| 6 | 111 | 48 |
| 7 | 127 | 0 |
| 8 | 143 | 17 |
| 9 | 159 | 33 |
| 10 | 175 | 49 |
| 11 | 191 | 1 |
| 12 | 207 | 18 |
| 13 | 223 | 34 |
| 14 | 239 | 50 |
| 15 | 255 | 2 |

Only after rehash retire old 384 bytes; no peer or old write. The
subsequent key511 inserts at new slot3 if the old full16 was present,
or slot63 if both 16-site allocations failed and 64 succeeds. If growth
is denied, preserve the prior backing (or zero-capacity owner); key511
cannot be inserted into the full16 or zero-capacity table.

On all-available wide_peer64, right's key63/127/0 occupy slots63/0/1
with values77/79/0, while left's pre-growth key63/127 occupy slots15/0
with values51/53. The left growth allocates 1536 bytes while old384 and
right1536 remain live: exact peak3456 bytes. Old ascending slot order
rehashes left key127→63, key63→0, then retires only left's 384 bytes.
Right's address/generation and bytes are identical across left's growth
and drop, including same-value replacement of right's key63 and its
owner move. If right reserve is denied, captured value is zero.

For every denied reserve check its sole failed allocation event plus
no changes to any old/peer owner or backing. For every zero or noop
check no allocation/event at all. The decoded ordinary slot accesses
are exact aligned u64 operations expanded into bytes, not just equal
final state. Missing responses require exact request extent, site,
owner token/table/heap prefix and no subsequent writes or callbacks.

## Required gate

Bind the source-owned graph, proved tier, linked image/tier marker, exact
site catalog, reference tier and independent decoder tier. Reject
wide_collision16 under Slots8 and wide_grow64/wide_peer64 under Slots16
before linking. Reject unsupported 1,17,65,257,u64::MAX and false
contracts before artifact preparation; preserve all narrow regressions.
A changed tier marker, source graph, site, result/owner/table, allocation
request, access or snapshot must fail closed, including incomplete-prefix
records. Test every listed full/short history at the exact same image
with the selected tier's explicit budgets. No generalized source or host
execution follows from these fixed model fixtures.
