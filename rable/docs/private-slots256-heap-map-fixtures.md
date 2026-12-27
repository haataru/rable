# Private Slots256 sparse heap-map fixtures

These two standalone fixed sources target the proposed **private** Slots256
tier. They exercise actual 128/256-slot allocation geometry and sparse
collision/rebuild behavior; neither fills a 256-slot table. The previous
64-slot profile and its public admission remain unchanged. The source
fixtures and this literal oracle do not by themselves establish decoded
or physical execution.

| Source in heap_map_gate_fixtures/ | Tier | Operations | Positive reserve sites | Complete list returns |
| --- | --- | ---: | ---: | --- |
| wide_collision256.rb | Slots256 | 19 | 3 | 0,0,105,105,105,105,105,105 |
| wide_peer256.rb | Slots256 | 21 | 3 | 0,0,77,77,0,0,77,77 |

D = denied allocation and A = available allocation. Complete lists are
ordered lexicographically DDD, DDA, DAD, DAA, ADD, ADA, AAD, AAA.
Both fixtures must cover all 15 response lists of length 0..3, including
the lists that stop at a missing response. These literal terminal values
are computed independently from the stated key/slot insert order and
the existence of the initial allocation; they are not extracted from
the compiler or decoder.

## Literal allocation-history inventory

Zero-based operation sites, not source line numbers:

- wide_collision256: missing at site 1 for the empty list, site 2
  for D, site 13 for A, DD and DA. AD/AA are early complete, each
  returning 105 and consuming both responses. Full D-prefixed lists
  consume all three responses, full A-prefixed lists consume two
  responses and leave one unused. Ten completed and five missing.
- wide_peer256: missing at site 2 for the empty list, site 3 for either
  one-element list, site 12 for all two-element lists. Every full list
  consumes all three. Eight completed and seven missing.

Total 30 histories, 18 completed and 12 missing. No schedule is dropped
or inferred as unnecessary from duplicate final exits.

For wide_collision256, either success at the first two 128-slot reserve
sites establishes the initial member set. A denied 256-slot growth then
preserves those members; successful growth rebuilds them. Both initial
128 allocations denied means the later 256 allocation can make a new
empty table but cannot retroactively create key511. Thus the retained
value is always 105 iff the initial 128 allocation succeeded, irrespective
of the final growth result. The subsequent insertion of u64::MAX exercises
the new/old table while the retained value remains independent.

For wide_peer256, the captured right value is 77 iff its independent
256-slot reserve succeeds. No left allocation, mutation, move or drop
may change it. Even equal values/keys in overlapping logical ranges do
not imply shared backing identities.

## Literal all-available checkpoints

In wide_collision256, reserve128 publishes a 3072-byte zero-initialized
table, and the second reserve128 is a genuine no-op with no allocator
response. The first six inserts occupy these slots:

| Slot in capacity128 | Key | Value |
| ---: | ---: | ---: |
| 127 | u64::MAX | 101 |
| 0 | 127 | 102 |
| 1 | 255 | 103 |
| 2 | 383 | 104 |
| 3 | 511 | 105 |
| 4 | 639 | 106 |

All remaining slots are vacant. Site9 removes u64::MAX and clears only
the tag at offset3048, retaining stale key/value at offsets3056/3064.
Site10 finds key511 when the cyclic home is vacant. Site11 replaces
key511 with the same value105: returns status1/value105 and still writes
the value word at offset88. Site12 fills slot127 with key767/value107
and writes key/value before publishing tag 1.

Site13 allocation grants exactly 6144 bytes. Initializing every slot
requires 768 aligned u64 zero-writes. Rehashing ascending old slots
produces the literal destinations:

| Old physical slot | Key | New capacity256 slot |
| ---: | ---: | ---: |
| 0 | 127 | 127 |
| 1 | 255 | 255 |
| 2 | 383 | 128 |
| 3 | 511 | 0 |
| 4 | 639 | 129 |
| 127 | 767 | 1 |

All other new slots are zero vacant, then exactly the old 3072-byte
mapping is retired. Old tags128, occupied key/value reads12, vacancy
probe tags12 (1+1+2+2+3+3), insert lanes18, zero lanes768, total938
lane events plus two allocator events = 940 reference events, or
7506 byte-expanded machine events. Site14 returns status1/value105,
site15 inserts u64::MAX (home255) in slot2 past the 255/0/1 occupied
cluster, site16 returns status1/value108, and site17 is absent/status0.
If growth is denied on an existing 128 table, exactly the denial event
occurs and key u64::MAX inserts later in slot5 of that same old table.
If both initial reserves were denied but growth succeeds, the new table
was empty and u64::MAX occupies slot255. If all reserves were denied,
there are no mapped table bytes and all puts/gets are full/missing.

In wide_peer256, the all-available left and right reservations request
1536 and 6144 bytes respectively. Left starts with u64::MAX in slot63
and keys63/319 in 0/1 with values51/53. Right keys255/511/0 occupy
255/0/1 with values77/79/0. Site10 deletes left max, site11 replaces
left key63 with the same value51. Left growth at site12 allocates another
6144 while the two prior maps remain live, exact peak13824 bytes (576
slots). Rehash occupied old 0/1 to new slots63/64 (keys63/319, values
51/53), retire precisely the old1536 bytes. Count 768 zero lanes, 64
old tags, 4 old payload lanes, 3 vacancy tags, 6 insert lanes =845 lane
events plus two allocator events =847 reference events or 6762 machine
byte events. No left growth effect touches the right mapping. Site13
returns status1/value53, site14 status1/value79, site15 transfers right's
owner identity unchanged, site16 performs the same-value write at
right slot255+16, site17 drops only left, and sites18/19 return
status1/value77 and status1/value0. Site20 retires the final right
mapping. Denied right reserve leaves it unmapped, captured zero,
independently of every left operation.

## Tier work bounds and acceptance

The closed source profile remains at 64 operations, two live owner
roles, eight owner locals and three positive reserve sites. The map
layout is 24 bytes/slot, capacity0 or a positive power of two in 2..256,
one mapping at most6144 bytes. Two live plus one temporary total
at most18432 bytes; only Slots256 extends the older map tiers.

A conservative event-work bound under the existing source horizon is:

- At most64 occupied entries, each requiring an earlier Put. A strictly
  growing old table is at most128 slots. A fresh-table reinsert has at
  most the number of already-inserted entries plus one vacancy probes.
- Worst reserve: 24*256 + 8*128 + 40*64 + 8*64*65/2 + 2 = 26370
  byte-expanded events (initial zeroing, old tags/payload, insertion,
  vacancy probes, allocation/release). This is an upper bound, not a
  measured event count.
- An ordinary operation uses at most 8*(256+2*64+5) = 3112 byte
  events, covering full tags, occupied keys, bounded vacancy probe and
  payload/commit. With at most three reserve sites, a conservative total
  upper bound is 64*3112 + 3*26370 = 278278.
- The explicit Slots256 policy uses 32768 per-operation byte events
  and 327680 cumulative; previous per-operation tier bound 16384,
  previous aggregate bounds and existing control-descriptor cap16384
  remain unchanged. Bounds exhaustion is inconclusive, never modeled
  allocation denial. Initial gate fuel remains 1M instructions; model
  maximum5M is unchanged and actual measurements are still separate.
  These calculations do not claim a compiler instruction-count theorem.

Bind the source-owned graph, proved tier, retained linked ELF and readonly
tier marker, actual site/ABI descriptors, independent reference and exact
decoded events/state. Reject both sources under Slots64 before emission;
minimum selection in the separate public activation candidate must select
Slots256. A raw explicitly linked private fixture remains unable to
publish even at that same selected tier. Independently reject
capacity1,65,129,257,u64::MAX, changed tier or source, false contract,
changed site/result/trace/mapping, and exact missing-response mismatch.
Check every full/short schedule, no-op/denial state and untouched peer
bytes using one retained non-executable image per fixture. No generated
host execution, public widening or 4096-slot admission follows from the
source fixtures or arithmetic.

## Separate maximal-work model-only fixture

`wide_dense256.rb` consumes exactly 64 graph operations: one create,
one 128-slot reserve, sixty distinct puts with keys 255+256*i and values
i+1, one reserve256, one drop. Its two positive reserve sites require
seven full/short response lists (four complete, three missing). Complete
DD,DA,AD,AA results are 2,1,2,1 (the second reserve's status); the empty
list is missing at site1, either single response is missing at site62.
No additional operation or physical test is admitted by this fixture.

With both responses available, slots127,0..58 of the 128-slot table
contain those sixty entries in insertion order. All share home255 in the
256-slot table. Ascending old-slot order rehashes key511 first at255,
keys767 through15359 into slots0..57, then key255 into slot58. Every
other new slot is initialized vacant. Literal growth cost is 768 zero
lanes +128 old tags +120 old key/value lanes +1830 cyclic probes
(1+2+...+60) +180 installation lanes =3026 aligned u64 lane events,
plus allocation and retirement events. Expanded machine event count
3026*8+2 = **24210**. This exceeds the old per-op limit16384 and is
within private Slots256's32768; no weakening of the observed events
or old tier policy is needed. This is a maximal collision workload
under the closed 64-operation gate, not a full256 table.
