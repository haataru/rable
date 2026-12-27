# Private Slots4096 sparse source/proof and fixed correspondence fixtures

This is a deliberately narrower closed graph experiment at a larger
capacity, not general HashMap or unrestricted 4096-element membership.
The explicit `Slots4096` tier accepts zero capacity or powers of two
2..4096, but only 16 stored operation sites, two positive literal reserve
sites, eight owner locals and two live owner roles. All stored sites,
including cleanup and positive no-op reserves, count. The public
minimum-tier classifier can select Slots4096 only after exact structural
draft/seal checks for these tighter bounds; fixed fixture artifacts remain
private and cannot publish through the selected-source gate.
Older tiers retain their previous 64-operation/three-reserve horizons.

The layout is the existing 24-byte initialized slot (tag/key/value u64
lanes); mapping extent is at most 98,304 bytes. Two positive sites
permit at most two live/proposed mappings, not three. Their peak combined
extent is 196,608 bytes (8192 slots). The proof checks the capacity and
combined live/requested mapping count and bytes before accepting a
growth response, including a missing-response boundary. Zero/no-op
reserves consume no allocation response. Every admitted complete and
shorter response list is independently retained; unsuccessful proof or
work exhaustion must not become modeled allocation denial or admission.

The general mathematical geometry in
[DynamicMapPowerTwo.lean](../formal/lean/DynamicMapPowerTwo.lean) is
separate. The source-owned graph and finite proof alone do not establish native
backend correspondence. The retained exact source/reference/decoder gate
now compares all 17 finite fixture histories, including every observed byte
access and allocation transition, before any fixed physical test.

## Fixed literal model-only oracle

| Source in heap_map_gate_fixtures/ | Operations | Positive reserve sites | Complete list returns |
| --- | ---: | ---: | --- |
| wide_rehash4096.rb | 16 | 2 | 2,1,2,1 |
| wide_peer4096.rb | 16 | 2 | 0,77,0,77 |
| wide_ordinary4096.rb | 16 | 1 | 2,0 |

Complete histories are ordered DD,DA,AD,AA or D,A for the one-site
fixture (D denied, A available). All require exact finite schedules:
rehash empty missing site1, single responses missing site14;
peer empty missing site2, single responses missing site3;
ordinary empty missing site1. All complete histories consume every
provided response; incomplete histories consume the complete available
prefix. Total 17 histories, 10 completed and seven missing. No positive
no-op is skipped in structural work counting; the peer fixture's
site8 reserve0 consumes no response.

### 2048→4096 sparse maximal rehash

One owner create (site0), reserve2048 (site1), twelve distinct keys
`4095+4096*i` with values i+1 (sites2..13), reserve4096 (site14),
drop (site15). The ordinary exit is the second reserve status, 1
grown or 2 denied, independent of whether the initial reserve was
granted. If the first reserve was denied then the successful second
reserve starts empty; the denied growth leaves the prior state unchanged.

With both responses available, all twelve keys have old home2047:
key4095 occupies slot2047 and keys8191..49151 occupy slots0..10 in
insertion order. On rehash all twelve have new home4095. Ascending
old-slot order places key8191 in slot4095, keys12287..49151 into
slots0..9, then key4095 into slot10. Other slots remain exactly
zero-initialized. The old 49,152-byte mapping remains live while
the new 98,304-byte mapping is created, then the old allocation alone
retires; peak147,456 bytes. The entire table is sparse (12 members).

Independent exact rehash ledger size: 12,288 zero lanes + 2048 old
tag lanes +24 occupied payload lanes +78 vacancy probe lanes
(1+2+...+12) +36 installation lanes =14,474 aligned u64 accesses,
plus allocation and retirement events. Byte-expanded count
14,474*8+2 = **115,794** events. This is a fixed fixture's expected
exact trace, not an instruction-count theorem.

### Two distinct 4096 mappings at exact peak

Two owner creates sites0/1, independent reserves4096 sites2/3.
Both successful mappings total 196,608 bytes. Left and right each
insert u64::MAX at slot4095 and key4095 at slot0 (sites4..7).
Different values (left11/13 and right77/79) make peer corruption
observable. Site8 capacity0 reserve is no-op; site9 clears just left's
slot4095 tag, retaining stale key/value. Site10 still returns left
value13 past that hole. Site11 moves right, preserving its owner,
backing and type; site12 replaces right key4095 with the same value79
and must still perform the exact value write. Site13 drops left,
site14 captures right u64::MAX =77, site15 drops right. If right
allocation was denied the value is zero; no left action may alter
that fact. No third mapping or additional growth site occurs.

### Maximum ordinary probe on sparse 4096

One owner create site0, reserve4096 site1, twelve colliding keys
as above sites2..13, thirteenth key53247 (value13) site14, then
drop site15. All available: slot4095 holds the first key, successive
keys occupy slots0..10; the thirteenth enters slot11. Full lookup
reads 4096 tags and12 occupied keys, vacancy search reads13 tags,
and insertion writes3 lanes. Exact expanded byte count
8*(4096+12+13+3) = **32,992**. This workload does not fill the table;
only thirteen members exist. If allocation denied, the thirteenth
put reports full status2 with no heap access. Normal exit0 for
the successful insertion.

### Work bounds and negatives

The independent reference tighter operation limits are 131,072
byte-expanded events per growth and 32,992 per ordinary operation for
Slots4096; broader machine per-op cap 131,072, aggregate1,048,576.
A conservative whole-graph bound from 16 operations and two reserve
sites is below that aggregate cap (16*32,992 +2*115,794 is a loose
bound 759,460). Exact events must be checked, not sampled away. Older
tier/control limits are unchanged; actual decoder fuel and retained
snapshot/record storage remain separate measurements.

Before proof reject nonpowers/1, capacity4097 or overflowing literal,
17 operations and a third positive reserve (even if it would be
a no-op). Smaller explicit tiers and public minimum classification
must reject these wide sources; false contracts must be refuted.
All three fixtures are covered by the private fixed exact model gate.
With the original 1,000,000-instruction fuel, the highest completed
observation used 338,256 instructions (ordinary probe) and 525,954
byte-expanded events; the two-map peer reached 196,608 simultaneous
mapped bytes. These are measured fixture observations, not a theorem
that every 4096-slot program fits the same budget.

Two fixed physical regressions separately retain and compare the
original linked image against all seven proof/reference/decoded
histories before the one ordinary Linux launch each. The 2048→4096
rehash returns application status 1 and the two-map peer returns 77.
Both exact controlled tests passed locally. Only these two fixed
fixtures are eligible; the maximum ordinary probe remains model-only.
Allocator denial and response exhaustion are modeled, not physically
swept. Public compilation still selects capacities only through 256
slots, with no 4096 fallback, and does not execute generated programs.
This evidence is not unrestricted table membership, arbitrary source
admission, or operating-system refinement.
