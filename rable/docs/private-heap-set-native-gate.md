# Private Set emitter/gate integration

This private source candidate starts from `VerifiedHeapSet`, not Map Graph or
MapPut. Two fixed sources cover i16 collisions/wrap and bool peer, u8
remove/refill and u64 peer; 3 positive reserve sites per source, all 15
full/short histories each. Literal normal returns are u64 status 1 and
Bool true (machine exit 1), with all full response returns independently
computed from the first allocation. Missing sites are [2,3,12] and
[2,3,10]. Duplicate status is 1 with no lane writes/revision change;
full status is 2. Source SetContains/SetRemove expose only Bool, not a
previous value. Every complete and shorter allocation history is checked in the independent
model. Both fixed source fixtures additionally have a controlled ordinary Linux
observation of exit 1 after the original retained image passed the full gate.
These observations do not cover actual allocation denial, general Set source
admission, or public compilation.

## Shared layout, separate operations and authority

The existing `heap_map_fixture` frame/CLIF capture/layout/retained image
machinery is reused via a private read-only layout adapter over the sealed
SetGraph. The emitted operation abstraction retains a separate
layout opcode (`Map` or `Set`) or equivalent explicit instruction descriptor;
never translate SetInsert into MapPut, never attach a raw Graph, never
create a classifier/public authority from a Set proof. Retain the old
Map/Typed emission paths byte identical and use existing role geometry:
owner slots first; two words per result; only the first word is exposed as
a source status/Bool. The second word initializes to zero and remains
unwritten for Set operations; actual return RDX must be zero. Markers use
one checked monotonically numbered exact site per operation. Reserve and
Move/Drop use the original checked owner operations; result fields still
belong to source-specific typed result catalog. Native return is limited
first to canonically encoded Bool or u64 byte-domain contract/result; a
wider mathematical result is rejected before link.

Runtime agent's isolated `compile_heap_set_runtime()` (cfg(test)) has
`rable_map_create`, `rable_map_try_reserve`, `rable_set_insert(token,key)`
with reply RAX=status/RDX=0, `rable_map_get`, `rable_map_remove` first word
Bool and RDX=0, `rable_map_drop`. No map_put. Immutable read-only symbol
`rable_set_mode` is LE u64=1; no wide map marker. Verify exact object
symbols/imports and linked mode; ordinary map model cannot accept it.

Observer API is `HeapSetPlan { plan: HeapMapPlan, owner_keys: Vec<HeapSetKeyKind> }`;
`model_closed_heap_set_elf_checked` fixed Slots8, SetInsert distinct site,
Get/Remove reused only with exact Set mode and typed witness, no value
slot in Set plans. Actual complete/missing result mode is Set. A separate
Set-only matched token must compare exact proof graph, source-derived
owner/result/offset/marker plan and independent footprint against actual
observed wire roles, initialized neutral/stale lanes, mappings, identity,
full/short schedules and precise missing reserve. Reject other mode/tier,
changed source/plan/bytes, missing history, unsupported return before
link, and forged duplicate write. Keep one original non-executable 0400
image + held descriptor; no path/publication getter. Reobserve exact same
bytes before/after each proof history, no relink, no process. No native host authority exists in the emitter or model gate. A separate
private physical test gate accepts only these two exact fixed source kinds,
rechecks the original retained image and all histories, and launches once
under controlled bounds. These ignored tests are individually required in
CI after their model-only checks; no general launch or publication path is
provided.
