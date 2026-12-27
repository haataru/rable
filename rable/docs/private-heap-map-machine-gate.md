# Private heap-map machine correspondence gate

This describes the fixed-fixture acceptance gate for the first genuinely
allocated associative owner. The distinct explicit heap-map build candidate
reuses the independent model comparisons for new admitted closed sources.
The fixture gate does not itself admit arbitrary source, arbitrary input,
host execution or a new general pointer ABI.

## Exact scope

The staged source graph is a straight-line, one-frame, literal-operand
profile with canonical `HashMap<u64,u64>` owner and the private result
records. It permits create/reserve/put/get/remove/move/drop only, has at
most 64 operations, two live owners, and three positive reserve sites. Only
capacities 0, 2, 4 and 8 are admitted. An empty owner has no allocation.
No external callbacks, borrowed iterator, generic hash/equality, non-Copy
keys/values, nested call graph, filesystem or other runtime effects are
included. A source must explicitly drop every remaining owner. The
ordinary owner/sequence admission routes must remain unchanged, and a
rejected map graph must never fall back to another profile.

The proposed machine layout is **24 bytes per slot**, three little-endian
u64 words `(occupied, key, value)`, at offsets 0, 8 and 16. The occupancy
word is exactly 0 or 1. This differs deliberately from the 17-byte logical
model extent, and does not change it. The exact length of an observed map
allocation is `capacity * 24` with checked multiplication, not the Linux
page-rounded mapping extent, a pointer value, or a preallocated inline
array masquerading as a heap. Initialization covers all words. Vacant
payload words may be stale; they are still initialized and included in
snapshots, but are never members. Key/value lanes are full-width, not
truncated to process status.

The conventional owner-runtime path already uses checked fresh allocation,
private owner tokens, model-only reserve responses, and release-on-commit
transactions. Reuse those invariants and the exact linker/object validation
rather than introducing a public allocator capability. This first map
layout is separate from the byte-Vec 64-byte machine profile: map rehash is
not a raw Vec append or prefix-copy grow. It needs a fresh zero-initialized
slot table, exact reinsertion in old slot order, and retirement of the old
mapping only on successful commit. Same/lower reserve is a no-op, does not
consume an allocation response, and must not allocate. A denied reserve
consumes one response, does not mint a backing identity or modify any slot,
and must not release either old or peer backing. A successful rehash keeps
owner identity, changes backing identity, and preserves the exact logical
key/value relation and stale-vs-occupied distinction. Dropping an empty
owner needs no backing release; each allocated owner must release exactly
its current backing once. No direct source access to runtime handles.

## Gate composition and failure boundary

The implementation must bind the exact fixed source text, canonical parsed
graph and proof object to a single candidate emission and its actual
instruction/marker and call-site plan. The proof checks every finite reserve
history and all exact return-contract outcomes. The reference receives the
source graph independently of the emitter's plan, not a reconstruction
from decoded output. A separately implemented logical associative oracle
and physical byte-footprint oracle determine the expected operation order,
status, full previous value, exact initialized slot bytes, owner identities,
move/drop, and live/retired backing transitions. A decoder observes the
machine instructions and actual syscall/memory events from that one retained
original ELF; emitter metadata must be checked against decoded locations,
not used to manufacture a trace. A proof finding not proved, unsupported
shape, invariant error, missing expected marker, wrong code/bytes/argument,
unknown primitive, unexpected access/response, missing release, extra event,
changed ELF, or model fuel exhaustion rejects the candidate.

Each operation compares its exact source site, operation variant, raw
arguments and full return registers; abstract results must be independently
derived from the source/reference rather than from runtime return codes.
A create event binds a fresh positive runtime owner token to the exact
modeled owner identity. A successful reserve binds an actually observed
fresh mapping to the modeled new backing identity and retires only the
modeled old backing. Every live backing has a distinct raw mapping and its
actual complete initialized bytes match the reference projection. The
normalization table follows lifetime events; an address reused after a
release is not authority for the old allocation. Every operation observes
all live owners, not only the active map, preserving untouched peers. Move
must update source place/role and preserve the same token and backing; no
allocator calls or heap accesses occur merely to move the owner. Drop
removes the exact owner and its backing, and all final live mappings and
owners must be absent. Exact modeled heap access footprints and allocation
lifecycle events must account for the decoded observed events; counting
queries or final exit status is not enough. Terminal result is compared at
full width before the fixed u8-range process status boundary.

For K bounded positive reserve sites the gate enumerates every distinct
Boolean schedule of each length 0..K, not only all-available or denial of
the first allocation. A full schedule must complete, compare all state and
observations, and report exact consumed and unused response counts. A
short schedule may complete early (e.g. no-op second reserve), or fail
specifically because a response is required at the next actual positive
reserve. The expected completed prefix must agree before the precise
missing-response boundary; a generic trap is not sufficient. Any schedule
longer than K fails the explicit profile bound. Neither a denied allocation
nor a model-horizon failure may be confused with ordinary absence/full.
An exact captured image must be checked for unchanged bytes before/after
every history. The initial gate retains a non-executable image and contains
no launch path; any later physical fixed test requires separate review and
approval of the exact source/image/rule, never arbitrary user control.

## Fixed source matrix

The test-only sources in
`compiler/rable-codegen/src/heap_map_gate_fixtures/` exercise independent
source programs (not a single canned graph). Each row's expectations are
literal consequences of its own source, checked against proof and model.
Schedules below use lexicographic bits D=denied, A=available.

| Fixture | K | Complete source returns | Required coverage |
| --- | ---: | --- | --- |
| `collision_rehash.rb` | 3 | 0,0,0,0,93,93,93,93 | initial zero/full, capacity 2 full table, cyclic wrap, full replacement returning `u64::MAX`, remove predecessor followed by successful lookup of collider, absent remove, maximum key carrying zero payload, independent reserve 4 then 8, rehash ordering, move, drop |
| `peer_move.rb` | 3 | 0,0,41,41,0,0,41,41 | two distinct owners with same key and different value, one grows while the other retains exact backing and bytes, full replacement, owner move, drop unrelated map, subsequent peer lookup and final release |
| `zero_and_noop.rb` | 2 | 0,0,0,0 | zero target reserve consumes no response; successful first target makes second reserve a no-op (one consumed, optional unused response); denied first reserve makes second consume another; all absence and cleanup exact |
| `full_probe_hole.rb` | 3 | 0,81,0,81,0,81,0,81 | fully occupied eight-slot table, complete cyclic full probe, deletion and replacement past stale hole, old value 81, rehash exact placement, independent peer preserved |

For all three K=3 fixtures every prefix shorter than K is incomplete; the
third completes on `[A]` and leaves one unused response on `[A,D]` and
`[A,A]`. Both `[]` and `[D]` are incomplete for the third. Gate expected
all-available results are 93, 41, 0 and 81, respectively. The model-only matrix covers 52 histories (29 complete, 23 missing). A separate fixed physical gate initially includes only the first three sources and does not widen to the fourth. If a source or graph
cannot verify under these exact finite histories, fix the actual cause;
never weaken expected values, drop coverage, or auto-promote this profile.

Required negative tests include wrong return contract, unsupported type or
capacity, unsupported operation, forgotten drop, use-after-move/double
drop, returned mismatched payload, inconsistent site ordering, unexpected
syscall/access/mapping, omitted release, altered initialized slot/peer,
wrong owner token despite identical bytes, missing proof/unknown status,
and overlength or exhausted schedules. Each negative must fail before any
publication or physical launch. Existing gates and fixed approved native
regressions remain independently preserved.

The public-extension candidate selects the minimum tier from all stored literal reserve sites before proof, uses the same exact wider retained-image model comparison, and keeps fixed private wider artifacts ineligible for public publication. See [minimum-tier selection](heap-map-minimum-tier-selection.md). No generated process during any explicit build.
