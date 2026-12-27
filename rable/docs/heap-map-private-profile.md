# Private first heap-map profile

This documents the deliberately narrow first heap-map profile. The source
and semantic gate now feeds the separate explicit model-only heap-map build in
the public-admission candidate; it is not the ordinary Rable collection API. The graph retains exact source bytes and source span
per operation. Its only constructor parses the existing raw Rable syntax and
rejects pending methods/traits, imports, declarations, helper functions,
non-`Alloc` effects, arbitrary contracts and all unrecognized statements.
The ordinary compiler and existing sequence/resource routes are unchanged.

The accepted one-frame graph has a no-argument verified u64 main,
immutable intrinsic result locals, exact `HashMap<u64,u64>` owner locals,
and a final literal or result-field return. All owner creation/move/drop
and direct call-scoped borrow kinds are checked structurally; every owner
must be explicitly dropped before return. Assignment, owner copies,
shadowing, alias locals, escaped loans, branches, dynamic operands, and
custom types/effects fail closed. The original profile was capacity 0/2/4/8; the public-extension candidate
selects exact minimum tiers with capacities 16/32/64/128/256/512/1024/2048/4096 also admitted. At most
two owners may be live, with eight distinct owner locals. Capacities through
256 retain 64 operations and three positive reserve sites; the sparse tier
above 256 allows only 16 operations and two positive reserve sites, with at
most two combined live/proposed mappings (196,608 bytes peak). A
zero reserve consumes no response. This is intentionally not general MIR
ownership or generic HashMap admission.

The source contract is exactly one finite disjunction of result equalities
to u8-domain literals. Projection is not proof: the separate
`heap_map_proof::verify` binds the exact graph to all full and shorter
available/denied schedules. It executes an elementary independent table
semantics, retaining every operation observation and complete state
including retired identities, and rejects any complete history violating
the exact source contract. A prefix missing a required response terminates
at that site without a state change. Complete histories retain the
unconsumed response suffix. This proof covers all finite choices in this
fixed one-frame closed model, not arbitrary heap programs.

Proposed layout is three little-endian u64 lanes per slot, tag 0/1, key,
value; 24 bytes total, alignment 8. This differs from the earlier
independent Store's proposed 17-byte abstract arithmetic; its contents,
identity and transaction semantics are layout-neutral. All three native
lanes require explicit initialized backing. On remove, only tag is cleared;
stale initialized lanes never constitute membership. Lookup scans all
slots. Fresh insertion selects cyclic first-free from key modulo capacity,
while replacement does not require free space. A denied reserve leaves
all owners, backing identities, revisions, and slots unchanged. Successful
growth builds a fully initialized new table, rehashes in old-slot order,
proves exact logical membership, retires old backing once, and preserves
the owner identity. Allocating a new target is an explicit choice; no-op
does not consume a choice. Move changes owner place only. Drop retires
the exact owner/backing once.

Intrinsic results are canonical distinct records (these record types must
not be user-declared):

| Operation | Exact status | Value |
|---|---|---|
| Reserve | 0 already sufficient, 1 grown, 2 denied | No source value field |
| Put | 0 inserted, 1 replaced, 2 full | Previous value only on replacement; otherwise 0 |
| Get, Remove | 0 absent, 1 found | Exact value when found; otherwise 0 |

The status makes zero a legal key or value without sentinel ambiguity.

Gate stages: separately project the same source graph into the earlier
independent Store, compare all histories and full states, then seal
a machine layout/emitter containing exactly those source operations.
Decoded machine comparison must bind original image, layout, actual
allocation choices and backing/retirement identities; it must compare
each initialized lane and observable result including denied/short
histories. Only after independent same-image checks may a separately
approved fixed benign physical fixture be executed. This structural and semantic stage alone supplies no physical allocator or
native proof; the explicit public build additionally requires exact model
validation of the retained isolated machine image.
