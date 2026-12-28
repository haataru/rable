# Own O0 heap-associative caller parity, first private boundary

This is a source plan only. The first accepted input is the original
Slots8 `VerifiedHeapMap` (u64 key and value) or distinct
`VerifiedHeapSet` (only its existing sealed Copy-scalar key catalog).
The plan retains the exact proof and original source span/site records.
A Set is never converted into a Map Graph, even though its storage engine
uses the same physical table layout.

## Runtime boundary, not a second map implementation

The existing compiler-owned `rable-runtime/native/linux-buffer.rs`
storage runtime is retained. It is still compiled by the established
Rust compiler path, in the exact separate Slots8 Map or Set mode.
Replacing the caller code generator therefore does not remove this
runtime/toolchain dependency, nor does it prove arbitrary map use.

The unchanged model bounds are capacities 0/2/4/8, 24-byte slots
(tag/key/value: three full u64 lanes), at most two live owners and one
temporary rehash table. Probe start is the canonical key word modulo
capacity; probing observes the complete cycle, including past tombstones,
so a later matching key is not duplicated. Removal changes the tag only
and preserves stale key/value bytes. Existing successful reserve
allocates an independent backing, rehashes occupied entries, preserves
logical owner and peer identities, then retires the old allocation.
No-op reserve consumes no response; denial consumes precisely a denied
allocation and leaves old bytes, owners and revisions unchanged. Set
insertion remains its own idempotent runtime operation, with no writes
or allocation on an existing key and no accessible payload.

The plan binds all finite histories, including unused choices and exact
missing-positive-reserve boundaries. Independent Store footprint is
recomputed before machine emission; proof snapshots, old payloads,
status values and full terminal return are compared. Set mode requires
the previously sealed independent references, exact duplicate/no-write
events, neutral payload and typed identities. This retains the existing
reference and x86 observer as separate validation authorities.

## Caller ABI and future emission

Only fixed catalog direct runtime calls may be emitted. Owner roles
are opaque positive runtime handles, never addresses. Frame observer
roles are contiguous owner words, two result words per source result
(inaccessible spare word for Reserve or Set), and one marker word.
Each packet must carry its exact original operation, source ordinal,
typed literal words, destination role IDs and runtime ABI. Full scalar
returns arrive in RAX, pair returns in RAX/RDX. Guard status domains,
and require Set pair RDX==0 before publishing its typed status/presence
word; never store the neutral lane. Signed i16 Set keys use the
existing zero-extended 16-bit wire encoding, not the ordinary
sign-extended scalar calling convention. Move captures the old handle,
checks vacant distinct destination, clears the source then installs the
same handle. Drop checks zero runtime reply before clearing that owner.
Store marker ordinal+1 only after the actual operation/result transition.

A subsequent private emitter must replan from the immutable proof,
capture real E8/move and marker instruction ranges, derive the unchanged
HeapMapPlan / HeapSetPlan from those bytes, bind the exact linked caller
and fixed runtime mode, and compare every complete/incomplete finite
history against the actual independent decoder. No zero-offset
placeholder machine sidecar is generated here. Existing public
Map/Set profiles remain unchanged; wider tiers, typed Map, iterators,
arbitrary native programs and host execution remain outside this plan.
