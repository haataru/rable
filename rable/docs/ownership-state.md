# Static ownership state

`rable_mir::ownership` is a checked transition system for direct, typed places. It is not a new source-language feature, a proof of native memory safety, or a verifier for arbitrary serialized MIR. Today's lowerer still gives owned aggregates its existing copy semantics.

## Slots and permissions

Start a frame from a previously type-checked local table and mark initialized inputs explicitly. Locals and static declaration-order record fields are places. Nested records split into leaves; an empty record and an entire array each occupy one indivisible leaf, including a zero-length array. The model rejects reference, slice and sum types (including inside arrays) instead of making assumptions about aliasing or active payloads. Types and field trees are assumed to come from checked declarations; this layer does not validate resource limits or nominal declarations. The current algorithm scans leaves and loans rather than optimizing indexing.

Each leaf is definitely empty, definitely live, or maybe live. Initialization requires every covered leaf to be empty. A transfer requires fully live source, definitely empty destination, exact type equality, disjoint paths and no overlapping loan; the complete preflight precedes either modification. A drop empties fully live leaves under the same loan restriction. These are consumption obligations, not statements about a physical allocation or a destructor implementation. Partially moved records can be completed or their remaining fields disposed of individually. A clean frame exit requires no possible loan or possibly live leaf. Returning owned outputs will require a separately checked transfer out of the frame.

A loan site identifies one static place and shared/exclusive mode. Disjoint fields can be borrowed independently; overlapping loans are compatible only when both are shared. Access via the owner, or via a particular loan, is checked separately. Ended loans confer no access. An exclusive access requires a mutable owner; source binding rules and scope are still the lowerer's responsibility.

## Control flow

Clone the incoming state at a branch. Join equal leaf states unchanged and unequal states to maybe; keep the union of loan sites. A loan can authorize access or be ended only when active on **every** predecessor. Even a merely possible loan still prohibits conflicting direct access, moves and drops. End a branch-local loan before joining if no handle must escape. Joins fail rather than merge distinct target/mode bindings for a single site.

For a loop, check the entry and **all** back edges (including continues) with `head.accepts_edge(edge)`, and check the body from the same head. A head covers an edge exactly when joining it into the head leaves the head unchanged. Include zero iterations on paths that may exit immediately, and join all breaks into the exit. This state API checks an invariant supplied by its caller. The separate [CFG ownership plan analysis](ownership-cfg.md) discovers conservative incoming states over explicit events.

## Integration boundary

`OwnedPlace::from_mir` converts direct `Place::Local` and nonempty `Place::Field` paths. Dereferences, indexed places (even those with a constant expression), and malformed projections fail closed. No existing source form bypasses the compiler's `lower/loans.rs` nonescaping lexical check. No allocation identity, buffer range, or pointer arithmetic is represented by a place here.

Before admitting owned heap operations, add explicit ownership-changing MIR statements; bind just the tracked locals to a function frame (never interpret a copy assignment as a move). Coordinate region entry/exit in `lower/stmt.rs` and `lower/loans.rs`; connect transfer functions to **every** reachable statement and CFG edge, including returns and failed operations; validate effects of calls and bind owner slots to logical allocation identities before VC checking. Runtime/reference execution and native code generation must implement that same contract. Until these links are tested end to end, isolated transition tests are not evidence that Rable source programs support heap ownership.
