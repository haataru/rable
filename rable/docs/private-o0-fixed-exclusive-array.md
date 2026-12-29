# Private own O0 fixed exclusive array: first checked mutation

Source-only candidate from accepted private/ordinary 1e202c8e. Neither the
new route nor its independent observer has been compiled or run yet. No
normal/default compiler route, host process, raw pointer API or new public
build command.

Two original straight-line total functions, one closed verified root and
one internal immutable exclusive fixed-array reference formal. The owner
is a mutable, nonempty scalar array of 1..64 cells, with complete original
type and fixed extent. The leaf has exactly one old constant-index read
followed by exactly one constant-index store of a typed literal or
literal-snapshot local, returning the original old scalar. An original
distinct adjacent proved Bounds check is demanded for each dereference.
Root calls may repeat sequentially on the same owner or select distinct
owners; explicit constant-index owner loads keep their original proved
bounds. Root array staging preserves complete logical values, including
copies, before publishing ascending frame slots. Existing shared_ref
admission remains unchanged.

The old read uses the existing checked fixed-cell read, the original
source literal is encoded into RCX, and a separate test-only fixed
exclusive cell store takes RDI and RCX with checked length/index. RAX
retains the old scalar. The shared observer is unchanged. The separate
exclusive observer reuses only neutral decoded instruction, frame and
snapshot helpers, checks exact source-bound call geometry and effective
write address, observes the full caller frame before/after the one
actual store (exactly its selected cell may change), and verifies the
complete owner, all peer/other bytes, callee-saved registers, return
destination and full process exit word. The independent source trace
evaluates original values and obtains the actual exclusive post-state
from the concrete original interpreter's Invocation, not from ensure,
emission metadata, CPU addresses or a fabricated effect. Full original
root execution agrees independently.

The negative checks reject a substituted read in place of store even
when old scalar return is unchanged, shifted store address, altered RHS,
invalid write index and detached owner metadata. The existing original
reference policy still accepts shared-only, dynamic or multi-write
programs but they are explicitly outside this tiny route.

Future guarded acceptance: test exact prefix
o0::fixed_exclusive_array:: (3 tests); old fixed shared (3), dynamic
shared slice (3), sum (3), Copy and independent x86-model/semantics
corpora; ordinary and effects feature integrations; workspace and
standalone fmt/strict Clippy with each feature configuration; release
check. Do not select ignored host tests. No native launch permission
follows from this candidate.

Remaining ordinary reference parity gates include arbitrary source RHS
operations, multiple writes, direct partial dynamic windows, empty
windows, dynamic checked indices, child/subslice and nested forwarding
with whole-origin reservations, multiple reference arguments, copy
aggregate returns and hidden out ABI, recursion/general graph, selected
object emission. The new route does not authorize any of these.

## Combined common acceptance inventory

The original exclusive branch's corrected signed tip df8dc7e1 passed all
227 selected model/library regressions, both formatting checks, strict
no-feature/ordinary/effects Clippy, strict standalone x86 Clippy, and
ordinary release library check in isolation; its designated physical
smoke remained ignored. This new combined tree merges that exact tip
with 2a38c22d, retaining the already integrated Fold/Stream and ordinary
routes. No generated process or CI acceptance is implied by the merge.

In the assigned guarded lane, from the rable workspace, check exact
clean commit identity and run the complete ordinary and Fold/Stream
inventory in private-o0-full-owner-shared-slice.md. Add these three exact
private exclusive source/actual-machine checks to that inventory:

```sh
cargo +1.100.1 test --locked -p rable-codegen --lib o0::fixed_exclusive_array::tests::exact_old_scalar_write_and_repeated_distinct_owner_chronology -- --exact --test-threads=1
cargo +1.100.1 test --locked -p rable-codegen --lib o0::fixed_exclusive_array::tests::same_old_return_wrong_store_and_source_owner_rejected -- --exact --test-threads=1
cargo +1.100.1 test --locked -p rable-codegen --lib o0::fixed_exclusive_array::tests::original_valid_read_only_dynamic_and_two_write_shapes_remain_unadmitted -- --exact --test-threads=1
```

Require one nonignored test selected for each command; retain the
existing Fold/Stream/implicit-owner proof and model checks, no ignored
native launches. No feature gate, production/default path, or reference
admission policy changes in this integration.
