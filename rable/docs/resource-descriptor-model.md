# Pure compositional descriptor table

The target-independent `rable_semantics::resource_descriptors` module
implements the logical table proposed in the
[resource execution boundary](compositional-resource-execution-boundary.md).
It does not evaluate arbitrary source functions or grant execution admission.
The separate structural plan and its evaluator must establish the exact
graph, role and call correspondence.

The table contains four logical descriptor slots and a monotonically
increasing first-unused generation. A slot can be reused after retirement,
but a generation is never reissued; checked generation exhaustion is an
error with no state change. An empty object has a live descriptor even at
zero capacity. Its internal ID is opaque to source expressions. In model
observations an epoch permits a freshness test and equality identifies
the same abstract object.

Each descriptor has one owning binding, either a frame/local place or
an explicit pending return packet. Moves and Take arguments transfer the
binding without copying the payload. Begin-return removes local ownership
into an activation's unique packet; accept-return transfers the very same
descriptor to a vacant destination in a different activation. The evaluator
is responsible for verifying which destination and activation are correct,
and that every other owning local is accounted for.

A lent object retains its owning binding, suspended while any loan exists.
Multiple shared borrows may coexist only from the same origin into the same
call frame; an exclusive borrow is alone, and cannot be forwarded as a
new owner origin. Shared borrows allow observations, never updates. The
table checks each local binding for uniqueness across all distinct records
and loans. The per-descriptor loan bound is eight; the evaluator checks the
separate call-wide parameter, depth and resource-profile limits. Releasing
the last loan restores owner access to exactly the same descriptor.

The initialized byte prefix and exact capacity are separate, with
length ≤ capacity ≤ 64. The fixed array is ordinary mathematical data in
this model; its spare cells are not exposed by reads or observations.
Reserve-to consumes an explicit abstract response only when growth is
needed. Lower/equal targets succeed unchanged, available growth preserves
identity and prefix with exact new capacity, denial preserves the entire
table, and above-profile requests return a distinct error. Push appends
one byte when spare capacity exists, or returns false unchanged. No
operation implicitly grows. Out-of-prefix access has no ordinary byte
result. Failed binding, permission, and size checks leave the table
unchanged.

The model's direct tests cover zero, 1, 63 and 64 capacity, four simultaneous
identities, retirement and reuse, generation exhaustion, exact growth
and denial frames, aliasing and role conflicts, nested transfer packets and
fresh/old provenance. A separate test drives the table through the
existing independent nested resource-reference fixture under all four
two-response schedules, comparing exact prefix/capacity observations,
identity relationships, statuses, resource peaks and cleanup. The expected
reference events do not choose the table operations.

These are ordinary finite logical tests and do not prove a general
translation theorem. In particular place validity under the typed graph,
scalar operations, argument order, whole-call cleanup, global work/depth
bounds and normal-return obligations still belong to the separate
ResourceProgram proof and evaluator. There is deliberately no physical
storage behavior, target artifact or external operation in this module.
