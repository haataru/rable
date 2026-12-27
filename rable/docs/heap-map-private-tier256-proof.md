# Explicit private Slots256 heap-map source/proof tier

The explicit source/proof tier introduced `lower_source_with_tier(..., Slots256)`
and `verify_with_tier(..., Slots256)` for literal 128/256 slot capacities.
The separate public activation candidate classifies a single checked source
snapshot under the Slots256 shape horizon and selects Slots256 exactly for
128/256; existing Slots8/16/64 retain their previous minimum tiers and
runtime routes. Generic limits and all other profiles stay unchanged.
An explicit private proof/image alone cannot confer public build authority.

Slots256 has max256 slots, exact initialized 24-byte slot size, at most
6144 bytes per mapping (not page rounded), two live owners, at most
three positive reserve sites and 64 statements/operations within the
existing graph rules. The modeled temporary peak is bounded at 768 slots
or 18432 bytes (two live backings + one proposed target). Every reserve
checks multiplication, mapping size and checked live-plus-target bytes
before consuming a positive allocation answer. The independent proof
checks initialized capacities, live byte sum, unique occupancy/member
relation, owner/backing identity and every full or short response history.
The model work bound is not actual heap capacity or target OS assurance.

The isolated test has 3 positive reserve sites (128, peer256, 256) and
one zero no-op. It checks all 15 histories, collision wrap and exact
old-slot-order reinsertion, fresh backing and untouched peer on success,
no state change on denied growth, stale initialized lanes after removal,
move/drop and full return contracts. Wrong smaller tier, unsupported minimum selection,
invalid/overflow capacities, unsupported key shape, more than three
positive requests and false contracts fail closed.

Source proof alone is not native codegen or public support. The activation
candidate requires the exact source-selected proof, wider independent
reference/byte-footprint/decoded-image gate, and same held original with
atomic no-clobber publication. Compilation never launches the generated
program. Controlled fixed Linux observations remain a separate release
check, not a guarantee of physical allocation histories.
