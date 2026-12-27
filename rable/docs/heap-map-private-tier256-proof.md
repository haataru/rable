# Explicit private Slots256 heap-map source/proof tier

This candidate extends only explicit source graph and finite proof
selection. `lower_source_with_tier(..., Slots256)` and
`verify_with_tier(..., Slots256)` may admit the new 128/256 literal slot
capacities along with the prior powers of two. Public minimum-tier selection
still uses the exact Slots64 horizon and rejects 128/256 without trying
another route. Existing Slots8/16/64, generic limits and all other profiles
stay unchanged.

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
move/drop and full return contracts. Wrong tier, public selection,
invalid/overflow capacities, unsupported key shape, more than three
positive requests and false contracts fail closed.

This source proof is not native codegen or public support. A separate
wider reference/byte-footprint/decoded-image gate and explicitly
approved fixed Linux observations must pass before any activation of
this tier in the existing explicit heap-map build.
