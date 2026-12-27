# Explicit wider private heap-map source/proof tiers

This is a source and independent finite proof candidate only. Default
`heap_map_graph::lower_source` and `heap_map_proof::verify` still select
`HeapMapTier::Slots8`. No other profile, ordinary source, public CLI or native
runtime admission is widened here.

The explicit `lower_source_with_tier(source, tier)` and
`verify_with_tier(source, tier)` APIs seal the chosen enum in the graph along
with its exact UTF-8 source. The same source with identical operations in
different tiers produces distinct sealed graphs. A consumer must bind the
tier as well as the source, layout and graph; no inference from the observed
maximum or fallback to a larger tier.

| Tier | Exact admissible capacity in slots | Peak logical slots |
|---|---|---|
| Slots8 (unchanged) | 0, 2, 4, 8 | 24 |
| Slots16 (private candidate) | 0, 2, 4, 8, 16 | 48 |
| Slots64 (private candidate) | 0, 2, 4, 8, 16, 32, 64 | 192 |

All target capacities are validated before replay, with checked
capacity-times-24-byte extent. Slot 1, non-powers of two and any capacity
exceeding the exact tier are rejected. The peak bound accounts for at most
two live owner tables plus the next fresh target table before retiring the
previous backing. Allocation denial never counts as a model budget failure.
The other fixed bounds (64 operations, eight owner locals, at most two live
owners, three positive reserve sites) are unchanged; all full and
shorter complete/incomplete finite response histories are retained.

The additional independent model tests exercise capacities 16 and 64:
collision/wrap, exact old-slot rehash order, preserved peer identity and
bytes, no change on denied allocation, tag-only deletion preserving stale
initialized lanes, full return contracts, cleanup and invalid source/tier
negative cases. They cover all 15 histories for each three-site source. The
existing Slots8 tests stay intact. These are isolated source/model
obligations; a separate larger-extent byte/runtime/decoded-machine gate
and explicit approval must precede new native or public admission.
