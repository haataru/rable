# Private deterministic heap-map dialect classification

A structural classifier for a future extension of the existing heap-map
profile parses one closed source envelope. It examines declared owner and
result types, never key/payload text, comments or a failed proof. The same
parsed function is passed exactly once into the chosen projection. No typed
proof, native link or publication path uses this classifier yet.

* `HashMap<u64,u64>` with unparameterized `MapPutResult` / `MapLookupResult`
  remains legacy. `MapReserveResult` is shared. The original source-bound
  legacy minimum tier is selected from every exact reserve target.
* A map with another declared key/value shape or a parameterized put/lookup
  result requests the typed dialect. The existing typed projection checks
  supported Copy scalar shape, exact casts, result payload type, owner
  identity, explicit cleanup and Slots8 capacity. Non-u64 owner + only a
  reserve/drop sequence is therefore typed even without a payload result.
* Any unparameterized put/lookup result combined with a typed declaration
  is rejected even when it belongs to a different owner. A typed graph can
  contain several compatible explicitly typed owner shapes; those require
  exact parameterized result types for every payload operation. Unknown,
  malformed and unsupported declarations are rejected, not a selection cue
  that can retry the other projection.
* Ambiguous all-u64/u64 reserve-only programs remain legacy; typed literal
  syntax or an alternative return type by itself does not change dialect.
  Neither graph can convert into the other. The classifier returns a sealed
  wrapper with read-only graph access, not an admission or proof token.

Integration with the separately accepted public256 release must preserve
its exact Slots256 legacy shape horizon and 128/256 tier branch in the
shared `LEGACY_MINIMUM_HORIZON` and `minimize_legacy_tier`; this branch is
based on the earlier typed source tree whose legacy maximum is Slots64.
The classifier never selects Slots4096. The typed graph remains Slots8.
Retain both original projection APIs and tests; no emitter/codegen changes
here. Future proof selection must verify the chosen sealed graph directly
rather than reparse or call one verifier after the other fails; public
legacy byte identity and the selected-proof linker token must survive the
separate integration. Typed proof supports wider return domains than the
restricted byte-sized native profile, which must continue to reject those
before linking. This document and pure tests are not public typed support.
