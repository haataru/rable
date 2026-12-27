# Private deterministic heap-map dialect classification

A structural classifier for the existing heap-map
profile parses one closed source envelope. It examines declared owner and
result types, never key/payload text, comments or a failed proof. The same
parsed function is passed exactly once into the chosen projection. The
activation candidate uses this classifier for the existing heap-map build.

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

The combined activation candidate uses a single private capacity draft
`LEGACY_MINIMUM_HORIZON` with 4096 capacity and the earlier 64-operation/
three-positive-reserve parsing horizon. The draft seals only its exact
minimum tier after rechecking every stored site: through 256 slots retains
64 operations and three positive reserves; 512/1024/2048/4096 selects the
sparse Slots4096 tier with at most 16 operations and two positive reserves.
The distinct typed projection remains Slots8, with no draft widening or
legacy fallback.
The selected proof wrapper verifies the chosen graph directly, not a second
parse or another verifier after failure. The legacy linker still requires
its previous proof token, and exact byte-identity checks compare the old
link route with the classified public route in every legacy tier.
The typed public token is separate from the legacy token; only a selected
proof can reach it, and only the retained original with exact matched
canonical roles, plan, raw bytes and decoded complete/short histories can
publish without clobbering. Typed proof supports wider return domains
than the restricted native profile, which rejects these before linking.
Compilation never executes a generated process. The fixed physical tests
are independent and do not imply arbitrary OS/allocator refinement.
