# Private typed associative source projection

This is a structural, closed source graph only. It does not grant verification,
native admission, a public build profile or arbitrary heap-map operations.
The existing untyped u64-to-u64 source/verification/build model is unchanged.
There is no conversion from TypedGraph into the legacy Graph.

The structural, proof and private model stages below retain their original
scope. The later [source-selected activation candidate](private-typed-map-dialect-classification.md)
adds a distinct public Slots8 typed model-only build token; it does not
widen the underlying graph, admit full-width returns or enable HashSet.
Candidate acceptance and package smoke are separate.

The single standalone verified main has no parameters or imports, exact Alloc
effect, one finite disjunction of exact scalar result equalities and a final
return. Its return type can be bool, u8, i16 or u64. These are mathematical
return values; no full-width process exit code is claimed. Map owner types are
exact built-in Copy scalars from those four types. No HashSet source, user
types, pointers, arrays, nested owners, dynamic calls, escapes or coercions are
admitted. No globals, functions besides main, branch, loop, methods or
arbitrary expressions are admitted.

Example projection input:

    #[verified] fn main() -> i16 effects [Alloc]
    ensures { result == cast::<i16>(-1) || result == cast::<i16>(0) } {
        let mut m: HashMap<u8, i16> = map_empty();
        let r: MapReserveResult = map_try_reserve(&mut m, 2);
        let p: MapPutResult<i16> = map_put(&mut m, cast::<u8>(1), cast::<i16>(-1));
        let g: MapLookupResult<i16> = map_get(&m, cast::<u8>(1));
        map_drop(m);
        return g.value;
    }

Map keys/values and return contract literals are explicit exact typed integer
casts, or bool literals. A cast can wrap a single integer literal or a
negative integer literal, not silently truncate or convert an already typed
value. Negative i16 values are encoded as zero-extended 16-bit two's-complement
(e.g. -1 is 65535, not u64::MAX). The same MIR canonical scalar witness and
encoder feed the independent typed owner store. Status stays u64 and is
separate from a put/lookup payload's value type; Reserve has only status. A
value projection may return only the exact main return type, without coercion.
The future proof/semantic bridge must establish exact result values over all
finite allocation histories, including absent results (canonical zero payload
plus distinct status as in the existing map convention).

The immutable owner catalog is indexed by lexical owner IDs, including moved
and retired locals. A move requires equal exact source/destination collection
type. The result catalog is indexed by exact result ID and retains
Reserve/Put<V>/Lookup<V> shape. Lowering shares the original AST source envelope,
lexical owner tracker, borrow-role and lifetime restrictions, reserve
constraints, operation storage and source spans. All operands and graph
operations remain source-bound; private typed metadata cannot be constructed
from raw bits. The initial typed graph retains only Slots8 capacity, at most
two live owners, eight owner locals, 64 operations and three positive reserve
sites. No implicit tier selection or widened fallback is present.

The next private stages are source-bound finite typed proof, exact independent
semantic/physical-slot comparisons, a dedicated machine observer that retains
identity and type witness, and a separate typed emitter gate. An independent
typed proof/reference must precede machine admission; the old u64 backend
cannot be used merely because its slots could physically hold these bits.
HashSet remains a pure typed semantic facade: duplicate insertion changes no
revision or stored slot, so silently treating duplicate as raw MapPut would
not be a valid lowering.

## Finite typed return proof

The private verify_typed(source) API constructs a VerifiedTypedHeapMap only
from lower_typed_source. It independently checks the entire source-bound
catalog (including operations beyond a missing allocator answer). The
elementary proof table transition engine is reused internally, not the
legacy source verifier. A separate immutable witness map binds each minted
owner identity to its exact map type for its full live and retired lifetime.
Every step checks all initialized slots under that identity's kind, including
stale vacant lanes, and exact typed results; status is distinct and absent
payload zero is canonical for the recorded value kind. A move cannot retag
the same word into a different scalar kind. The proof records both before
and after observations, complete typed return or missing allocation boundary,
consumed/unused responses and the exact boundary state.

All 2^K full and shorter finite choices are enumerated, including unused
responses caused by a no-op reserve. Every completed history must satisfy the
exact typed return disjunction; a false contract reports a typed
counterexample. Only after the independent elementary proof succeeds, each
history is replayed by the independent typed Store and raw 24-byte footprint
bridge. Exact before/after state, immutable witnesses, result ID/type/status/
payload, completion/missing site/owner/target, consumed/unused responses and
the typed returned value must match. The sealed proof retains both histories
and reference evaluations for the next private machine gate.

This is exhaustive finite model verification of the admitted source profile,
not a new general solver, native lowering, physical execution, or public
build permission. A negative signed full-width result or u64::MAX is a
mathematical scalar, not a Linux process exit code. The eventual native gate
must independently bind the same original graph and image to decoded machine
observation, with explicit return/exit representation limits.

## Private machine-model gate

The typed proof is now a separate test-only input to the existing one-frame
object emitter. A file-private read-only EmissionGraph adapter shares frame
geometry, call/marker capture, object linking and canonical word runtime
without manufacturing a legacy Graph or proof. Typed payload words receive
their own bounded canonical upper guards (bool/u8/i16); the ordinary
u64 map path emits the same operations as before. The linked typed wrapper
retains a clone of its sealed source graph and the original nonexecutable
mode-0400 ELF. It exports no path, publication, mode-change or execution
authority. Only the closed fixed-source physical test child may act on its
private held original after the exact gate; the old public profile cannot
take this wrapper.

Only the first Slots8 typed model profile is supported here, with a bounded
u64 status/literal or u8 payload/literal return and all allowed/actual
returned words within the Linux byte-status boundary. Full-width i16,
u64 payload or bool return remains mathematical and is refused before
linking. Negative i16 keys/payloads still live in exact 16-bit canonical
lanes and are independently checked in the decoded machine trace.

The two fixed typed test sources contain collision, stale hole, replacement,
peer preservation, rehash, move and drop, with three allocator sites each.
Their 30 full/short schedules were compared against the exact proof and
independent typed bridge over retained machine images (16 completed and 14
missing-response boundaries). The typed gate derives the complete frame/owner/result/marker
catalog from source independently, checks exact retained image identity,
decoded typed ownership and canonical stale lanes, old exact raw ordered
events and bytes, and exact exit or missing-response boundary. Negatives
include same-bit retyped source, cross-kind operand/result/owner, false
contract, oversized exit, stale type word, wrong plan/offset/return and
missing allocation extent. All model and preflight tests do not launch a
generated ELF. This original private route has no public publication
permission; the later selected typed route described above uses separate
source and retained-image publication tokens.

## Controlled fixed Linux observations

Two explicitly ignored fixed-source tests each rerun all 15 histories on
the same held original before changing mode 0400 to 0500 and observing one
bounded normal Linux process. The i16-key/bool-value map with a u64 status
returned 1; the u8-key/i16-value map with signed stale/replacement payloads
and a separate bool-key/u8-value peer returned 73. Both fixed tests passed
locally. The original mode and bytes/metadata are checked afterwards.
Replaced, changed, wrong-mode or multiply linked images fail preflight.
These observations cover the ordinary normal exit, not a physical allocation
denial history, arbitrary programs, full-width scalar return, or physical
heap trace. The fixed ignored tests are individually selected in CI after the
model suite; no default launch and no native HashSet are admitted.
