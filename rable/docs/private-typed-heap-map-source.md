# Private typed associative source projection

This is a structural, closed source graph only. It does not grant verification,
native admission, a public build profile or arbitrary heap-map operations.
The existing untyped u64-to-u64 source/verification/build model is unchanged.
There is no conversion from TypedGraph into the legacy Graph.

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
