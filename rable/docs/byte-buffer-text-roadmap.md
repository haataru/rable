# From the current closed byte buffer to a source String

The [workspace command](../examples/workspace-command/README.md) is a real
mixed-effect Rable executable. It uses typed status equality, conditionals,
one owned Vec<u8>, checked indexing, explicit free and the one-byte I/O
operations. The present closed effect CFG cannot call arbitrary verified
library functions or borrow a heap slice as the pure text library's &[u8].
It also cannot return an owning Result variant. In particular, the
[hosted Rust String model](hosted-string-design.md) is not reachable from
these source operations. A successful demonstration of byte allocation
does not implement String.

## Implemented: initialized-prefix observation

The closed profile supports the checked observational operation
vec_utf8_valid(&v) -> bool, over the complete initialized prefix of a live
byte owner. It changes neither bytes nor capacity, accepts zero length,
and determines whether the entire initialized sequence is valid UTF-8.
The effect declaration still covers the actual allocation operations,
not a new ambient Io effect. The checker must reject a moved, consumed or
wrong-typed owner; the token is not constructible from a scalar.

The relation is implemented independently in the exact closed proof replay
and the reference evaluator, scanning scalar boundaries from index zero.
Reuse the scalar-byte grammar already expressed in
[utf8.rb](../library/text/utf8.rb); do not infer whole-string validity from
its existing weaker scanner postcondition alone. Establish exact boundary
and concat lemmas as specified in the hosted String design.

A native private byte-buffer observation scans its validated initialized
extent, never capacity slack. Define a distinct internal success boolean
and runtime-invalid-token error; the latter cannot silently map to
"invalid text" after static ownership admission. This native helper must
be added to the constrained linker import list only for programs that
use it. Keep independent decode/model validation fail-closed until the
helper's actual instruction and memory behavior is supported. Exercise
empty, valid ASCII and multi-byte scalars, overlongs, surrogates, out-of-range
scalars, incomplete tails, and rejected access to a consumed owner.
This operation enables validating an owned bounded
byte sequence without exporting a raw pointer or claiming a String type.

## Implemented: consuming typed text owner

The [owned String example](../examples/owned-string/) demonstrates the restricted `String` type in the closed effect profile. `string_from_verified_utf8(v)` consumes the byte owner and establishes exact UTF-8 of its initialized sequence on every reachable path. Invalid conversion is a proof refutation, not an unchecked cast or a runtime success flag. A prior query may guide control flow but never substitutes for the conversion proof. `string_into_bytes(s)` consumes the text and restores the original byte owner; no physical allocation, copy, or native retag is emitted. Byte reads, length and cleanup preserve the text invariant. Raw byte mutation of Text is structurally rejected. Tests compare emitted code with and without the proven marker operations and exercise real allocation denial.

[Fallible concatenation](../examples/owned-append/) of distinct valid Text owners now checks exact capacity and preserves both owners on denial; the corresponding Vec operation uses the same admitted transition. A general owning Result type for conditional conversion, heap slices, character indexing and general lifetime inference are still unimplemented in this profile. These require explicit type and ownership transitions rather than rebranding Vec or exposing mutable bytes through String.

## Generalization blocker

A literal effect range is expanded into a finite acyclic graph; it is not
a data-dependent loop proof. The first closed I/O profile explores 258
responses per read and deliberately limits read/write sites. Merely lifting
that cap would cause exponential path growth and would not establish a
stream invariant. To process a real file or dynamic string of arbitrary
admitted length, introduce runtime-dependent loops with inductive
invariants and ranking only where totality is justified, a symbolic
effect/memory proof rule for input bytes, and bounded heap slice borrowing.
Repeated reads can split a UTF-8 scalar across two chunks; maintain an
unvalidated byte owner or explicitly represented incomplete tail until
validity is proved for the complete sequence. No current source feature
should be advertised as that general-purpose String/stream capability.


The [owned UTF-8 example](../examples/owned-utf8/) now exercises proof replay, independent prefix validation, native execution and bounded decoded execution for normal allocation and denial. It is not a general String type or backend correctness theorem.
