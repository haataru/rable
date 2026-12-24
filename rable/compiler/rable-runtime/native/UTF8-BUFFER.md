# Experimental initialized-prefix UTF-8 observation

The optional `rable_buffer_utf8_valid(token: u64) -> i64` function observes a
live byte buffer without allocation or mutation. It returns 1 for a
well-formed UTF-8 sequence of Unicode scalar values, 0 for ill-formed
bytes, or -1 for an invalid token. Distinct from the older general buffer
status convention, -1 here means invalid token, including zero and stale
tokens. A native live token obtained with `new(0)` or with any zero-length
initialized prefix is valid empty text (returns 1). The source-level empty
owner sentinel is not a native live token; a future admitted lowering must
handle that sentinel before calling this observation.

The observed bytes are exactly `[0, len)`, not `[0, capacity)`. Length,
capacity, source bytes, token and all other buffer state remain unchanged
for either valid or invalid text. A truncated prefix is invalid even if
spare capacity exists. Embedded NUL is ordinary ASCII; no C-string
terminator convention is involved. No Unicode normalization, grapheme,
case folding, text indexing, or allocation is performed.

The checker directly implements UTF-8's scalar encoding rules: ASCII;
two-byte leads C2–DF; three-byte leads E0–EF with the E0 lower and ED upper
second-byte limits; four-byte leads F0–F4 with the F0 lower and F4 upper
second-byte limits. Invalid lead/continuation bytes, overlong encodings,
surrogate encodings, sequences above U+10FFFF and short sequences are
rejected. It runs in time linear in initialized length with constant
auxiliary storage, bounded by the current byte-buffer profile. A nonempty
prefix is borrowed as a slice only under the existing runtime's private
mapping, initializedness and serialized-entry invariants; no pointer
escapes the native boundary.

The distinct closed byte-buffer proof admission path supports this observation
as `vec_utf8_valid(&v)`. The emitter selects the private Rust configuration
`--cfg rable_buffer_utf8` only when a reachable admitted operation needs it;
otherwise the runtime retains exactly the previous eight exports. The
source sentinel is handled before native invocation (it is valid empty text),
and any native status other than 0 or 1 traps rather than manufacturing an
ordinary boolean result. The bulk-operation opt-in is separate.

## Real native differential test

```sh
RUSTUP_TOOLCHAIN=1.100.1 bash rable/compiler/rable-runtime/native/check-linux-buffer-utf8.sh
```

With pinned Rust, Linux x86-64, GNU as/ld/binutils, C compiler for the
freestanding test harness and Python 3, the check compares the native
implementation with Python's strict decoder. The generated deterministic
corpus covers every single-byte and two-byte sequence, all Unicode scalar
encodings and all encoded surrogate code points, representative malformed
three-/four-byte boundaries, and tens of thousands of seeded random,
mutated and truncated strings. All corpus cases use additional reserved
but uninitialized capacity. Each observation checks returned validity,
unchanged capacity, unchanged initialized length and every initialized
byte, with the next byte rejected as uninitialized.

A separate native boundary trace checks empty and stale tokens, partial
four-byte sequences including truncation after growth, exact completion,
and invalid appended continuation bytes. The base and opt-in static
runtime objects must have precisely their respective export sets and
no undefined symbols. Native tests exercise the implementation, not a
general proof of its equivalence or source admission.

The source-driven code generator acceptance test verifies the source contract,
emits its static ELF and compares actual process exits for empty text, valid
two-/four-byte encodings, truncated/overlong/surrogate prefixes, and actual
allocation denial under Linux RLIMIT_AS 512 KiB. It also checks that a
previous ordinary four-owner heap example does not link the UTF-8 symbol:

```sh
cd rable
RUSTUP_TOOLCHAIN=1.100.1 cargo +1.100.1 test --locked -p rable-codegen --test initialized_utf8_native
```

These native observations alone are not translation validation for the
new scanner. Decoded machine validation requires independent support for the
actual emitted runtime instructions and must reject unsupported execution.

## Proof-erased String conversion

The closed source profile can move a byte owner into String with
`string_from_verified_utf8(v)` only when admission establishes scalar
validity of the exact initialized prefix on every reachable incoming
path. The inverse `string_into_bytes(s)` consumes the text binding
and permits byte-buffer mutation again. String length and byte-indexed
observations retain the same existing byte-buffer operations.

Both conversions are typestate transitions for the same physical
owner local. They preserve the token, capacity, initialized length and
bytes, and emit no allocation, copy, retag symbol or extra machine
instruction. They are erased only in the backend consuming the
unforgeable closed-profile proof token; there is no public machine-level
String constructor. A separate explicit `vec_utf8_valid` query, when
used to guard a conversion, still invokes the opt-in UTF-8 ABI and
branches on its checked Boolean result. When no such query is used,
proved conversion requires no UTF-8 runtime export. Native lowering
does not itself establish a String invariant; admission is responsible
for validity and preventing mutation while the owner is text.

The String native tests compare actual process observations for direct
proof conversion, query-guarded conversion of stdin bytes, empty
conversion after real allocation failure, reverse conversion followed
by mutation, and rejection of an ill-formed initialized prefix before
an executable is emitted. A private same-CFG comparison also checks
that erasing the conversion operations does not change compiled object
bytes or selected runtime imports.

```sh
cd rable
RUSTUP_TOOLCHAIN=1.100.1 cargo +1.100.1 test --locked -p rable-codegen --test string_native
```
