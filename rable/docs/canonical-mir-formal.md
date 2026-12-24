# Independent canonical MIR framing model

`../src/formal/lean/CanonicalMirModel.lean` treats bytes as `Fin 256` and
writes natural numbers in fixed-width little-endian order. It models
a version header and ordered vectors of explicitly tagged,
eight-byte length-delimited payloads. Its three abstract tags
(declaration, expression, check) and example version header describe
the mathematical framing, **not** the complete MIR syntax or the
implementation's discriminant table.

Thirty-five original theorems check under Lean 4.19.0 (commit
`6caaee842e94`, warnings as errors). Each printed axiom dependency
is absent or drawn from `propext` and `Quot.sound`. They establish:

- Fixed little-endian encoding has exactly its specified byte length,
  and represents every in-range natural number uniquely. Both
  encode/decode directions are exact for finite bytes of the given
  width; decoded values have the expected range.
- Distinct tags have fixed, uniquely decodable byte values. A bounded
  payload decode exposes only the indicated extent, and a successful
  decode reconstructs its exact original header, payload and tail.
  Truncated headers/payloads, over-cap lengths, unknown tags and
  trailing bytes are rejected.
- Ordered frame sequences reconstruct the exact list with no omitted
  field or trailing bytes. A vector's separate count is bounded and
  its successful decode can re-encode the exact original bytes.
  Word framing also yields a simple aggregate encoded-size bound
  given the field count and per-payload cap.
- A versioned artifact round-trips exactly. Two different admitted
  framing values (including a changed field or ordered sequence)
  cannot encode identically. An incorrect version header is rejected.
- A concrete structurally decoded check frame can fail a separately
  stated semantic predicate. Structural admission is not evidence
  of a proof: no theorem for the Rust verifier is implied.

This is not a proof of the complete Rust MIR serializer, parser,
typechecker, proof engine or memory safety. The abstract payloads do
not enumerate real MIR variants; depth budgets, UTF-8 validation,
uniform byte/string limits, integer-width conversions and proof
admission must be checked separately by the implementation. No
cryptographic signature or collision-prone checksum is assumed.
Identity is the canonical byte sequence itself.

## Paired source regressions

```sh
LEAN=/path/to/lean bash ../src/formal/lean/check-canonical-mir.sh --lean-only
```

With the integrated canonical MIR CLI:

```sh
cargo build --locked -p rable-cli
LEAN=/path/to/lean RABLE=/absolute/path/to/target/debug/rable \
  bash ../src/formal/lean/check-canonical-mir.sh
```

The runner uses `emit-mir FILE.rb -o ARTIFACT.rmir` and
`check-mir FILE.rb ARTIFACT.rmir --json`. It checks byte-identical
fresh emissions for a scalar source and a multi-file program with
concrete generic child records, nested owned array updates, bitwise
operations, a quantified frame contract, old-state expressions and
bounds checks. Changes to ordinary source literals or actual check
spans must produce different bytes; appending a byte, truncating a
copy, and providing an unrecognized file representation must fail
structural identity checks.

A typed program with a deliberately false contract must still emit
and match its canonical MIR bytes, with `proof_checked:false` and
`admitted:false`. Invoking ordinary verification separately must
refute that contract. This is a practical test that artifact equality
does not bypass the proof gate.

The 35 Lean theorems and all five source syntax fixtures pass. The
full artifact CLI checks remain pending integration of the canonical
codec and command implementation.
