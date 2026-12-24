# Canonical typed MIR artifacts

A Rable source project can be lowered to a versioned canonical binary typed
MIR artifact. This is a deterministic representation of the complete lowered
program, including contracts, types, names, ordered blocks, statements,
checks and source spans. It is not a proof, executable, checksum, signature,
or serialized verifier admission token.

```sh
rable emit-mir examples/modules/demo/main.rb -o out/demo.rmir
rable check-mir examples/modules/demo/main.rb out/demo.rmir
rable check-mir examples/modules/demo/main.rb out/demo.rmir --json
```

Both commands use the same local multi-file parser, resolver and typed MIR
lowerer as ordinary source verification. `emit-mir` requires an explicit
`.rmir` output, writes the bounded canonical bytes through a temporary file
in the destination directory and publishes without overwriting existing
files. Before publication it structurally decodes and re-encodes the
emitted bytes and compares the typed value. It does not invoke proof
admission. An otherwise well-typed program with a false postcondition can
still emit typed MIR.

`check-mir` accepts only an explicit regular `.rmir` artifact of at most
16 MiB. It bounds the file read independently of metadata, rejects invalid
binary framing or resource limits, decodes/re-encodes exact canonical bytes,
then freshly lowers the actual source and compares both exact bytes and
typed MIR values. A difference, malformed input, unsupported version, or
source error exits nonzero. Canonical encoding is deterministic across
output file paths and identical local module trees, but a contract, block,
type, span or otherwise encoded field change can change the bytes even
when a particular execution observation remains the same. Equality here is
identity of the lowered representation, **not** semantic equivalence of
arbitrary source programs.

The current binary framing starts with eight ASCII magic bytes
`RABLEMIR`, followed by a little-endian u16 version (currently 4; v1, v2 and v3 require recompilation).
The MIR codec defines the remaining explicit tags, integer encodings,
bounded collections and canonical ordering; unknown versions, malformed
tags, trailing/truncated data and oversized lengths fail closed.

## JSON status

`check-mir SOURCE.rb ARTIFACT.rmir --json` emits one JSON object. The schema:

- `schema_version`: 1.
- `source`, `artifact`: input paths rendered as UTF-8.
- `status`: `match`, `different`, or `error`.
- `proof_checked`, `admitted`: always false. A matching artifact is not a
  successful proof report.
- `source_bytes`, `artifact_bytes`: byte counts for a completed comparison,
  or null on error. `first_difference`: zero-based first byte offset when
  different (the common prefix length when one is a prefix), otherwise null.
- `stage`, `message`: explanatory fields (null on a match).
  Errors distinguish artifact I/O, decode, re-encode, source lowering, encode
  and comparison failures.

Exit codes: 0 means matching identity only, 1 means different or error,
2 means invalid invocation. In human mode, a successful comparison explicitly
states that it is not verified. There is deliberately no command to execute
or build an imported artifact; normal `verify` and `build` still start with
source and the existing proof admission.

## Future proof-bundle boundary

The next proof artifact can bind exact canonical MIR bytes and canonical
verification-query evidence to a freshly lowered source program. That will
require replaying every original obligation and independently checking its
evidence before constructing any executable admission. This identity-only
milestone does not yet implement portable proof replay or certify arbitrary
SMT, solver answers, source specifications, or target machine code.
