# Typed byte-buffer operation CFG

The first byte-buffer profile has a separate staged operation IR, exposed as `rable_mir::byte_buffer`. A dedicated restricted source lowerer is available, but this CFG is not yet admitted by the CLI and cannot yet be serialized, verified, or emitted as native code. Its operation types are a shared interface for the future lowerer, verifier, reference evaluator and backend.

A `BufferFunction` has direct local IDs, scalar parameters of type `U8`, `U64` or `Bool`, numbered blocks, and a scalar or unit return. At most one local is declared `Owner`. An owner is not a scalar `Operand`, never appears as a parameter or result, and cannot be fabricated or copied through assignment. No owner transfers, loans, escaping pointers, aggregate payloads or calls are represented. All operands and outputs have exact types. Local scalar assignment only copies an already initialized scalar or a typed literal.

| Operation | Ordinary result and effect |
|---|---|
| `Empty(owner)` | Opens closed storage and initializes a live logical empty owner with capacity and length zero. No native token or allocation until growth. |
| `ReserveTo(owner, capacity: U64, success: Bool)` | Absolute capacity request: lower/equal capacity is true unchanged; larger either true with capacity increased to requested size or false with exact state unchanged. Respect the 1 MiB target resource ceiling. Preserve initialized prefix and logical identity. |
| `Push(owner, byte: U8, success: Bool)` | True appends one byte when length < capacity; otherwise false unchanged. Never allocates. |
| `Len(owner, dest: U64)` | Obtains initialized extent. Empty sentinel length is zero. |
| `At(owner, index: U64, dest: U8)` | Reads an initialized byte, with a separate VC requiring index < length. Empty sentinel cannot satisfy this obligation. |
| `Drop(owner)` | Consumes the logical owner and closes storage. Empty sentinel requires no syscall. An unexpected host release error on a real allocation must abort rather than follow an ordinary edge. |

Success flags are written on both true and false outcomes. Reserve and push mutate through exclusive owner access, and len/at require shared owner access. Every ordinary return must follow explicit drop of any live owner; neither error flags, scalar overwrite nor leaving a block implicitly disposes of a buffer. A subsequent empty creation is a fresh logical owner, not a way to reuse an old allocation identity.

## Structural gate only

`check` validates exact local, operand and result types and target block IDs, even in unreachable blocks. It derives ownership events itself from the operation stream (there is no independently supplied event sidecar), using the existing ownership flow checker for opens, accesses, drops and closes. It also checks definite scalar initializedness. Both structural branch edges are explored; storage scopes must agree across joins, scalar initializedness is intersected, and a finite worklist revisits blocks after joins change state. Diagnostics identify the block/operation ordinal, terminator or incoming edge.

The gate does **not** establish initialization bounds on buffer reads, success/failure arithmetic, preservation of bytes, or correspondence to a particular native ABI execution. In particular a structurally valid `At` after a failing push must not be admitted solely because this check succeeds. The VC layer must separately prove all read bounds and relational contracts, and the evaluator/ABI wrapper must implement the sentinel, host-failure and initialized-prefix semantics above. The ordinary pure MIR path remains unchanged and cannot invoke these operations.
