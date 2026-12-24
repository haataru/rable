# Owned buffer backing

`rable-runtime` owns typed host storage. It is not a Rable source feature, a
proof of allocator correctness, a sysroot library, or code linked into current
Cranelift executables. Expect no change to the ABI of an existing program.

## Representation and contract

For one live owner, let `n` be the length of its initialized prefix and `c`
its logical capacity. The private Rust vector satisfies
`n <= c <= physical_capacity`. Its backing provides the alignment of the Rust
type `T`; this does not establish a layout for an arbitrary Rable type.
Allocator rounding is not observable through `capacity()`.

| Operation | Success | Failure |
| --- | --- | --- |
| Allocate `c` slots | Fresh owner, empty initialized prefix | No owner produced |
| Grow to `d >= c` | Same owner and initialized values, logical capacity `d` | Same capacity and values |
| Push `x` | If `n < c`, append `x` without allocation | Return `x` unchanged when full |
| Borrow initialized data | Rust slice of length `n`, shared or exclusive | No access to reserved spare slots |
| Release | Consumes the owner; initialized values and storage drop | Not callable with a still-used borrow |

Growth checks the host array layout, then element and logical payload quotas.
A zero-sized type still consumes one element slot per value; an empty buffer
needs no allocation. A fallible host reservation precedes the capacity change.
The allocator need not return physically committed pages: a process kill, host
overcommit, abort or panicking element destructor is not a recoverable Rable
error. The quotas are per allocation, not bounds on total memory or RSS.
Safe Rust enforces move/borrow behavior *within this component*. No proof
about moves or loans in a compiled client follows from these Rust checks.

## Before native admission

1. Introduce typed MIR operations with explicit successful and failed outcomes.
   Lowering and VC generation must agree with the independent heap model on
   initialization, move, drop, reallocation and live loans. Reject unsupported
   types, unbounded sizes and unmodeled effects before emitting code.
2. Keep the concrete owner in a process-local runtime table. A future Linux
   x86-64 ABI can pass an opaque slot and generation in scalar words rather
   than a Rust vector, reference or allocator address. The runtime validates
   liveness, generation, type, access and arithmetic; stale handles and integer
   casts cannot create an owner. Slot reuse cannot wrap a generation back to a
   previously visible token. Each native entry point needs a specified status,
   outputs, and exact state transition on error. Keep scalar-only binaries
   independent of this runtime.
3. Exercise identical allocate/push/grow/read/move/drop traces under the
   reference model and a real linked executable, including rejected operations
   and deterministic allocation failure. Cover buffer lifetime on all normal
   and early return paths before admitting owned inputs or results.

Linux file I/O is a separate proposed effect. Use typed file capabilities and
an explicit result with a byte count or OS error; do not lower integers supplied
by Rable directly as file descriptors or addresses. A read into spare capacity
must initialize *only* the successful count (at most the request) and leave
the remaining prefix boundary unchanged on error. Separate EOF from failure;
a successful short write consumes only its reported prefix. Interrupted calls
must have explicit handling rather than an implicit unlimited retry. Specify
which failures consume a file capability on close; never blindly retry a failed
Linux close on a potentially reused descriptor. File offsets, external file
contents and concurrent changes are not pure values; bounded transfer size
does not ensure termination. No I/O effect or general native heap operation is
admitted by this change.

Run `cargo test --locked -p rable-runtime` from `rable/` to exercise this
component independently of code generation.
