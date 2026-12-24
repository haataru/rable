# Bounded buffer reference semantics

The [memory model](../compiler/rable-semantics/src/memory_model.rs) runs
individual buffer transitions in a logical store. It is an executable
specification for [core and stdlib stage 1](core-stdlib-rfc.md), not a new
source construct. No verifier, allocator, Cranelift lowering or native code
is called. A successful trace is not a proof or permission to compile it.

## State and observations

Each occupied variable slot owns a single fresh allocation identity, element
type, declared capacity and ordered initialized prefix. An identity is an
opaque serial within one run; it is not a pointer. Views have separate,
non-recycled identities and half-open ranges within the initialized prefix.
Two runs are distinct universes: do not feed a view token from one into the
other. A slot can be rebound after a move/drop; that is a new binding, not a
resurrected reference.

Supported elements are unit (0 bytes), byte (1), and unsigned word (8). Each
has natural alignment; the model has no address placement, byte punning or
custom/overaligned layout. Capacity is in **elements**. Allocation/growth
rejects target sizes above signed x86-64 addressable size before charging
the per-allocation element and global live-byte quotas. Denied reservations
can model an allocator refusing an otherwise permitted request. A no-op grow
or zero-byte request does not consult the allocator. Logical capacity is not
preallocated host memory.

`Memory::step` returns the event or the error for one operation. Errors
preserve the complete store, including identity counters. `Memory::observe`
exposes identity, type, capacity and initialized values for inspection only:
it is not a read available to the guest. The full machine can be compared
for equality when checking failed operations. `Memory::run` is bounded by
caller-supplied fuel and stops at the first fault; fuel exhaustion returns the
number of executed operations without claiming success or nontermination.
Host/process exhaustion is not modeled as a fallible guest operation.

## Comparison cases

| Transition | Required observation |
| --- | --- |
| New empty buffer; read first element | Capacity zero: out of bounds. Positive capacity: uninitialized. |
| Push, write, read | Push extends only the initialized prefix and only below capacity; writes replace initialized elements of the same type. |
| Grow / no-op | Preserve allocation identity, element type and values; same capacity needs no reservation. Shrinking rejects. |
| Allocation denied or quota exceeded | Identical store and counters; dropping another owner frees its quota. Zero-sized elements still pay element quota. |
| Move then reuse old place | Destination preserves identity; old place is vacant. New allocation at old place has a different identity. |
| Drop twice | Only the first drop succeeds. Drop never implicitly releases a live view. |
| Borrow `[lo, hi)` | Require ordered endpoints and an initialized extent. Shared/shared overlap permitted; all other overlaps reject. Disjoint/empty ranges do not overlap. |
| Owner read/write | A shared view permits owner reads; any covering view blocks owner writes; a covering exclusive view also blocks owner reads. |
| View read/write | Indices are relative to the view; exclusive permits writes. Ending a view invalidates every copy of its token. |
| Structural change with a live view | Move, drop, push and grow (even a no-op) reject for that owner, including empty views. Other owners are unaffected. |
| Budget expires | Earlier successful steps remain; no further operation is executed. |

The [model tests](../compiler/rable-semantics/tests/memory_reference.rs)
enumerate both loan modes and all ordered and reversed second ranges over
small indices, comparing overlap with an index-set oracle. A separate walk
checks all six-operation histories over a six-operation single-place alphabet
against a stack-and-capacity oracle (46,656 length-six histories). This
coverage is finite. It does not demonstrate general alias safety, source
support, compiler correspondence, allocator correctness or native equivalence.

From `rable/` run:

```sh
cargo test --locked -p rable-semantics --test memory_reference
```
