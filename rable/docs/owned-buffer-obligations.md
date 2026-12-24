# Owned-buffer obligations

This is a stage-1 specification and diagnostic, **not** a new MIR instruction
or a way of obtaining a `VerifiedProgram`. It covers a single-threaded, flat
buffer of non-zero-sized scalar elements, not heap references inside values,
raw pointers, reborrowing or the implementation of an allocator.

## Concrete shape

[`owned::check_trace`](../compiler/rable-logic/src/owned.rs) starts at the
empty heap. For each operation it independently predicts the next shape, then
compares that whole shape with the observer's claim. Each live allocation has
a fresh logical ID, unique owning place, immutable element kind, capacity in
elements, initialized prefix length, and its own live loan table. Allocation
and loan IDs use distinct, monotone counters. Reusing an old variable slot
does not resurrect its former allocation or loans.

| Successful edge | Required facts | Shape effect |
| --- | --- | --- |
| Allocate | vacant owner; capacity × width ≤ x86-64 signed address limit | fresh ID, empty prefix and loans |
| Grow | correct owner; no loans; fitting nondecreasing capacity | only capacity changes |
| Denied allocation or grow | otherwise legal positive-size reservation | **identical entire shape**, including both counters and all other buffers |
| Append | unloaned owner; matching element kind; prefix shorter than capacity | initialized length increases by exactly one |
| Borrow | correct owner; ordered range in initialized prefix; no intersecting loan if either is exclusive | one fresh, scoped ticket |
| End | matching live allocation and ticket | remove that ticket only |
| Access | matching element kind; in prefix; authority permits this index and mode | no shape change; value is not modeled |
| Move / release | correct owner; no loans, even empty ones; destination vacant for move | transfer identity unchanged / retire identity forever |

Owner access indices are absolute element indices. Loan access indices are
relative to the borrowed span. Shared loans allow owner reads, but no writes
to a covered element; exclusive loans block both. Distinct exclusive loans
may cover disjoint ranges. Empty spans never overlap but pin their owner.

The budget is 1,024 edges. Exceeding it is **unknown**, not failure of the
source program or proof of the remaining steps. A contradicted concrete edge
is **refuted** and its index is reported. This checker follows logical shape:
it does not compare the element values, enforce an environment's allocation
quota, decide which positive-size request a physical allocator will refuse,
or prove a trace was emitted by observing real machine code. Source types
must eventually be bound to the exact element annotations checked here.

## Symbolic side conditions

[`owned::bounds::check`](../compiler/rable-logic/src/owned_bounds.rs) encodes
initialized reads, non-wrapping appends, views, disjoint spans and scalar layout
as implications over unsigned 64-bit inputs interpreted as mathematical
integers. Inputs and constants are typed data, not caller-provided SMT text.
The supplied valuation must demonstrate that the premises are jointly
satisfiable. A counterexample must satisfy the exact negated goal. Otherwise
proof requires independently replayed linear contradiction certificates.
Failure to find a certificate is unknown, even when the example happened to
pass. A caller must justify the assumptions on the actual MIR path; proving a
conditional arithmetic implication does not establish that the path has them.

The [independent Lean notes](../../src/formal/lean/OwnedBufferFootprint.lean)
prove selected properties over arbitrary natural indices and states:
half-open separation is equivalent to having no index in common; a common
index between compatible loans implies both are shared; a valid relative
index stays inside the initialized prefix; successful append preserves its
bound; allocator refusal is the identity; fresh allocation preserves the
unissued frontier and older rows; successful release requires no loan and
cannot be repeated. These lemmas are about their stated mathematical model,
not a correspondence proof for the Rust replay, compiler or machine code.

Run from `rable/`:

```sh
cargo test --locked -p rable-logic --test owned_shape
lean ../src/formal/lean/OwnedBufferFootprint.lean
```
