# Const-generic collection and slice composition audit

The pure const-function extension specializes only closed types and
bounded u64 constants before ordinary MIR lowering. The proposed
call-only shared subslice feature can reuse that exact boundary. It does
not need a new generic argument family, type/const inference or lifetime
parameter. This audit distinguishes already executable source from
the proposed nested lifetime.

## Existing pure path

The function monomorphizer in `lower/mono.rs` already recursively
visits the base and both endpoints of `RangeIndex`, the operand of
`Borrow` and `Deref`, and nested `Type::Ref` and
`Type::Slice`. The module resolver performs the corresponding lexical
name/type traversal. An explicit `const I:u64` becomes a typed
u64 constant in the relative index, range endpoint or contract bound.
The caller's const map cannot leak into the callee or record
declaration. Concrete formal type and ordinary MIR admission remain
the authority, before any proof, reference interpreter or backend uses
the expression.

A type argument such as u16 or i64 may be specialized inside an
existing `&[T]` formal parameter, provided the resulting concrete
type meets the current shared scalar-slice rules and ABI limits.
This does not make `&[u16]` a legal generic type argument itself.
Nor does a permitted nominal aggregate type argument make a slice of
that aggregate an admitted formal. The reference type and the owned
generic argument are checked independently.

The [bounded vector](../examples/bounded-vec/README.md) slice-read client
exercises the already-supported boundary: a by-value inline array
snapshot is bound to an ordinary local, then a checked shared slice of
its active prefix is passed to the same explicit type/const helper.
The helper reads a const relative index. The vector's count is an
explicit proved precondition, not an assertion that the whole backing
array is active. The client also forwards an empty bool slice for its
logical length. This does not claim that a record field can be
borrowed directly, or that a received slice can yet be reborrowed.

## Proposed nested shared view

After the call-only shared subslice implementation has passed every
typed MIR, proof, reference and native consumer, a useful specialization
fixture would be:

~~~rb
#[verified]
#[total]
fn nth<T,const I:u64>(view:&[T])->T
    requires { I < (*view).len() }
    ensures { result == old(*view)[I] }
{ return (*view)[I]; }

#[verified]
#[total]
fn window<T,const L:u64,const H:u64,const I:u64>(parent:&[T])->T
    requires { L <= H && H <= (*parent).len() }
    requires { I < H-L }
    ensures { result == old(*parent)[L+I] }
{
    return nth::<T,const I>(&(*parent)[L..H]);
}
~~~

This is a proposed fixture, not an admitted feature or an independently
run example. It uses exactly four generic parameters with the existing
syntax. A const bound must be within its own specialization domain
0..32, but that is not proof of the dynamic parent extent, which has
its own <=64 logical slice profile. The callee still needs a proved
relative index even if the corresponding physical backing cell happens
to exist. Require numerical ordering, in-parent extent and exact
length H-L, then exact relative-index composition. Use the existing
source/ABI semantics for zero-length views: constructing one is legal,
reading any element is not.

No changes to the pure monomorphizer should be needed for this single
new call-argument shape. The new lowerer should distinguish a live
dynamic shared reference parameter from a copied descriptor, normalized
scalar singleton, fixed-array reference, exclusive dynamic slice or
record snapshot. Extend the immediate call-argument case only; do not
make `capture_range` authorize stored subviews or dereference
temporaries. All range expressions have already been specialized and
typed by this point, but none is a permission token. Check the exact
concrete scalar element type, parent identity/mode, relative interval
and transient reservation independently. The 2-word slice actual and
any other argument still count toward the existing 32-word private
ABI. Distinct specialization keys and canonical MIR bytes must remain
distinct; no shared-subview proof can transfer between unequal
capacities or nominal element types by matching their byte layout.

Suggested boundary regressions when shared subslices are integrated:

- The same window template with u16 and i64 element specializations,
  distinct L/H/I values, nonzero parent start and nonzero child start.
- Empty child with a length-only callee. The same empty child to nth
  refutes its precondition; a narrow const is not a proof of parent
  length. A child interval which fits physical storage but exceeds
  the logical parent remains invalid.
- Wrong concrete element type, forbidden reference/slice generic
  argument, aggregate element formal, mutable/exclusive parent, stored
  or returned child, const-binder capture and insufficient ABI budget.
  Every invalid case must fail before artifact execution.
- A successful verification does not by itself establish machine
  behavior: compare the actual ELF register/stack pointer-length
  convention with the independent decoded model and exact MIR outputs.

The compiler's existing generic guards remain authoritative for entry
points and effect-specific profiles. This audit makes no argument for
general lifetime polymorphism, mutable reborrow, heap storage or raw
pointer access.

## Executed independent regression

The expanded `bounded_vec` CLI suite passed under the pinned toolchain:
seven positive source clients verified, produced an ELF and matched the
decoded/MIR/native observations, with eleven negatives rejecting before
execution and producing no output artifact. All eight integer widths
and bool are exercised. The capacity-29 scalar push reaches exactly the
existing 32-word argument budget and the capacity-30 case rejects.
The integer-extremes client observed full return `0xffffffffffffffff`,
not merely its Linux exit byte 255. The generic shared formal case
covers u16/i64 and an empty bool view, and its relative-index negative
refutes the precondition even with a larger physical backing array.
This executed evidence covers the already-admitted mechanisms only;
the proposed nested parameter subslice example above was not run.
