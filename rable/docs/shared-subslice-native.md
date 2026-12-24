# Native shared-subslice consumer

The native consumer of `BorrowSharedSubslice` uses the existing
private two-word slice ABI. Its admission and lowering are implemented
in `rable-codegen/src/shared_ref.rs` and `lower.rs`. This
document records native-component evidence; source proof admission
and independent MIR execution are separate consumers of the typed
expression.

## Structural admission and pointer-length relation

Only direct executable call arguments can contain a child reference.
The parent must be an actual immutable shared dynamic slice parameter
with exactly the child's concrete scalar element type. A slot containing
an owned array, normalized fixed-array reference, exclusive dynamic
slice, record, arbitrary nonparameter local or mismatched type is not
a parent. The two relative coordinates must be representable u64
literals or exact immutable u64 local captures. Runtime lowering
requires that each captured local is definitely initialized. The
full typed expression-shape validator also inspects dead MIR and
rejects ordinary values, stored/returned references and specification
or misplaced child expressions.

Repeated children and whole-parent forwarding share the parent's
original call-origin identity. No child is an independently owned
allocation, and no origin is allowed to bypass the existing
exclusive-alias check. Each child consumes exactly two flattened ABI
words, even if its length is zero. No new parameter or result convention
is introduced.

For the private live parent pointer and logical length L, capture values
(s,n). Native lowering independently checks

~~~text
L <= 64
s <= L
n <= L - s
~~~

in unsigned arithmetic, in this order, without forming a potentially
wrapping s+n. No pointer offset is formed if any condition fails.
A successful child pointer is base plus the checked scalar-cell offset
s*8, and its own logical length is n. The parent originates inductively
from the compiler's existing stack-backed slice ABI. An end-empty
child is allowed but the operation never reads or writes a cell.
A child access has its existing *relative* index check; a parent
backing extent does not authorize the child read. The descriptor
formation adds no source-visible pointer or reference slot, no mutable
effect and no writeback.

## Independent backend-only regressions

The guarded pinned codegen test uses the internal test-only raw typed MIR
entry to examine defensive backend checks without assuming proof
admission. Four new tests cover:

- Valid interior, maximum length, suffix, end-empty and empty-parent
  children, and nested children from an already offset parent. Native
  Linux return bytes and independently decoded full return words
  agree, including a signed narrow negative value.
- Invalid relative start/length, huge unsigned coordinate, child-relative
  out-of-range and empty-child read. Each malformed normal extent
  traps rather than permitting an out-of-view read, even when it would
  fit the larger underlying array.
- Exact immutable parent/type/capture rules, mismatched element and
  mode, forbidden scalar result shape, nonparameter and invalid
  parent ID, specification/result misuse, malformed dead call,
  signed/negative/oversized/computational coordinate and mutable or
  uninitialized capture. A definitely initialized immutable capture
  and duplicate shared parent/child origins remain admissible.
- Sixteen two-word shared actuals (whole parent and repeated children)
  occupy exactly the 32-word private argument budget. The last child's
  logical length crosses the actual native ABI and agrees with the
  decoded model. A seventeenth empty child rejects.

Run from the `rable/` workspace:

~~~sh
cargo test --locked -p rable-codegen shared_subslice_native
~~~

The tests use only initialized compiler-owned local arrays and
internal function calls. They do not establish native source admission,
an arbitrary memory-pointer theorem, or a formally verified backend.
Full source validation requires the integrated source/MIR proof and
independent reference consumers.
