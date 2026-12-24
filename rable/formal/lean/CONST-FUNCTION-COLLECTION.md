# Independent const-function keys and bounded collection model

`ConstFunctionCollectionModel.lean` checks 38 theorems under
Lean 4.19.0. It is an independent logical model, not a proof of
the Rable monomorphizer, parser, borrow checker or native backend.

The structural specialization key records a resolved declaration
identity, exact ordered owned type keys, and normalized ordered capacity
values. The abstract encoding uses distinct type/const tokens, arities
and type-only/const-function families. Its left inverse proves
injectivity of the structural encoding: distinct declaration, type or
capacity sequences (even unused phantom parameters) differ. Concrete
source tests separately check function key spelling, preserved historical
type-only names, alias deduplication and differing canonical MIR bytes.
This is not a theorem about the Rust decimal-string mangler.

A normalized argument is a literal or an already resolved named value,
accepted only at capacity <=32. Named/literal equivalents produce the
same normalized capacity. The abstract bound-constant lookup takes
precedence over the global constant environment; it has no runtime-local
lookup. Forwarding a live bound constant keeps its exact numeric value.
Source/module tests separately exercise capture-free binding, duplicate
binder rejection, local collisions and the typed u64 expression
representation. The mathematical key is not a type/layout admission gate.

The inline collection has arbitrary element type in the model, a
fully initialized finite cell list and an active count no larger than
its capacity. The original source pilot is more restrictive: its
exact equality contracts must pass the concrete admitted operators.
The collection model proves:

- replacement preserves the precise length, changes the selected cell
  to the exact supplied element, preserves every other cell and the
  earlier active prefix;
- under the invariant, a full push is identity, spare-capacity push
  grows the active count exactly once and appends exactly the new item
  to the active prefix, without changing backing capacity;
- zero capacity denies push; drop last is identity on empty, otherwise
  lowers count by one without mutating backing cells; both operations
  preserve count bounds;
- an inactive peek returns no value, while a valid active peek returns
  precisely the initialized stored element;
- pushing then dropping with spare capacity restores the original
  active prefix (not necessarily inactive backing cells).

This model uses immutable mathematical values. It neither introduces
host allocation nor proves actual stack copy semantics for arbitrary
machine code. All concrete source signatures, layout and flattened ABI
budgets remain separately checked; no proof for arbitrary source element
types, memory lifetimes or heap containers follows from these properties.

Run from the `rable/` workspace:

~~~sh
bash formal/lean/check-const-function-collection.sh
cargo test --locked -p rable-cli --test bounded_vec
~~~

The Lean script rejects every warning or unexpected axiom. The CLI
suite verifies and runs seven separate source clients as Linux x86-64 ELF
with independent decoded/MIR validation, including all scalar widths,
exact ABI boundary and shared-slice formal specialization. Eleven negative
cases cannot produce an executable. Both are part of the ordinary
verification pipeline.
