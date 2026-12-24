# Reusable bounded vector

`collection.rb` is one ordinary Rable source module, shared by
four independent clients with explicit type and const specializations.
Copy it alongside a crate root and import `BoundedVec`, `try_push`,
`peek` and `drop_last`. The forwarding helper `append_one`
also demonstrates explicit forwarding of both argument kinds.

A value contains a fully initialized inline fixed array and a logical
active count. Construction requires actual backing values (or an empty
array for capacity zero); it does not allocate or expose uninitialized
spare memory. Functions use by-value deep-copy semantics. Every call
must prove the supplied count does not exceed capacity. The contracts
guarantee:

- Push changes exactly the next active cell and increments count when
  spare space exists; at full capacity it returns an unchanged value.
  Earlier snapshots and unrelated backing cells remain independent.
- Peek proves index below the active count, not just within array
  storage. Inactive backing cells are never readable through this API.
- Drop last decreases a nonzero count by one (empty is unchanged) and
  preserves backing cells. This removes a logical active element,
  without deallocation or user-defined destruction.

The generic record and functions use the existing bounded layout and
private call ABI. For example, scalar `try_push` requires N+1
record words, an item word and one hidden result word within the
32-word limit. No default element, arbitrary generic equality, repeated
array syntax, heap owner, dynamic capacity, escaping borrow or
external aggregate ABI is added. Only concrete instances that pass
the normal type and contract checks are admitted. The demonstrated
scalar equality works for u16, i64 and bool; a shape with unsupported
whole-record equality does not gain that operator through specialization.

The clients in this directory validate:

- `main.rb`: u16 capacity four; alias/literal capacities select the
  same instance; fill, reject overflow, peek, drain, preserve snapshots.
- `widths.rb`: the same body at i64 capacity two (including the
  signed minimum) and bool capacity one.
- `zero.rb`: zero-capacity push and drop are no-ops.
- `scope.rb`: bound const values and nested forwarding in a module,
  with the ordinary runtime and declared-constant names separate.

Each returns 42 on actual Linux x86-64 native execution and independent
MIR/decoded validation. The CLI integration suite checks all four,
including build and ELF magic, and rejects structural/type/ABI and
false-contract fixtures without emitting any executable.

~~~sh
cargo test --locked -p rable-cli --test bounded_vec
~~~

The [const-function design](../../docs/const-generic-functions-design.md)
explains the bounded specialization and verification boundary.
