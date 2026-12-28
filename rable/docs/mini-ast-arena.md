# Mini compiler AST arena

`mini_ast.rb` is an ordinary Rable library for a small compiler's expression graph.
It is not the compiler's internal Rust AST and does not rely on an external
precomputed tree. An ordinary parser can append its own literal, variable-load,
and binary operator nodes as it consumes source.

## Representation and contract

`Arena<const N>` holds an initialized fixed array of Copy `AstNode` records and an
active length. `AstId` is a nominal stable index; appending does not move earlier
logical nodes. A binary node's two child indices must be strictly less than its
own index. Thus the active graph is acyclic even when nodes share children.
Literals have tag 1 and a byte value; load nodes have tag 2 and a symbol slot
0–3. Tags 3–5 designate addition, subtraction and multiplication.

The active prefix is fully validated. Inactive backing cells are initialized but
have no AST meaning. `append` returns the new arena and minted index on success;
otherwise it returns BAD_ARENA, FULL or BAD_NODE in that priority and does not
return partially updated state. `get` and `next` return Option, checking bounds and
validity before reading storage. The next offset advances by one; dependency
order follows directly from the backwards-edge invariant.

The symbol table admits ASCII names a–d, fixed slots 0–3, and a declaration
bitset. Lookup of an undeclared name returns None. Declaration rejects invalid
table/name and duplicate declarations, with no overwrite. A parser must check
symbol lookup before creating a LOAD node; the arena checks the slot domain,
not the external declaration history.

The bounded ordinary aggregate profile has N <= 8. This is intentionally not an
owned dynamic Vec arena: ordinary native calls with arbitrary heap owners are a
separate compiler composition milestone. The optional packed serialization
is a canonical 24-bit [a,b,tag,0] little-endian word; the in-memory arena contains
logical records, not packed words.

IDs are indices within the supplied arena snapshot, not generative inter-arena
capabilities. Direct stack bytecode emission additionally requires a parser's
single-use tree/postfix construction; an arbitrary valid DAG can share a child.

## Evidence

The logic test lowers and roundtrips the actual Rable modules, verifies the
contracts, and compares interpreter outcomes against independent ordinary Rust
record, graph, serialization and symbol-table oracles. It includes zero/full
capacity, malformed active and inactive fields, self/forward/cyclic references,
very large indices and duplicate/unknown symbols. False packing and self-edge
contracts are explicitly rejected.

The fixed ordinary three-node client is also emitted and independently decoded
as a model-only x86-64 ELF, preserving the original read-only image. No generated
program is launched by this test; the model and the MIR must agree.
