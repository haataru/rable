# Typed constants and named-capacity queue

Rable supports immutable scalar constants in source modules with explicit
fixed-width integer or Bool types:

```rust
pub const CAPACITY: u64 = BASE + 1;
pub const LAST_INDEX: u64 = CAPACITY - 1;
const BASE: u64 = 3;
```

A bounded deterministic compile-time evaluation resolves references (including
forward references) and checks declared type, representability, checked
arithmetic and shift conditions. Cyclic dependencies fail even when unused;
the dependency graph is conservative about references in a short-circuited
branch. Public constants can be imported under an alias. There is no mutable
global storage, address, implicit coercion, function call or external input
during constant evaluation.

Named array extents use an exact u64 constant, e.g.

```rust
use crate::config::CAPACITY as CAP;
pub struct Cells { data: [u16; CAP] }
```

The capacity resolves to an ordinary bounded fixed length before MIR. It
does not bypass the array or layout limits. Local variables, parameters and
quantifier binders may shadow constant names in ordinary expression scope;
type-position array lengths still use the constant namespace.

## Actual module artifact

The [named-capacity queue](../examples/named-capacity) uses the same
verified guarded-wrap FIFO transitions as the earlier literal-capacity queue.
`config.rb` exports one capacity and derives its last index; `types.rb`
imports the capacity for a nested owned scalar-array field; `queue.rb` uses
those constants in exact bounds, insertion/removal metadata, unchanged
backing-cell and logical prefix/suffix contracts. The root entry starts at
the last physical slot, pushes across wrap-around, observes FIFO order, drains
to empty, preserves an independent snapshot and rejects an insertion into a
full queue.

A separate `metadata.rb` imports a checked compile-time status mask, its
finite-word complement and a computed Boolean. It also proves a deliberate
parameter/local shadow: the runtime parameter named CAP controls ordinary
expressions, while the named extent `[u16; CAP]` still resolves to four
elements. The detached quantifier fixture checks the same lexical distinction.
The zero and maximum field examples prove named boundary capacities using
the already bounded layout rules.

```sh
rable validate examples/named-capacity/main.rb
rable validate examples/named-capacity/shadow_quantifier.rb
rable validate examples/named-capacity/zero_field.rb
rable validate examples/named-capacity/max_field.rb
rable build-scalar-object examples/named-capacity/main.rb --entry exercise -o out/named-queue.o
bash tests/integration/check-named-constants.sh target/debug/rable
```

The independent C harness checks canonical u16 inputs, including the full
65576 result for 65535, and rejects noncanonical transport without exposing
the private queue layout. CLI integration tests also construct a
literal-equivalent copy of the exact module source, retaining runtime
shadowing while replacing only constant namespace expressions; they compare
actual native and decoded full-return observations and the independent C
behavior of both projects. Source spans may differ, so this is not a claim
that arbitrary source changes must retain identical canonical artifact bytes.

Negative fixtures include direct/dead cycles, wrong capacity type, excessive
capacity, out-of-range literals, arithmetic overflow, invalid shifts,
constant assignment, private imports and a stale claim that a shadowed local
still denotes its constant. All fail before native output. These are bounded
typed constants, not const generics, compile-time arbitrary code execution,
persistent static storage or an external memory ABI.
