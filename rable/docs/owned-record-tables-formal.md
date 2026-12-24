# Independent bounded owned record table model

`../src/formal/lean/OwnedRecordTableModel.lean` checks 34 original theorems under
Lean 4.19.0 (official Linux release, commit `6caaee842e94`). The model uses
mathematical scalar words and finite indices, not addresses or pointers.

A layout specifies disjoint prefix and suffix fields, a finite cell count,
strictly positive cell stride, nonempty enclosing record and 32-word cap.
A logical cell/word pair maps to physical word
`prefix + cell * stride + word`. Theorems prove the exact relative bound,
injectivity, word cap and disjoint cell intervals. Every in-array physical
word has an inverse cell/word pair via Euclidean division and remainder;
zero-length arrays have no such index. The flattening of the prefix,
logical cells and suffix projects back to exactly those cells.

A whole-cell replacement writes precisely that cell's interval, including
all its words and no others. Projection gives the replacement at the
chosen cell, preserves all other cells and outer fields, and disjoint
updates commute. The full flatten/update equivalence theorem relates
logical cell replacement to physical whole-cell replacement. The prior
immutable snapshot is distinct from the updated value; a copied cell
is taken before mutation. Assignment evaluates the RHS snapshot before
the (possibly effectful) index expression. Nominal identity is separate
from word count, so same-shape but different nominal values cannot be
admitted by the abstract cell predicate.

A finite slot transition model illustrates practical owned state:
occupied slots and exhausted generations reject claim; a fresh claim
increments its previous generation without wrap; release requires the
exact occupied generation, clears payload and preserves generation;
a released or stale generation cannot authorize another release.
Reclaim invalidates the previous generation. A slot update changes
only its chosen slot; a full table rejects a claim at every index.
This is a fixed finite state API with caller-selected indices, not a
heap allocator, raw memory authority, or proof of OS-wide resource
management. It intentionally does not model an unbounded allocation
search or generation recycling.

The Lean proofs are independent mathematical statements, not proofs that
the Rust layout computation, ownership checker, SMT translator, code
generator or machine decoder implement that model. Exact compiler
layout/type checks and proof admission are separately tested. The model
assumes a valid, already established nominal element layout and abstracts
recursive nominal declaration validation and integer scalar typing.

Run:

~~~sh
LEAN=/path/to/lean-4.19.0/bin/lean bash ../src/formal/lean/check-owned-record-tables.sh --lean-only
cargo build --locked -p rable-cli
LEAN=/path/to/lean-4.19.0/bin/lean bash ../src/formal/lean/check-owned-record-tables.sh
~~~

The Lean-only stage passes and the script requires every theorem's
axiom report, accepting only standard Lean axioms (`propext`,
`Quot.sound`, `Classical.choice`) or none. All 16 source fixture files
also parse under the independent syntax crate regression. All four positive programs and three proof-refutation fixtures lower to
canonical typed MIR, and seven malformed typed programs are rejected by
the MIR boundary on the shared stage31 base. The native stage awaits
verifier integration. It expects four verified programs:
the two-module bounded slot lifecycle (42), deeply nested whole-cell
copy with independent old snapshot and full-width result
`0x8000000000000000`, top-level array parameter/result replacement (42),
and zero-length field/generation exhaustion (42). Ten negative programs
exercise relative bounds, zero extent, nominal mismatch, dynamic partial
field assignment, reference to record array, recursive declaration,
layout cap, false frame contract, wrong extent and immutable owner.
