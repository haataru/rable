# Independent const-generic record model

`formal/lean/ConstGenericRecordModel.lean` checks 36 original theorems
under Lean 4.19.0 (official Linux release, commit `6caaee842e94`).
It models explicit named/literal const capacity arguments, normalized
concrete structural identities and exact bounded owned storage.

Named capacity normalization requires an exact u64 constant and a value
in 0..=32. A name and literal resolving to the same value normalize
identically; signed, Boolean, missing or oversized capacities reject.
The normalization theorem uses the resolved constant environment, not
a local runtime value environment.

An independent key consists of a resolved declaration identity and ordered
typed arguments. Its abstract encoding has a name-length frame, exact
declaration bytes, arity frame and separately tagged scalar-type or
capacity tokens. The injectivity theorem proves that equal encodings imply
equal declaration and argument sequences; changing numeric capacity,
scalar type, declaration, or capacity argument order changes identity.
Even phantom capacities participate in the key, though not in stored
values. This is a structural token model, not a proof of the Rust
decimal-string mangler or a parser for its byte spelling.

A valid specialized layout requires exact nonzero element word count,
bounded capacity, positive total root words and at most 32 total words.
Zero capacity does not waive element validity and does not permit an empty
root record. Relative (cell, element word) indices remain in the owned
flattened interval and under the cap. Runtime flattening of exact
uniform-width cells gives precisely their multiplicity plus the enclosing
fields; a phantom or zero capacity does not introduce a runtime slot.
The ABI model counts the hidden aggregate result word on top of arguments.
Ordinary cell replacement preserves other cells and the previous owned
snapshot.

The mathematical model assumes correctly resolved declaration identities,
valid element shapes and exact typed values. It does not prove the Rust
module resolver, template substitution, recursive layout computation,
generic instantiation limits, verification condition generation, native
code generation or decoder. The actual source corpus tests these
boundaries independently.

Run:

~~~sh
LEAN=/path/to/lean-4.19.0/bin/lean bash formal/lean/check-const-generic-records.sh --lean-only
cargo build --locked -p rable-cli
LEAN=/path/to/lean-4.19.0/bin/lean bash formal/lean/check-const-generic-records.sh
~~~

The corpus covers 21 source fixture files. The Lean runner requires every
theorem's axiom report and only permits standard Lean axioms or none. Five source
programs verify and agree among native ELF, decoded ELF and MIR:
a multi-module queue using equal constant aliases, an explicitly
shadowing local value, and scalar-generic helper (42); an owned nested
record array transported in a concrete generic response sum, preserving
the earlier snapshot and full result `0x8000000000000000`; distinct
zero/phantom record instances (42); the exact 32-word input and 31-word
input plus hidden result (42); and a nested const-bearing child array with
exact outer capacity 2, inner capacity 1, preserved child values and result 42.
The queue's wraparound contract uses conditional subtraction, within the language's supported specification
arithmetic fragment.

Fourteen negative source cases reject equal runtime shape but different
phantom nominal identity, zero-length different scalar element types,
oversized phantom capacity, aggregate layout/ABI cap, empty root,
unknown/signed/wrong-marker capacities, invalid unused template leaf,
a recursive nested const-template declaration even at zero extent,
an oversized nested const argument, relative out-of-bounds
index and a false frame contract. Both proof refutations have a concrete
reported counterexample.
