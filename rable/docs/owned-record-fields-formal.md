# Independent owned field-path context model

`../src/formal/lean/OwnedRecordFieldModel.lean` describes a nominal tree
layout and a dependent value indexed by that layout and its exact
flattened word count. A field context holds ordered sibling layouts and
their word sequences, with exact width proofs. A sequence of contexts
describes a path of arbitrary finite depth; plugging a typed value into
that path rebuilds its owning record with all nonselected sibling
values retained.

Twenty-four original theorems check under Lean 4.19.0 (commit
`6caaee842e94`, warnings as errors). Each printed axiom dependency is
absent or drawn from `propext` and `Quot.sound`. They establish:

- Context composition has an exact flattened before/child/after
  sequence, with the selected span inside the root word count.
- Updating a selected leaf or exact subrecord and then reading it
  returns the entire new typed value. Prefix and suffix are unchanged,
  and the old record snapshot continues to contain its old value.
  Replacing a child of the same layout preserves the enclosing
  width and inherits the original 32-word budget.
- Updating via the path is exactly the flat splice at its prefix
  offset and recursive width. Two disjoint flat splices commute
  when replacement width preserves the later offset (the typed
  replacement rule preserves widths for both).
- Equal layouts have exact equal replacement width. Distinct nominal
  record identities remain different even with the same child layout.
- An independent right-hand-side transformer captures a typed result
  and a new disjoint owner state before rebuilding the record; reading
  the chosen field gets the captured result. Concrete nested cursor
  updates, subrecord replacement, a stale-old refutation and loop
  count/frame observations illustrate the corresponding source cases.

A context is assumed to have exactly the selected shape and siblings.
The theorem does not prove that the real compiler constructs such a
context for every path. The mathematical empty context is a base case
of recursive composition, not permission for an empty source field
assignment. We do not model actual pointers, aliases, a compiler's
lifetime checks, machine-width encoding, CFG proofs or native ABI.

## Paired source regressions

```sh
LEAN=/path/to/lean bash ../src/formal/lean/check-owned-record-fields.sh --lean-only
```

With the integrated compiler:

```sh
cargo build --locked -p rable-cli
LEAN=/path/to/lean RABLE=/absolute/path/to/target/debug/rable \
  bash ../src/formal/lean/check-owned-record-fields.sh
```

Three positive programs require actual MIR, decoded ELF full-return
and native Linux agreement: two updates of a nested cursor in a
separate module, retaining the stamp and limit and earlier copies
(20); exact subrecord replacement from a call mutating a separate
owner while preserving an old by-value record (22); and a three-step
loop with an explicit invariant accounting for the changing field
and unchanged siblings (20).

Negative cases require rejection of immutable or parameter roots,
a forbidden record loan, differing nominal types despite identical
shape, wrong scalar type, missing field and nonlocal assignment
target. The refuted stale-old postcondition requires a field-labelled
input witness, and a deliberately stale loop invariant must be
rejected at its preservation obligation. The current abstract invariant
site cannot be uniquely replayed, so it remains Unknown rather than
being misreported as a concrete counterexample. Numeric and empty field steps are syntax errors covered in
the parser tests. A record loan is forbidden at this stage, before
any later write can acquire a legal such loan.

The full integrated check passes: twenty-four Lean theorems, three native
full-return validations and nine rejections. An additional independent
mixed-loop regression combines a nested subrecord update and a disjoint
exclusive slice, preserving both exact frame invariants and old copies.
