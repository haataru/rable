# Specification-only equality of initialized owned values

This narrow proof extension supports explicit concrete specializations of
ordinary value collections such as a bounded deque whose elements are
small nominal records. It does not add runtime equality, a trait system,
new owned layouts, or aliasing/reference/resource comparison.

## Domain and elaboration

Source contracts may compare two values of the **same exact** already
admitted nominal record type or a fixed owned array of such records
with `==` or `!=`. Existing record layout checks still apply to every
nested record, fixed array and scalar leaf, including a zero-length
array's element declaration. No structural coercion based on equal word
counts, same field names or identical shape. Generic arguments undergo
ordinary explicit monomorphization; each concrete specialization is
proved separately. An unsupported specialization remains rejected.

The source lowerer distinguishes specification mode from runtime mode.
It elaborates these aggregate comparisons to the typed ghost node
`ValueEq(left,right)`, with Boolean result and exact operand types;
`!=` is logical negation of the same node. Ordinary scalar equality is
unchanged. This node is not an executable value operation and may never
appear in a runtime assignment, branch, return or call actual. The
whole-program proof scanner, including dead blocks, rechecks the shape
and context independently of source lowering. Structural artifact v4
encodes it with a new expression tag; decoding alone is not proof.

## Denotation and definedness

Both operands are evaluated once, left then right, in the existing pure
specification expression semantics. Their original bounds, cast, active
payload and other definedness guards must hold before their comparison
is usable, including for `!=`. No value comparison grants new access to
an array cell, a sum variant or an unavailable snapshot.

For the exact nominal type T:

- Scalar integer and Boolean leaves compare by existing exact logical
  equality (the integer interpretation of arithmetic in specifications
  is mathematical, not modulo the width of an annotated machine type).
- A record is equal if each corresponding declared field is equal under
  its exact field type, recursively. No padding or flattened-bit layout
  is part of the mathematical record value.
- A fixed array is equal if every corresponding initialized element is
  equal under the exact element type. An empty array compares equal only
  once both operands have the same valid array type. Logical equality of
  zero cells cannot identify distinct nominal instantiations.

The proof engine generates the conjunction of exact leaf equalities
and preserves ordinary expression guards. Recursive traversal charges
each visited node against the existing expression budget; assembled
terms remain bounded by the existing size limit. Solver Unknown or
resource exhaustion is not successful verification.

The independently implemented concrete reference compares the two
complete evaluated value trees at their exact types, with fuel charged
on recursive comparison. It retains existing specification definedness
and short-circuit semantics around surrounding operations and
quantifiers. This model permits ordinary replay of false ghost
postconditions without introducing an executable equality primitive.

## Trust boundary

Neither source syntax, structural type checking, an artifact, nor
recursive equality alone proves the contracts. Each function and
specialization must still pass the ordinary proof checks. This extension
does not broaden the admitted runtime layouts or native code-generation
profile: the native independent validation rejects any program
containing the new ghost node, even in a contract, until the relevant
translation boundary has separately been reviewed.

No whole-sum comparison is added. An already checked active nominal sum
payload of an admitted record type can itself be compared, under the
existing variant guard. A whole `Option<Record>`, unsized slice, reference
or resource has no new equality operation. Extending equality to tagged
values would require a separately defined active-variant relation, never
comparison of inactive slots or padding.

Examples and tests cover exact nested field and record-array frames,
logical equality/negation, empty typed arrays, guarded aggregate
payloads, false frame and out-of-bounds claims, malformed dead MIR and
rejection of executable comparison. They are evidence for the narrow
model, not a proof of the complete compiler.
