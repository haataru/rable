# Pure aggregate equality: independent model and acceptance plan

This is a data-level audit and test plan, not a production language
feature. The proposed first consumer is contract-only comparison of
existing initialized, closed nominal record values and the already
admitted one-dimensional fixed arrays of such records. Tuple-shaped
ordered products appear in the mathematical model only; this design
does not add tuple syntax, ordinary executable comparison, new aggregate
layouts, or any native operation.

The model is intentionally independent of the MIR lowerer, proof term
construction and the concrete interpreter. See
[PureAggregateEquality.lean](../formal/lean/PureAggregateEquality.lean).

## Exact relation

Let a type shape be either a scalar kind, ordered product of initialized
fields, a nominal record wrapper around its exact declared field shape,
or a fixed-length initialized array of an exact element shape. Field
labels are part of the shape, along with declaration order. Record
identity includes the concrete generic/const specialization and exact
layout; equal flattened widths alone are not equality of shapes.
Scalar kinds distinguish bool and signed/unsigned widths. The abstract
word representation has no padding or inactive cells.

There are two distinct decisions:

1. Check that the selected aggregate type is in the existing admitted
   layout domain, and that both operands have the same exact type/shape.
   Nominal definition agreement, array length, every field label/type
   and scalar representation are checked even when an aggregate
   happens to have no scalar leaves. Invalid shape is rejection, not
   the ordinary boolean false.
2. On two initialized, defined values of that type, recursively compare
   corresponding fields/cells in declaration/index order. A scalar
   leaf is compared in its own type; ordered product/array equality is
   conjunction of all corresponding subvalue equalities. There is no
   layout-only, prefix-only, address, identity, hash or padding
   comparison. For a valid empty fixed component the conjunction is
   vacuously true, but its element type remains part of decision 1.

Not-equal is the logical complement of equal only after both decisions
can be made. A malformed or undefined operand does not become a true
not-equal result. A recursive conjunction may short-circuit *value*
comparison, but must not hide an uninitialized/undefined operand, an
invalid nested shape, or an arithmetic/projection error in a required
operand evaluation. Both operands must first be defined as complete
typed values. Existing surrounding logical guards may make an entire
comparison unreachable; do not remove or add guards selectively
inside the comparison.

A comparison of current or old values is over their exact immutable
logical snapshots at the specified time. A later write to a current
record or array does not change an old value or authorize reading a
former uninitialized cell. Contract observation and executable
ownership are separate.

The first proposed extension excludes compared references, slices,
owning resources, owning or other sum values, mixed shapes, recursive
nominal layouts and arbitrary array nesting. A previously admitted
guarded sum payload which is itself a complete eligible record can be
compared as that record, not as the sum representation. Reuse existing
record/array layout and term-work limits. Do not silently flatten
additional shapes, truncate fields/indices or increase any budget to
obtain a successful proof.

## Independent finite theorem model

The Lean model defines a finite recursive shape, with nominal/field
wrappers and shape-indexed complete values. The scalar integer case
uses canonical finite values; actual Rable width and value admission
remain a separate compiler premise. Ordered products are mathematical
tuples, not new Rable source constructs. Arrays are functions on
Fin n, so precisely all initialized indices exist and an empty array
has no inhabitant index. The shape-level comparison gate returns
none on mismatched types, with some true/false reserved for same-shape
comparison.

The central theorem proves the recursive equality test true exactly
when the two shape-indexed values are equal. Consequences include
reflexivity, symmetry, transitivity, inequality as complement,
componentwise product and array equality, and a single differing array
cell forcing false. The gate theorems establish that equal field
contents cannot erase a different nominal name, field label, scalar
kind, fixed length or even an empty array's element type.

This checks the pure data relation. It does not prove Rable's actual
shape checker, source lowering, logical term construction, SMT
encoding, proof admission, or correspondence between a flattened
compiler value and the independent recursive shape. A value
interpretation/preservation proof would be separate. The model's
mathematical completeness for finite data does not establish a
complete or sound general program verifier.

## Reference-model cross-check requirements

An independent concrete evaluator can check each candidate comparison
on actual typed snapshots against an oracle made by recursively walking
the declared shape. The oracle must first determine shape compatibility
and full value definedness, then walk each ordered declaration/array
index once. For same shape, compare all scalar pairs by their true
scalar representation; do not use the verifier's equality construction
or a generated SMT result as the oracle. A flattened implementation
requires a checked correspondence from every recursive leaf to exactly
one matching scalar cell, with no omission, overlap, wrong order or
layout-only shortcut.

When exercising the proof route, separately require the actual typed
graph to be accepted (and the exact proof token to bind it). Run the
reference on concrete defined values and compare the boolean and
resulting ordinary observation. A solver SAT candidate is a concrete
refutation only after successful independent replay of its input and
effect choices; an unsupported term or exhausted traversal budget
stays unknown. The first implementation is ghost equality only:
comparison expressions used in ordinary executable positions must
remain rejected rather than being inferred executable by this finite
model.

| Test family | Independent expected observation |
| --- | --- |
| Same closed record, all leaves equal | True, including nested fields and eligible initialized arrays. |
| One differing scalar at each leaf position | False regardless of where the mismatch occurs; all other fields exact. |
| Two nominal records with the same flattened field types/data | Reject type agreement, not false or true. |
| Different specializations with coincidentally equal layout | Reject exact type agreement. |
| Same nominal name with different raw declaration shape | Reject the inconsistent nominal definition independently of selected path. |
| Same shape with different field labels/order/type | Reject shape agreement; swapped data in a valid same shape compares by declaration order. |
| Every allowed scalar width and bool | Exact leaf equality at zero/minimum/maximum and adjacent distinct values. Distinct signed/unsigned/boolean kinds cannot be compared as interchangeable words. |
| Eligible fixed arrays with equal records | True for exact corresponding elements; one changed nested field in first/middle/last cell gives false. |
| Different fixed lengths, same common prefix | Reject type agreement; no truncated-prefix comparison. |
| Valid zero-length component with same exact element type | True; no element observation. Different element type still rejects. |
| Current versus old record after a permitted field/cell update | Old unchanged; comparison observes exactly the selected snapshot; restored value can be equal again. |
| Guarded eligible record payload | Active, initialized payload compares exactly. Undefined/inactive projection remains rejected unless the surrounding logical guard removes that entire comparison. |
| False field discovered before a later malformed/undefined operand component | No ordinary false: full operand definedness and shape checking precede value comparison. |
| Embedded ordinary executable comparison of unsupported aggregate type | Reject; ghost theorem adds no runtime operation. |
| Work/depth/layout bound exceeded | Explicit incomplete/rejection, never successful partial comparison. |

A small independent test campaign should generate legal nested product
shapes and initialized finite arrays of eligible records, change one
leaf in each position, test both equality and its complement, vary
nominal/layout tags independently of the payload, and include unchanged
zero-length fields if admitted by the actual layout checker. Every
result is compared with the same-shape recursive data oracle; every
near-miss is classified by the actual typed gate. Finite tests are useful
correspondence evidence, not substitutes for the theorem or proof.

To check the pure theorem file with the repository's pinned Lean 4.19.0
from the Rable directory:

~~~sh
lean -DwarningAsError=true formal/lean/PureAggregateEquality.lean
~~~

The axiom report must contain only the standard Lean foundations
(propext, Classical.choice, Quot.sound where used). No admitted
placeholder theorem is permitted.
