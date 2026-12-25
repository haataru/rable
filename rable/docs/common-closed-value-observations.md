# Common closed value observations

This note records the ordinary data-only comparison of the pure MIR and
closed sequence profiles at checkpoint `da78cf3`. Both use the same
source parser, concrete specialization and nominal catalog, but their
executable logical representations and expression evaluators are distinct.
The comparison is not an equivalence theorem or native code validation.

## Shared observations

The fixture `compiler/rable-semantics/tests/common_closed_value_semantics.rs`
lowers the same exact closed type and complete literal in each profile.
It compares the complete type, including concrete nominal identity and
declaration-order fields, and complete initialized value returned by the
pure reference evaluator. The pure side uses an ordinary named
`#[total]` function, not the process entrypoint: pure `main` cannot
return an aggregate, and ordinary aggregate-returning functions must
declare totality. The separate proof-only sequence profile permits
aggregate closed results without using the process ABI.
The sequence reference executes both modeled
reserve responses; successful reserve stores and reads a copy of the value,
denial returns an independently retained copy. Both sequence histories
retire their owner explicitly. Copying a value and then replacing the
source local does not mutate the retained logical value.

The intersection exercised includes:

- all fixed-width integer variants and bool, exact signed/unsigned bounds,
  and typed module constants;
- fixed scalar arrays and arrays of concrete records, including empty
  arrays with distinct element types;
- nested nominal records and record-array fields, field initializers
  written out of declaration order, and concrete type/const specializations
  with constant aliases;
- empty record arrays and equal-layout phantom const specializations.
  Matching representation or leaf count does not erase the type identity.

The nested const-template extension is separately exercised by
`compiler/rable-semantics/tests/nested_const_record_values.rs`. Its
common concrete catalog includes const-bearing child records and arrays
of those records, repeated capacities zero, one and two, alias and
literal specializations, and a declaration's global constant that must
not be captured by a caller's same-named const parameter. Complete
record values, child types, initialized empty arrays, projections and
retained collection copies agree in the pure and finite sequence
observations.

Wrong-width values, nominal mismatches, missing/duplicate fields, wrong
array extents and incompatible empty-array types reject on both sides.

## Profile boundaries

The shared complete-literal and whole-copy semantics do **not** make
closed sequence expressions a superset of ordinary pure MIR expressions.
At this checkpoint the sequence source route accepts complete typed
literals or direct initialized copy locals as operands, and its own
sequence primitives and direct call/conditional forms. Arbitrary ordinary
value expressions are not implicitly imported into it. In particular,
computed arithmetic, array construction from computed or local
elements, and a field assignment are tested as legal pure expressions
but unsupported sequence source. An explicit extension now shares the
exact record field lookup and admits typed copy projection in the
independent sequence reference: the
`compiler/rable-semantics/tests/owned_sequence_project_reference.rs`
fixture compares nested concrete record fields, zero-width fields,
conditional Some payloads and copy helper projections against ordinary
pure source observations. This separate typed extension does not imply
general expression admission, mutation of a record field, or extraction
from a None outcome. The finite source layer now admits direct
`local.field` reads as explicit immutable typed copy temporaries;
`compiler/rable-semantics/tests/owned_sequence_projection_source_reference.rs`
compares actual source-lowered observations for those reads in Some arms,
copy-call arguments, return expressions and collection operands. Nested
reads need separate initialized local bindings; arbitrary temporary,
index, dereference and field-assignment forms are outside this extension.

Sequence collection elements have independent finite shape and resource
limits (up to 32 scalar leaves per element, cost at least one), including
zero-width values which still occupy logical positions. The copy-value
comparison does not imply support for generalized borrows, references,
stored sums, owner-valued elements, host I/O, or the pure profile's wider
control and expression forms.

The tests execute typed graphs and concrete response histories; they do
not instantiate a proof token, establish universal source equivalence, or
make a claim about a generated binary.
