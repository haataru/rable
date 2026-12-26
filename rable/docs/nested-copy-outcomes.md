# Nested Copy outcomes: admission boundary

`Result<Option<Excursion>, BatchError>` is a useful type, but is **not**
admitted. The current [batch API](temperature-batch.md#checking-a-header-once)
matches the checked header, then matches the optional result. Both operations
are verified; this is not a desugaring of the nested type.

## Why this is not a parser change

- The parser represents the application. In [specialization](../compiler/rable-mir/src/lower/mono.rs),
  a named enum is not a legal type argument of another sum. The [nominal
  catalog](../compiler/rable-mir/src/lower/mod.rs) validates sum arguments
  against owned **record** layouts before collecting enums, even for phantom
  arguments. Source order must not decide whether a closed type is valid.
- [Sum layout](../compiler/rable-mir/src/record_layout.rs) assigns a tag
  word followed by disjoint slots for **every** variant payload. Active
  payload fields can be scalars or bounded record/array values, not sums.
  [Symbolic validation](../compiler/rable-logic/src/calls.rs) uses one
  term per payload field. This count is not the number of ABI words.
- [Native lowering](../compiler/rable-codegen/src/lower.rs) zero-fills
  inactive slots. Its projection of an aggregate from a sum currently
  handles records and arrays, not an inner sum. The independent
  [interpreter](../compiler/rable-semantics/src/machine.rs) must preserve
  nested active values and reject malformed annotations, rather than
  treating raw payload words as a new enum tag.

## Suggested first supported subset (not implemented)

1. Resolve **acyclic closed Copy enums**, including fieldless ones, in
   dependency order. Track identities, not merely widths, and validate unused
   alternatives and phantom arguments. Reject cycles, borrowing and owning
   resources. Retain the current finite budgets for nodes, depth and words
   throughout expansion, rather than checking only the final flattened size.
2. Keep the existing private format. At the application boundary the expected
   fixture has five words: outer tag, inner option tag, index, direction,
   error tag. Only an active outer variant may expose its field. Reading
   `Ok(Some(...))` requires both tag facts. An invalid inner tag in an
   **active** value is not a “missing” value. Inactive storage does not
   introduce assumptions about an active arm. Do not silently widen sum
   equality or the FFI/object ABI.
3. Build typed construction, match, and guarded projection on that descriptor.
   At calls and returns test recursive nominal identity and reject bad widths.
   Compare independently interpreted MIR and observed native results for
   Ok(None), Ok(Some(record)), and each Err. Cover a zero-width payload,
   structurally identical but distinct enum names, phantom arguments, exact
   budget boundaries, and a false contract on the inner tag. False contracts
   must not emit a new executable; a diagnostic for an unsupported layout is
   not a mathematical counterexample.
4. Only then enable specialization in the source frontend. Update the
   negative CLI fixture to a positive one **only for** the admitted subset.
   The stdin/ordinary-source composition release gate remains independent.
