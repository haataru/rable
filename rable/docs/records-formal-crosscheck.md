# Flat nominal records: independent product model

`../src/formal/lean/RecordModel.lean` defines three independently authored mathematical product types. These theorems characterize fields and pure value replacement, not the Rust typechecker or machine ABI. In Rable, records are nominal, so equal field layouts with different declared names are not interchangeable. The Lean model does not itself prove the Rust implementation's nominal check.

- `contains_exact`, `inactive`, and `contains_endpoint` describe an interval with a Boolean active field. `interval.rb` verifies the parametric field relation and executes the endpoint case from a record literal with out-of-declaration-order fields.
- `replacement_fields`, `copy_source_unchanged` and `concrete_copy` model value semantics. `copy.rb` creates a distinct copy, replaces it and reads both original and copy, expecting 93, without a pointer alias.
- `mixedSum_exact` and `mixedSum_concrete` describe a heterogeneous record with seven scalar words. `seven_words.rb` uses a verified helper with a flat record argument, crossing the six-register integer parameter boundary. The independent decoded executable and Linux observations check the concrete call; they are not a general ABI theorem.
- `false_field_contract` constructs a witness with a valid ID and a distinct magnitude. `negative/wrong_field.rb` requires that the solver counterexample be confirmed by MIR and report both field names.

`../src/formal/lean/check-records.sh` runs all nine theorem checks and four paired Rable fixtures. It requires exact native/model agreement or a replay-refuted contract. The theorem model does not include layout, borrowing, concurrency, or nested records.
