# Direct nested Copy sum acceptance

The ordinary value profile supports *direct* payload-bearing sums inside
payload-bearing sums, such as `Result<Option<u8>,u16>`. The compiler, ordinary
verifier and independent model use the bounded checked layout; the positive
fixtures below exercise the actual ordinary native build. The shared layout
allows up to eight sum levels and 32 flattened words (including all tags and
inactive payloads); the existing private calling limits still apply. The
acceptance suite is a source-to-ELF test of that profile, not a release approval
or a universal theorem about generated binaries. It does not enlarge the
private ABI, add raw layouts or enable nested ownership resources, indirect
sums, effects, aggregate sum equality, or an external calling convention.
## Positive fixtures

- [`result-library/nested.rb`](../examples/result-library/nested.rb) instantiates
  the ordinary, imported generic `Result<Option<u8>,u16>`, not a flattened
  application enum. Construction and guarded contracts distinguish `Ok(None)`,
  `Ok(Some(0/255))` and `Err(65535)`. Nested exhaustive matches consume the value;
  copies are reassigned across inner and outer variants and the original is
  preserved. The expected full native/model return is `u64::MAX` (exit 255).
- [`sums/nested_payload.rb`](../examples/sums/nested_payload.rb) declares the
  outer nominal first, before its inner dependency, passes/returns nested
  values across ordinary calls, and distinguishes all outer/inner variants.
  Signed `i64::MIN`, a full-width `u16` error and a copied value are observed
  independently by the MIR and decoded ELF model. Expected return: 42.
- [`sums/nested_limits.rb`](../examples/sums/nested_limits.rb) constructs and
  projects eight direct nested sum levels (outer root counts as one). A separate
  type has exactly 32 flattened words: outer tag + inner tag + 15 inner array
  elements + 15 inactive/active sibling words. Its scalar-returning private
  call must preserve all tags and payloads. Expected return: 42.

The tests intentionally neither compare nested sums by equality nor read any
inactive slot as a value. Inactive behavior is exercised through tag changes,
valid observations and denied access. Canonical physical zeroing, malformed
MIR and logical representation invariants require the separate layer-local tests.

## Denial cases

The existing `driver` test enumerates every file in `examples/sums/negative`.
The nested-specific cases distinguish mathematical refutation of an unproved
outer tag, inner tag or contract projection from an unsupported source/layout:
cyclic dependency, nine levels, 33 physical words, nominal mismatch despite
identical shape, arrays/records/references/resources containing nested sums,
new nested equality and a too-large hidden-result ABI argument. Both verify and
build must fail; no output executable may be emitted. The earlier direct nested
payload denial moves to the positive fixtures; the generic
`negative/nested_outcome.rb` remains a denial because it also contains a
fieldless enum payload (`BatchError`), not a direct `Ty::Sum` value.

## Reproduction on an integrated candidate

Run the ordinary pinned workspace CLI tests (already selected by CI):

```sh
cargo +1.100.1 test --locked -p rable-cli --test result_library
cargo +1.100.1 test --locked -p rable-cli --test driver payload_sums_match_returns_and_abi_cross_native_model
cargo +1.100.1 test --locked -p rable-cli --test driver invalid_sum_shapes_and_wrong_variant_access_are_rejected
```

The native comparisons are Linux x86-64 only. These examples do not assert
support for generic function inference over sums, aggregates containing sums,
unit enum payloads, or ordinary effectful stdin/stdout composition.
