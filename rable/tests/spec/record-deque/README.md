# Record-valued bounded deque (proof-only)

The [checked source](../../../library/record_deque_example.rb) and the
generated clients reuse the ordinary
[BoundedDeque](../../../library/bounded_deque.rb) API without weakening its
all-cell or active-order contracts. They use the
[ghost structural equality extension](../../../docs/owned-value-equality-design.md);
ordinary source verification admits the contracts, not native execution.
No executable equality primitive, dynamic resource, external effect or host
behavior is added. Native generation remains closed to the ghost node.

The ordinary record has six scalar words: a nested Meta record (u16 stamp
and initialized two-element bool array), i16 delta, and a two-byte initialized
array. Each leaf varies independently. This exercises nested initialized
array fields without claiming support for nested array-of-array types.
A three-element deque has 20 words, adding a six-word item and a hidden
aggregate return word brings the push to 27; the four-element push exceeds
the existing 32-word private argument limit (33). Zero capacity still
uses the unique zero-head descriptor and actual empty backing array.

The example compares every scalar leaf explicitly in its executable
comparator. The precise ghost contract states equivalence to structural
equality of the same nominal record. An optional item comparator
guard-projects a successful payload; no whole-sum comparison or
unconditional None payload projection is needed. The closed main fills both
ends, wraps the front and back, tests full denial and maximum offset,
preserves every initialized inactive record, copies and mutates nested scalar
array leaves independently, reuses the deque, drains it and checks prior
snapshots. Its verified result contract is 42.

[oracle.py](oracle.py) generates additional pure proof clients using Python's
immutable records and standard deque. Exhaust all 21 valid descriptors for
capacities 0 through 3, reconstruct every physical record from the expected
logical sequence, independently check the direct physical transition, and
compare all record leaves and optional logical lookups for the 84 updates.
Each of the six scalar leaves is then varied in isolation. The original
closed main has ten proved findings and the generated client has 53 on the
structural-equality milestone.

The negative clients deliberately test executable record equality, omission
of one nested flag in the ghost equality contract, distinct nominal
record types with the same layout, a false preserved nested flag,
a false byte in an active result payload, an absent payload projection
both after a modular peek and from an explicit None, and a call exceeding
the private ABI word count. Across the eight negatives, the precise reports distinguish three typed errors,
four concrete refutations (including direct None), and an Unknown for the
modular absent-payload example:
the constructive empty descriptor case has already verified that its
peek returns None, but the checker did not validate a modular countermodel
for that unguarded projection. Unknown is neither a proved contract nor a
concrete refutation and never permits admission.

Run the proof-only acceptance harness:

~~~sh
bash rable/tests/integration/check-proof-record-deque.sh /absolute/path/to/rable
~~~

The generator can also run independently into a scratch directory with
the source path and output directory as arguments:

~~~sh
python3 rable/tests/spec/record-deque/oracle.py \
    rable/library/record_deque_example.rb /absolute/scratch/directory
~~~

This checks independently chosen finite data expectations using ordinary
source verification. It is not a native artifact, backend validation or
proof of the compiler as a whole.
