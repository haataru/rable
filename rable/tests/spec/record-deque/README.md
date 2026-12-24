# Proposed record-valued bounded deque

These fixtures are **inactive** until the ghost structural equality
implementation is checked. They reuse the ordinary
[BoundedDeque](../../../library/bounded_deque.rb) API without weakening its
all-cell or active-order contracts. No native equality, new compiler
interface, dynamic resource, external effect or host behavior is assumed.

The ordinary record has six scalar words: a nested Meta record (u16 stamp
and initialized two-element bool array), i16 delta, and a two-byte initialized
array. Each leaf varies independently. This exercises nested initialized
array fields without claiming support for nested array-of-array types.
A three-element deque has 20 words, adding a six-word item and a hidden
aggregate return word brings the push to 27; the four-element push exceeds
the existing 32-word private argument limit (33). Zero capacity still
uses the unique zero-head descriptor and actual empty backing array.

The [future source](future-main.rb.txt) compares every scalar leaf explicitly
in its executable comparator. The precise ghost contract states equivalence
to structural equality of the same nominal record. An optional item
comparator guard-projects a successful payload; no whole-sum comparison or
unconditional None payload projection is needed. The closed main fills both
ends, wraps the front and back, tests full denial and maximum offset,
preserves every initialized inactive record, copies and mutates nested scalar
array leaves independently, reuses the deque, drains it and checks prior
snapshots. Correct return is intended to be 42.

[oracle.py](oracle.py) generates inactive .rb.txt clients using Python's
immutable records and standard deque. Exhaust all valid descriptors for
capacities 0 through 3, reconstruct every physical record from the expected
logical sequence, independently check the direct physical transition, and
compare all record leaves and optional logical lookups. Each scalar leaf is
then varied in isolation. The seven inactive negatives test runtime record
equality, omission of a nested flag in the ghost equality contract, distinct
nominal record types with the same layout, a false preserved nested flag,
a false byte in an active result payload, an absent payload projection,
and a call exceeding the private ABI word count. Once proof admission
exists, classify actual source/type errors and concrete proof refutations
rather than calling every rejection a counterexample.

The generator runs in a scratch directory with the source path and output
directory as its two arguments:

~~~sh
python3 rable/tests/spec/record-deque/oracle.py \
    rable/tests/spec/record-deque/future-main.rb.txt /absolute/scratch/directory
~~~

This establishes only finite independent data expectations and fixture
construction until the actual source is verified. Do not put these
temporary source drafts in current CI or claim they execute.
