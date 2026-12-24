# Proposed pure subslice field parser

This is an application fixture for the
[call-only shared subslice design](../../../docs/shared-subslice-reborrow-design.md).
The source [future-main.rb.txt](future-main.rb.txt) and generated near
misses are deliberately inactive text until the separate typed MIR,
proof, reference and native admission routes exist. Do not feed them
to CI as current supported source. There are no file, allocation,
host or arbitrary-pointer effects in this fixture.

## Public behavior of the parser

A big-endian field contains exactly two octets. The pure inner decoder
receives a shared two-byte view and returns a u16. Its exact mathematical
contract is high byte times 256 plus low byte, with explicit widening
casts in both source arithmetic and typed specifications. No overflow or
implicit reinterpretation of host memory.

The fallible `read_at` helper receives a dynamically sized shared
parent, not an owned array. It first checks offset<=parent.len,
then computes remaining=parent.len-offset; fewer than two bytes yields
TRUNCATED (65536). Only while two bytes remain does it calculate
offset+2 and call the inner decoder on the immediate
`&(*r)[offset..end]` argument. The separate `read_window` helper
checks lo<=hi<=parent.len and gives the parser its smaller child.
Invalid extent yields BAD_WINDOW (65537). A valid extent with
insufficient bytes still returns TRUNCATED, not BAD_WINDOW. The
widened u32 result makes both error codes disjoint from all u16 values;
these are example-specific status values, not a generic Result API.

Nested calls operate on the selected view: reading the next backing
array cell is not legal just because it physically exists past the
parent/child boundary. The contracts describe offsets relative to the
logical parent and child. An arbitrary u64::MAX offset is rejected
before any machine arithmetic can wrap the end coordinate.

There are two additional operations: window_size admits full or empty
windows (including the endpoint of the parent), and overlapping_fields
passes two overlapping shared child arguments of length two into an
ordinary helper; the field checksum specifies both actual sequences.
read_and_parent reads the same parent's first selected byte after
the child call, which must not consume or mutate that parent.

The closed main fixture borrows the interior of a nine-byte backing
array and then projects further windows. It checks 258, 65535, exact
truncation, reversed/outside and empty spans, an extreme offset,
the empty parent, full/zero extents, preserved parent and overlapping
shared inputs. Correct end-to-end execution returns 42; its postcondition
excludes the consistency-failure sentinel 99.

## Independent expected values and rejects

~~~sh
python3 rable/tests/spec/shared-subslice-window/oracle.py
~~~

The pure oracle compares ordinary byte-sequence projection and big-endian
decoding against independent flat-offset arithmetic. It checks all
65536 possible two-byte values, every active parent length 0..64,
extent pairs and boundary offsets (including u64::MAX). The synthetic
backing includes an irrelevant leading and trailing byte. This is a
mathematical/application expectation check, not an interpreter, proof,
compiler run or native equivalence result.

`variants.py` derives sixteen isolated near misses as inactive .rb.txt
files. The typed-source audit confirms all sixteen parse normally; five
unsupported child/storage/coordinate shapes reject during MIR lowering.
Eleven legal typed shapes retain proof obligations and must later refute.
Once the full profile is integrated, all must refuse executable admission:

- false byte order or relative-index contract, and false extent;
- out-of-child index, dropped offset/remaining guard, wrong start/end,
  backing cap substituted for dynamic parent extent, reversed child;
- storing or escaping the child, mutable child, exclusive parent,
  incompatible signed coordinate;
- second overlapping window extending outside the parent.

An immediate shared child is valid only for the callee invocation.
No lexical child binding, escaping reference, exclusive reborrow,
alias writeback, general collection object or stable runtime memory
claim follows. When the integrated source route exists, verify these
exact contracts, check the reference projection separately, and run
the admitted pure source fixture; do not lower the sibling/parent
examples through an unchecked array slice path.
