# Proposed proof-only owned-sequence teaching examples

These are **inactive source drafts** for the separate closed finite-result
profile specified in
[owned-sequence-source-design.md](../../../docs/owned-sequence-source-design.md).
They do not currently establish source admission. They use the actual
proposed ordinary syntax, not a surrogate static graph or host-language
implementation. Keep them out of source-verification CI until the
lowerer and proof consumer for this profile are available.

Each source has one parameterless verified main, effects [Alloc],
explicitly typed initialized ordinary locals and Vec owners, only direct
primitive operations, conditions that are bool locals, explicit normal
returns and owner drops. The only postcondition is an exact finite list of
permitted literal results. All other return literals in impossible status
branches are **outside** that list: verification must prove those branches
cannot occur, rather than silently accepting a fallback. No loops, generic
resource helpers, lexical loan variables, projections from copied values,
or dynamic field constructors are required.

## Programs and expected abstract results

| Draft | Purpose | Exact modeled result set |
| --- | --- | --- |
| [record_samples.rb.txt](record_samples.rb.txt) | One concrete specialization of a const- and type-generic initialized record, two pushes, full denial, successful lower reserve, copy overwrite, attempted genuine growth and moved identity. | Initial reserve denied: Sample(0,0,[0,0]); first success and later growth denied: Sample(9,32767,[255,0]); both grows available: Sample(7,-32768,[1,255]). |
| [signed_scalar.rb.txt](signed_scalar.rb.txt) | Empty zero-target reserve, failed push before allocation, one growth, exact signed minimum, full denial, equal reserve and ownership move. | Genuine reserve denied: -1; available: -32768. |
| [mixed_lengths.rb.txt](mixed_lengths.rb.txt) | Distinct Vec<u16> and Vec<bool> peers, independent typed growth choices, exact initialized lengths, both explicit drops. | Values growth available: 2; values denied and flags available: 1; both denied: 0. |
| [zero_width_value.rb.txt](zero_width_value.rb.txt) | Fully initialized [u8;0] is one typed element, with nonzero logical budget cost. Empty or full push fails; successful initialized read yields exactly the empty value. | true for both reserve outcomes. |

Here Sample has four scalar leaves: u64 tick, i16 reading, and two
initialized u8 tags. The first proposed capacity bound is 64 / 4 = 16
elements, not bytes or a physical allocation size. The extrema are checked
ordinary scalar literals. The original source's complete record is returned
through an exact read. Replacing the independently copied local cannot
change the value stored in the owner. The final successful growth appends a
third record, transfers the same identity, and reads the first record.
A denied growth reads the still-initialized second record. A push at capacity
does not implicitly grow or consume a reserve response.

For mixed lengths there are two genuine reserve requests on every normal
path. The second request belongs to a different typed owner. Both owners
are retired, including paths where neither growth is available. The
returned lengths use actual direct observations, not guessed constants.
For zero-width values, cost uses max(1, scalar leaves), so their first
profile still permits no more than 64 conceptual elements. An empty
array value is not a missing element or an uninitialized region, and a
single successful insertion changes sequence length despite zero scalar
leaves.

## Independent finite schedule oracle

[oracle.py](oracle.py) computes these exact outcomes with a separate
pure immutable typed sequence model, explicit reserve choices and unique
logical identities. It enumerates 11 complete response schedules and 104
owner/result steps, checks all returned values, capacity in elements,
full initialized prefixes, unchanged peer frames, exact ownership moves
and retirement. No allocator, native ABI, pointer, host operation, timing
or physical layout is simulated.

The checked-in [reference.trace](reference.trace) is a deterministic
normalized projection suitable for a later independent typed-source model
comparison. It includes all owner operations and final returned values,
not every ordinary local copy assignment; the source's copied-value
separation is tested by the subsequent exact re-read. Identity numbers
are creation order starting at 1, not physical addresses. Format:

- S|case|ADchoices|typed-result|consumed|peak-owners|peak-logical-cells|retired-ids
- E|operation|owner-name|detail|result|live-owner-snapshots
- X closes one schedule.

A is available and D is denied; no-op reserve uses response "-" in its
event detail. The values s(tick,reading,tag0,tag1), i16(n), u16(n), u64(n),
b0/b1 and a() encode complete typed values. The last case's a() is the
initialized empty array. An owner snapshot is
name@identity:shape:capacity:[val;val], with all live snapshots sorted by
name and separated by commas outside values. Drop records the retired
snapshot; move records the destination and preserved abstract identity.
Every schedule ends with zero live owners. The allowed result sets above
are independently computed and compared for equality, not just inclusion.

Regenerate/check the trace with the guarded ordinary Python environment:

~~~sh
python3 rable/tests/spec/owned-sequence-examples/oracle.py \
    rable/tests/spec/owned-sequence-examples/reference.trace --check
~~~

## Near misses awaiting the actual source/proof route

[variants.py](variants.py) generates 14 inactive negatives from the real
drafts into a caller-provided scratch directory. They challenge:

- incomplete literal result sets after genuine available/denied growth;
- reading a spare-but-uninitialized element, and reserve requests above
  the shape-specific admitted domain (including zero-width shapes);
- use of a moved source, wrong nominal type with equal shape, mismatched
  const specialization, malformed literal array, wrong-type owner transfer,
  and missing explicit cleanup on an early branch;
- scalar literal outside signed width, extra unrepresented postcondition,
  and unsupported projection directly from a primitive result.

The actual source lowerer and proof engine must refuse each at its correct
typed or dynamic proof stage. An out-of-profile reserve is not an ordinary
denial. No claim is made here that a particular diagnostic/refutation or
counterexample is already implemented, or that all permitted finite
outcomes imply general modular contracts or executable admission.
