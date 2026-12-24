# Proof-only owned-sequence teaching examples

These are ordinary sources for the separate closed finite-result proof
profile specified in
[owned-sequence-source-design.md](../../../docs/owned-sequence-source-design.md).
They are checked by the actual sequence source lowerer and finite proof
consumer, and independently evaluated as abstract logical data.
The .rb.txt suffix keeps these fixtures separate from the ordinary pure
or executable source-example sweeps. No conventional build, native
execution, host allocation or general modular contract support follows.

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

| Proof-only source | Purpose | Exact modeled result set |
| --- | --- | --- |
| [record_samples.rb.txt](record_samples.rb.txt) | One concrete specialization of a const- and type-generic initialized record, two pushes, full denial, successful lower reserve, copy overwrite, attempted genuine growth and moved identity. | Initial reserve denied: Sample(0,0,[0,0]); first success and later growth denied: Sample(9,32767,[255,0]); both grows available: Sample(7,-32768,[1,255]). |
| [signed_scalar.rb.txt](signed_scalar.rb.txt) | Empty zero-target reserve, failed push before allocation, one growth, exact signed minimum, full denial, equal reserve and ownership move. | Genuine reserve denied: -1; available: -32768. |
| [mixed_lengths.rb.txt](mixed_lengths.rb.txt) | Distinct Vec<u16> and Vec<bool> peers, independent typed growth choices, exact initialized lengths, both explicit drops. | Values growth available: 2; values denied and flags available: 1; both denied: 0. |
| [zero_width_value.rb.txt](zero_width_value.rb.txt) | Fully initialized [u8;0] is one typed element, with nonzero logical budget cost. Empty or full push fails; successful initialized read yields exactly the empty value. | true for both reserve outcomes. |

Here Sample has four scalar leaves: u64 tick, i16 reading, and two
initialized u8 tags. The first profile capacity bound is 64 / 4 = 16
elements, not bytes or a physical allocation size. The extrema are checked
ordinary scalar literals. The source's complete record is returned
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
normalized projection now compared with the actual independently evaluated
typed-source graph. It includes all owner operations and final returned values,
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

## Negative source and proof cases

[variants.tsv](variants.tsv) is the shared source mutation manifest for
the Rust integration test and [variants.py](variants.py), which can
materialize all fourteen cases into a caller-provided scratch directory.
They challenge:

- incomplete literal result sets after genuine available/denied growth;
- reading a spare-but-uninitialized element, and reserve requests above
  the shape-specific admitted domain (including zero-width shapes);
- use of a moved source, wrong nominal type with equal shape, mismatched
  const specialization, malformed literal array, wrong-type owner transfer,
  and missing explicit cleanup on an early branch;
- scalar literal outside signed width, extra unrepresented postcondition,
  and unsupported projection directly from a primitive result.

All fourteen actual negative sources parse. Nine fail typed source
lowering (ownership, shape, width or source-profile checks). Five lower
correctly but receive precise finite-proof refusals: two incomplete return
sets with independently observed forbidden ordinary returns, one spare
read with initialized length two and index two (independent logical index
fault), and two out-of-profile reserve requests (independent incomplete
results before consuming any growth choice). An out-of-profile reserve is
not an ordinary denial. No unsupported or failed proof is admitted.

Run the actual proof/reference integration tests from rable/:

~~~sh
cargo test --locked -p rable-logic --test owned_sequence_teaching
~~~

The Rust test verifies all four original sources, enumerates the independent
reference demand trees and compares each complete exact growth/result
observation to the proof relation and the checked-in Python trace: 11
normal schedules and 104 owner/result steps, including full peer and
retirement frames. It also checks the actual copied-local overwrite
preserves the original full initialized prefix. The test participates in
the ordinary Rust workspace checks, but creates no executable Rable
artifact. This limited checked source profile is not a general modular
proof theorem or a language runtime.