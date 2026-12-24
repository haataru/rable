# Compositional owner record-builder: staged fixture

The [application design](../../../docs/resource-record-builder-acceptance.md)
and [owner-function grammar](../../../docs/compositional-heap-owned-functions-design.md)
specify the first compositional heap-owner acceptance target. The
[future source](future-main.rb.txt) follows that agreed narrow grammar:
ordinary verified functions with explicit Alloc, Vec<u8> owners, exact
resource queries and direct owner-local actuals. It is intentionally
inactive text, not an accepted Rable example. Do not feed this fixture
to source CI until typed ResourceProgram, compositional proof and
reference admission are available and verified.

The sample's reusable make_empty, identity, reserve_to, append_byte,
inspect_len and inspect_byte helpers establish fresh or same-origin owned
returns, exact successful/failed reservation, full-capacity push
semantics and checked initialized reads. They do not forward borrowed
formals to user-defined helpers. The entry explicitly composes calls,
branches on each ordinary status, transfers the journal by value and
disposes of all created resources.

The first complete record is [1,65]. The peer buffer is [127]. Attempting
a full-capacity push returns false, with no reallocating behavior. The
journal is passed through an ordinary user function and received under
a new owner binding. If growth to absolute cap five succeeds, encode
the next record [2,0,255]; otherwise retain the exact original
two-byte prefix before dropping. No raw text conversion is presumed.

| Ordinary exit | Exact terminal journal | Peer |
| ---: | --- | --- |
| 20 | empty; cap 0 | not created |
| 21 | [1,65]; cap 2 | empty; cap 0 |
| 22 | [1,65]; cap 2 | [127]; cap 1 |
| 42 | [1,65,2,0,255]; cap 5 | [127]; cap 1 |

Every created identity is explicitly retired before the ordinary
return. The impossible internal mismatch sentinel 99 is excluded from
the source postcondition; it is not an allowed status.

## Independent logical oracle

~~~sh
python3 rable/tests/spec/resource-record-builder/oracle.py
~~~

This Python test has no host input/output semantics or native backing
resources. It models a map of unique logical owning places to immutable
identity/capacity/prefix snapshots, a monotonic identity lineage and
an explicit sequence of permitted abstract growth decisions. It checks
all eight decision schedules for initial/peer/record reserve sites
(including unused decisions on early exit), exact peer and moved owner
frames, no implicit allocation on push, explicit retirement and
ordinary typed return outcomes. It also checks reusable reserve
semantics around capacities 0,1,2,63,64 and all allowed targets,
push behavior for every individual byte on empty/near-full/full
logical owners, and explicit refusal of stale/duplicate/uninitialized/
out-of-profile abstract resource operations.

The test is an independent expected relation for the staged source
and future proof/reference implementation, not a Rable evaluator.
The resource call boundaries are represented logically; it does not
simulate actual stack packets, nested loans or native allocator
behavior. Those must be established separately by typed ownership
rules and the checked summary/reference relation. No arbitrary host
file, descriptor or machine state is accessed.

## Deterministic reference trace

[journal.trace](journal.trace) contains all eight allocation-decision
schedules projected to caller-visible logical owner places. It is
generated independently by the pure oracle; its default run checks
that the checked-in bytes match the current generator. Regenerate
from the repository root with:

~~~sh
python3 rable/tests/spec/resource-record-builder/oracle.py --emit-trace > rable/tests/spec/resource-record-builder/journal.trace
~~~

The ASCII line-oriented format is intentionally independent of any
compiler or Rust serialization library:

- `S|bits|exit|used_decisions|retired_ids` begins a schedule. Bits are
  initial reserve, peer reserve and record-growth decision (0 denial,
  1 allow); unused suffix bits on an early exit remain in the schedule.
  Retired IDs are comma-separated logical creation ordinals.
- `E|operation|place|argument|result|before|after` records a complete
  abstract helper invocation or explicit retirement. The argument
  is target capacity for reserve, byte for push, index for at,
  destination place for pass, and `-` otherwise. The result is 0/1
  for status, decimal scalar for len/at, or decimal creation ordinal
  for make/pass/drop (ownership evidence, not a source scalar return).
- Snapshot fields are comma-separated `place@id:capacity:hexprefix`
  entries sorted by place, `-` for no owners and `-` in place of
  an empty initialized prefix. IDs start at one by fresh creation
  order. They are test-local lineage names, never native addresses.
- `X` ends a schedule. Every created owner is retired on all ordinary
  exits and the final snapshot is empty.

The trace checks exact caller-visible before/after state and peer
framing, not internal call packet/frame implementation. A reference
projector must separately account for the actual typed call Enter/Return
and move/loan lifetime consistency before normalizing those snapshots.
Identity numbering can be alpha-renamed only by actual creation order;
equal byte contents never merge identities.

## Inactive near misses

The [generator](variants.py) produces sixteen .rb.txt near misses, not an
ordinary compiler workload. The finalized source lowerer and structural
checker accept the canonical draft's seven functions, 36 entry call sites,
peak two live owners and call depth two. All sixteen negative drafts parse:
eight reject structurally and eight retain legal typed shape but must fail
later proof (no artifact admission). This typed audit is not a proof.
The variants cover:

- fresh/same-origin owner provenance and false length promises;
- reserve denial frame and wrong push status/byte;
- mutation/consumption through an unsuitable loan;
- initialized length versus capacity at reads;
- moved/duplicate owner use, forgotten peer cleanup;
- out-of-profile reserve, ignored growth denial, wrong peer frame;
- missing effect declaration.

The application design also lists cross-call alias and nested-forwarding
counterexamples beyond this first fixture. No implementation or source
admission is inferred from this pure oracle. Future source integration
must compare exact prefixes, ownership and failure states, not solely
the small exit code.
