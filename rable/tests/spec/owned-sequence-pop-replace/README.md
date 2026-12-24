# Typed pop and replace teaching examples (proof-only)

These three source fixtures are checked by the actual restricted sequence
lowerer and finite proof/reference consumers for
[the typed pop/replace design](../../../docs/owned-sequence-pop-replace-design.md).
They use the two-arm immediate match on vec_try_pop / vec_try_replace:
Some binds the complete old typed value only on that edge. None has no
payload, preserves identity, type, capacity and initialized prefix, and
consumes no reserve response. The .rb.txt suffix intentionally keeps them
out of ordinary pure/executable example sweeps. No stored Option, default
payload, general enum/resource wrapper, new executable primitive, host or
native behavior is implied.

All three examples are closed verified functions with effects [Alloc],
explicit primitive calls, typed copied locals, normal finite result
contracts and explicit owner drops. The only reserve request in each is
a genuine growth from capacity zero. The out-of-contract return literals
make an incorrect Some/None/status branch fail the finite proof;
they are not permitted fallbacks.

| Proof-only source | Exact ordinary outcomes and data |
| --- | --- |
| [scalar_update.rb.txt](scalar_update.rb.txt) | Reserve denied returns -1. If available, initialize i16 min/max, refuse full push, replace the last item with -5 and retain the actual old max. Refuse replacement at length, in spare storage and at maximum u64; pop -5, push the copied old max using reclaimed capacity, then pop exact max/min and reach None. Return 32767 after retiring the owner. |
| [record_update.rb.txt](record_update.rb.txt) | Reserve denied returns the zero-valued Sample literal. If available, replace a complete four-leaf Sample<i16,const 2> at full length, keep its Some old copy, refuse maximum index, pop the replaced record, refuse replacing an empty reserved slot, reinsert the copied old record into the same capacity and return it through Some. The expected returned record is Sample(7,-32768,[1,255]), not the replacement Sample(9,32767,[255,0]). |
| [zero_width_update.rb.txt](zero_width_update.rb.txt) | Both reserve choices return true after cleanup. For available growth, empty replacement is None; insertion creates one initialized [u8;0] element. Replacement yields Some of that exact typed empty value; pop and reinsert it, pop Some again, then None. A zero-leaf value is a real initialized element, never an absent payload. |

The scalar example binds a returned ordinary value into an explicitly
initialized mutable copy; the Some arm assigns it, and an unexpected None
arm drops the owner and returns a forbidden sentinel. Record and empty-array
examples demonstrate nested immediate matches and local copying in the Some
scope. All old-value transfers are full typed copies, never a loan or
second owner. Capacity is the bounded model's conceptual element count;
none of these results asserts heap allocation or physical memory behavior.

## Independent finite data expectations

[pop_replace_oracle.py](pop_replace_oracle.py) adds exact ordinary pop and
replace transitions to the earlier pure
[typed-sequence model](../owned-sequence-examples/oracle.py). It enumerates
both reserve responses for each of the three sources (six complete
schedules and 57 owner/result steps), checks the exact
finite returned sets, every initialized logical prefix, capacity and
identity on both Some and None edges, and retirement without further
reserve consumption. The checked-in [reference.trace](reference.trace)
records the independent complete owner/result frames. The actual lowered
graph and reference model match every frame, including all 25 pop/replace
events: ten Some typed old values and fifteen unchanged None outcomes.
Its format extends
the earlier [teaching trace](../owned-sequence-examples/README.md):

- E|pop|owner|-|some(typed-value) or none|live-owner-snapshots
- E|replace|owner|index,typed-new-value|some(typed-old-value) or none|live-owner-snapshots

These are tagged optional observations, not a zero sentinel. For example
some(a()) is a successful selection of one complete [u8;0] value; none is
a failed request with no payload. Event frames include all live owner
snapshots after the transition, and the previous event provides the
pre-transition state. Reserve response counts are exact.

Regenerate/check the trace with the guarded ordinary Python environment:

~~~sh
python3 rable/tests/spec/owned-sequence-pop-replace/pop_replace_oracle.py \
    rable/tests/spec/owned-sequence-pop-replace/reference.trace --check
~~~

Run the active proof-only integration test from rable/:

~~~sh
cargo test --locked -p rable-logic --test owned_sequence_teaching
~~~

The Rust test verifies all three source contracts, enumerates the independent
reference demand trees and compares each complete exact growth/result
observation to the proof relation and the checked-in Python trace. The
ordinary workspace test includes this case alongside the earlier sequence
teaching fixtures. This is finite proof and abstract reference evidence,
not native artifact compilation, runtime behavior or a proof of the whole
compiler.