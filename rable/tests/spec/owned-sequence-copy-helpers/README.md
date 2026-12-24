# Copy-helper sequence teaching sources (proof-only)

These two sources are checked by the separate closed-module source
lowerer, finite proof and independent reference consumers for
[the copy-helper module design](../../../docs/owned-sequence-copy-helpers-design.md).
They use nonrecursive ordinary helper signatures, explicit fully initialized
copy actuals and results, immediate conditional sequence matches, and
function-local owners with explicit retirement. The contracts are literal
or captured-parameter alternatives and literal true for unit. No owner is
passed or returned by a helper; no lexical loan, native call ABI, host
allocation or new ordinary operator is assumed. The .rb.txt suffix keeps
these examples apart from the ordinary executable source sweeps.
## Two closed programs

[record_replay.rb.txt](record_replay.rb.txt) uses the concrete type
Sample<i16,const 2>, containing four initialized scalar leaves. The
save_sample helper creates its own Vec, reserves one conceptual element,
pushes the actual captured record, pops its exact old value, and drops
the owner. If growth is denied it drops and returns the explicit
zero-valued Sample literal. Its declared result is either the captured
parameter or that literal, not a new unrelated value.

The replay_sample helper invokes save_sample twice, the second time
assigning into the same mutable copy local supplied as its argument.
Thus the second actual must be captured before the result overwrites the
caller local. Each dynamic call creates a fresh activation and fresh
owner identity, despite the identical static allocation site. The replay
contract again allows only its original captured parameter or the
specified fallback. Main has a separate initialized Vec<u16> (or an
empty owner if its own growth is denied), retains that owner across
the nested helper calls, observes the original exact length, drops it
and returns the record result.

There are three genuine reserve choices: the suspended main owner's
growth, first save and second save. All eight schedules are feasible under
the abstract model. Only when both saves have available growth does
main return Sample(7,-32768,[1,255]); otherwise it returns
Sample(0,0,[0,0]). The first main reserve never changes this relation.
The two saves receive actual different captured arguments when the
first returns fallback; the model records both. In every case the
three created logical identities are separately retired, with peak two
live owners and peak call depth three including main.

[scalar_and_unit.rb.txt](scalar_and_unit.rb.txt) exercises a no-effect
echo_empty helper with a copy [u8;0] parameter and identical copy
result. A separate visit_empty helper calls it, creates its own
Vec<[u8;0]>, reserves one element, and on available growth observes
Some(empty array) before dropping. It returns unit with the permitted
literal true contract even if growth is denied. Unit has no result
payload; Some of the initialized zero-width array is distinct from None.
Main uses a direct unit-call statement, then calls the local scalar
save_scalar helper with the i16 minimum. On available growth that helper
returns the captured exact value; on denial it returns the explicit -1.
Main's exact finite result set is therefore -32768 and -1.

The two genuine reserve choices in scalar_and_unit make four independent
schedules. The first determines whether the unit helper sees an
initialized element; the second determines the ordinary final scalar.
The empty-array copy helper itself consumes no reserve response and
declares effects []. Both local collection identities are separately
retired; peak one live owner, peak call depth three.

## Exact independent finite schedules

[helper_oracle.py](helper_oracle.py) separately extends the earlier pure
typed-sequence model with explicit immutable argument captures and
function-local frame names. It evaluates all twelve schedules, verifies
every actual helper result against its captured argument or literal
relation, retains the complete suspended caller owner frame at every
boundary, and checks all exact initialized prefixes, identities and
retirements. The checked-in [reference.trace](reference.trace) records
228 abstract boundary/owner steps. The actual lowered modules and
independent reference demand trees match every one of these rows, and
the finite proof observations match exact ordered growth and helper
return tuples. The oracle checks not just finite
allowed root result sets but the exact response/result correlation.

Normalized format extends the previous teaching and pop/replace traces:

- S|case|ADchoices|typed-result|consumed|peak-owners|peak-cells|retired-ids|peak-depth
- E|activation.function|operation|owner|detail|result|live-owner-snapshots
- X ends one schedule.

Activations begin at zero for main, then increase on each actual entry.
Owner names are qualified by activation.function.local. Opaque logical
identities use creation order starting at one. Enter and Return details
are callerActivation.function:[typedArg;typedArg], with -:[] for main.
The Return row records the actual typed result (or unit). All live
snapshots include current and suspended owner frames, sorted by qualified
name. Pure local copies and redundant call/resume bookkeeping are omitted
from this projected trace, but captured actuals and actual returns are
explicit.

Regenerate/check the independent trace:

~~~sh
python3 rable/tests/spec/owned-sequence-copy-helpers/helper_oracle.py \
    rable/tests/spec/owned-sequence-copy-helpers/reference.trace --check
~~~

Run the active module proof/reference teaching tests from rable/:

~~~sh
cargo test --locked -p rable-logic --test owned_sequence_module_proof
~~~

The Rust tests check both original modules, exact closed root result sets
and all twelve reachable schedules with independently captured entry and
returned values. Three ordinary negative sources omit a required
effect, supply the wrong exact scalar argument type or omit a helper's
explicit drop on a denial branch; each refuses typed module lowering.
A fourth changes only save_sample to require its captured parameter as
the sole allowed return, excluding the legitimate fallback. The actual
reachable denial refutes the helper even though unchanged main allows the
fallback; independent replay stops at the same helper return with the
captured argument and mismatching result. The suspended caller owner is
still live and unchanged at that refusal.

Do not treat this as proof of universal helper contracts: the finite
verifier checks all *reachable* calls from this main and their actual
captured parameters, not arbitrary callers or a reusable symbolic
summary. No executable Rable artifact, native comparison, or host
execution is provided by this test. It participates in ordinary Rust
workspace testing through the distinct module proof interface.