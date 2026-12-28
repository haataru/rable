# Private fixed Copy O0 actual validation

Scope: exact proof-bound, parameterless, total, single-function acyclic
ordinary MIR; scalar return and closed Copy records/fixed arrays only. No
aggregate calls, dynamic indices, pointers, heap, loop combination, public
route, host execution, or inferred unbounded correctness. Copy emission
71809b83 is a candidate, not an accepted executable.

## Independent source catalog

Never read the emitter's planning actions to construct expected source
values. Enumerate live stored assignment / branch / return sites directly
from the retained original MIR and exact proof-dead blocks. Recompute
nominal shape from original types and canonical record/record-array layout,
not emitter frame regions. Canonical lane values are full u64: unsigned
zero extension, signed sign extension, Bool 0/1. Keep local IDs, every
field/element step, exact type and declared order, including empty
projection paths and zero-word nominal roots. Reject inconsistent totals,
duplicate/missing source sites, nonliteral projections, type mismatches,
or metadata outside exact source block offsets. Compare each copied
projection, literal, scalar fill, destination, constant Bounds check and
Len source root to original source syntax. Equal byte width is never a
nominal type witness.

Derive local bank extent (declared local order), maximum complete RHS
stage extent and scratch bounds. Banks are disjoint, fixed RBP-negative
word slots; alignment padding is not a lane. Independently validate
canonical check IDs and their exact proof status. Bounds checks on constant
projections are source-only zero-runtime guards: match exact constant and
array extent, no pointer/indexed code. Existing width guard checker remains
unchanged for existing routes; reuse its exact scalar machine guard
patterns in a separately bounded Copy witness for arithmetic checks only.
Do not pass constant Bounds as if they were runtime arithmetic guards.

## Independent chronological source oracle

Collect opt-in events inside the existing ordinary semantic execution, not
a parallel evaluator built from lowering actions. Record actual completed
RHS from original one-time evaluation, before and after each store, and
actual branch/return value. Keep source site identity and ordered source
block trace; normal execute and previous direct/loop tracers remain
unchanged. For each stage source event flatten original values and complete
live local banks as Option<canonical word> per lane (original uninitialized
state is not zero). Check projection writes preserve every untouched lane.
For zero-word roots, retain initialization/type/site identity separately
because physical bytes cannot prove distinctions of empty values. No
unbounded event growth; cap trace and existing fuel, any exhaustion is
inconclusive. Never repeat expression evaluation to generate the trace.

## Actual independent decoded machine observer

Parse the same original ELF bytes with the existing independent decoder.
Validate exact startup, envelope, prologue/frame/return and branches; source
edges must be original CFG edges with exact target and condition outcome,
not arbitrary reachable instructions. Retain source block ranges and
stage/fill/commit PCs. Nonempty regions must consist of complete decoded
instructions. Metadata may place several consecutive empty stages/fills at
one PC; consume them in source order without stepping and require empty
regions have no reads/writes. No metadata-supplied values are treated as
machine observations.

On the normal CPU, inspect actual instruction operands before every step:
all explicit memory references must be exact aligned 64-bit negative-RBP
slots in the active frame. No unexpected register indexed addresses,
padding, stack redzone, or local-owner writes outside a commit. Exact Copy
fill lane reads and stage stores use matching source region/lane offsets,
in declared order; Immediate fill has exact full canonical input + store;
scalar fill may read only initialized original operands and use bounded
scratch, with its source checked arithmetic guard and exactly one stage
lane store. Stage reads require writes during the current stage, not old
memory contents. A zero-word Copy emits no accesses. Fill completes the
entire stage before the first destination store, including self/sibling
overlap. For commit, match each actual staged load and exact destination
store, or only scalar stage load into RAX for branch/return. Reject extra
memory reads/writes even when final full return is unchanged. Check before,
stage end, commit end full lane snapshots against independently observed
source events. Every source event consumed once by the one actual run; no
substitution of snapshots from candidate metadata.

Tie final full return and normal exit byte to ordinary source semantic
result and independent old backend data-only baseline on fixed benign
fixtures. Baseline is not an authoritative Copy lane ABI; only source and
independent own-machine trace govern those lanes. Retain sealed artifact
source, immutable original emission and exact ELF. Re-emission may verify
binding but is not independent validation.

## Negative acceptance

Use independent source examples covering nested records, arrays of nominal
records, zero-length arrays (including projected empty sibling), identical
layout distinct nominal names, constants, signed canonical boundary,
branching, and overlap-safe self/projected assignment. Deliberately change
a dead-in-final-result copy lane, reorder two nonoverlapping local lanes,
read stale stage memory, write destination before whole stage, insert a
write to an untouched/padding slot, and wrong nominal projection metadata
with same width. Reject even if final return is identical. Also mutate
constant bounds/length identity and scalar guard, reject impossible source
site/body offset, extra or missing empty stage, and fuel exhaustion. No
physical launch or broader route in this gate.
