# Independent checked range-loop model

`../src/formal/lean/CheckedRangeLoopModel.lean` checks 36 original theorems under
Lean 4.19.0 (official Linux release, commit `6caaee842e94`).
It models a sequential state and mathematical natural counters for explicit
`for i:u64 in lo..hi` loops. The two endpoint state functions are each
evaluated once, left before right; the lower value is retained even when
the right expression changes state. The ordered header distinguishes
reversed ranges (bypass the header), equal endpoints (establish invariant
but no body), and nonempty ordered ranges (establish invariant and enter).

The enumerated list contains exactly the indices `lo <= i < hi`, ordered
strictly increasingly, with exact length `hi-lo` (natural subtraction).
A continuing body can advance the induction variable once: if
`i < hi <= u64::MAX`, then `i+1 <= u64::MAX`, its range bounds remain
valid, and the positive measure `hi-i` decreases by exactly one. Equal
maximum endpoints do not increment the counter; the interval
`MAX-1..MAX` has exactly one element.

The finite operational model returns an exact trace prefix of this list,
never more steps than its candidate indices. On normal completion the
trace is exactly the list and the counter reaches the upper endpoint.
An early return stops immediately, returns the current index/value, and
has no synthesized increment afterward. Independent exact count and
find-result theorems illustrate ordinary total algorithms. A Hoare-style
invariant theorem assumes the invariant at ordered entry and preservation
on every continuing transition, plus a result condition on returning
transitions. It proves the normal result satisfies the final invariant,
or the early result satisfies its own condition. A separate frame
theorem shows that a projection unchanged by each continuing transition
is unchanged on normal completion.

Lexical environment lemmas model a new immutable range binder lookup
without altering its parent. Endpoints of a nested same-name iteration
see the prior scope before introducing their own binder. Neither these
lemmas nor the frame theorem prove the implementation's borrow analysis:
they articulate the relevant separate premises.

This is an independent mathematical model, not verification of the Rust
MIR lowerer, all effects or ownership semantics, SMT solver, Cranelift,
or decoded machine implementation. The natural iteration measure is an
algorithmic bound, not a real-time instruction-cycle WCET or a guarantee
that an enormous interval finishes under a fixed execution fuel budget.

Run:

~~~sh
LEAN=/path/to/lean-4.19.0/bin/lean bash ../src/formal/lean/check-checked-range-loops.sh --lean-only
cargo build --locked -p rable-cli
LEAN=/path/to/lean-4.19.0/bin/lean bash ../src/formal/lean/check-checked-range-loops.sh
~~~

Both stages pass on shared stage36 integration `4497e17`. All 17 source
fixture files parse, the Lean runner requires every one of the 36 axiom
reports and permits only standard Lean axioms or none, and five positive
programs verify and agree among native ELF, decoded ELF and MIR:
verified prefix fill and unchanged suffix (42); ordered/reversed/equal
effectful endpoints with exact left-to-right pre/postconditions (42);
upper u64 boundary and early return (full bits `0xfffffffffffffffe`,
Linux exit 254); nested same-name binders with an imported constant
and an unchanged outer frame (42); reversed range bypassing an
otherwise false user invariant and unreachable indexed write (42).

Eleven negatives reject equal and ordered false entry invariants, an
insufficient inductive invariant, an out-of-bounds index, induction
variable mutation or mutable loan, an active shared owner loan, signed
endpoints/counter, escaped binder and an endpoint's failed precondition.
The insufficient invariant produces **unknown** with an unvalidated
inductive countermodel, not a claimed concrete counterexample; this
still denies admission. The bad bounds case is concretely refuted with
`n=3`. Rejections are checked against the exact reason class in the runner.
