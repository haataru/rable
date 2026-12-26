# Independent checked range-loop model

`formal/lean/CheckedRangeLoopModel.lean` checks 43 original theorems under
Lean 4.19.0 (official Linux release, commit `6caaee842e94`).
It models sequential state and a natural-valued trace. An order-preserving
offset embeds every supported integer counter into that trace. The two endpoint state functions are each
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

For signed and unsigned counters, the specified lower bound `floor` is the
minimum representable value of the type. The natural offset of an endpoint
is `(value - floor).toNat`. Adding the floor back recovers its exact value:
a negative input is not clamped to zero. This embedding preserves the entry
guard above, half-open membership, and trace length. In particular, the
trace length is zero **exactly** when the endpoints are equal or reversed.
A continuing step below a representable endpoint increments within the
original integer type. Separately, its natural ranking function
`(upper - cursor).toNat` decreases by exactly one. For a signed domain
`[-m, m-1]` the maximum initial rank is `2*m-1`; for `i64` it is
`18446744073709551615`, which cannot be stored in an `i64`. It is not a
machine-width subtraction in the loop body.

The matching [source fixture](../examples/typed_ranges.rb) covers all eight
counter types, including crossing zero, and exercises the first two iterations
of the widest signed range with `continue` and `break`. The separate
[native regression](../tests/integration/check-typed-ranges.sh) checks a
widened count on all 65,536 pairs of signed-byte endpoints. The arguments in
Lean apply at any representable bounds and do not depend on either test;
neither the model nor those examples prove the compiler implements this
embedding for every program.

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
LEAN=/path/to/lean-4.19.0/bin/lean bash formal/lean/check-checked-range-loops.sh --lean-only
cargo build --locked -p rable-cli
LEAN=/path/to/lean-4.19.0/bin/lean bash formal/lean/check-checked-range-loops.sh
~~~

The Lean-only runner requires all 43 axiom reports and permits only standard
Lean axioms or none. The full runner also compares five positive source
programs among native ELF, decoded ELF and MIR:
verified prefix fill and unchanged suffix (42); ordered/reversed/equal
effectful endpoints with exact left-to-right pre/postconditions (42);
upper u64 boundary and early return (full bits `0xfffffffffffffffe`,
Linux exit 254); nested same-name binders with an imported constant
and an unchanged outer frame (42); reversed range bypassing an
otherwise false user invariant and unreachable indexed write (42).

Eleven negatives reject equal and ordered false entry invariants, an
insufficient inductive invariant, an out-of-bounds index, induction
variable mutation or mutable loan, an active shared owner loan, an `i64`
endpoint on a `u64` counter, a non-integer counter, an escaped binder and
an endpoint's failed precondition.
The insufficient invariant produces **unknown** with an unvalidated
inductive countermodel, not a claimed concrete counterexample; this
still denies admission. The bad bounds case is concretely refuted with
`n=3`. Rejections are checked against the exact reason class in the runner.
