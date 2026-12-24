# Independent structured loop-control model

`../src/formal/lean/StructuredLoopControlModel.lean` checks 35 original theorems
under Lean 4.19.0 (official Linux release, commit `6caaee842e94`).
It models abstract structured targets, lexical scopes and sequential
control transitions, not Rust CFG construction or machine instructions.

Loop contexts are a stack. An unlabeled break targets the nearest loop's
exit; continue targets a range loop's checked successor step or a while
loop's header. Exiting the inner context restores the outer target; no
target exists outside a loop. The loan-scope abstraction retains the
enclosing prefix of lexical loans on abrupt control and drops body/nested
loans. Actual ownership analysis is a separate compiler responsibility.

A body action either falls through, continues with updated state, breaks
with updated state, or returns a function value. Sequencing evaluates
remaining statements only on fallthrough. Range fallthrough and continue
share exactly one successor step; break and return perform no successor.
The number of successor operations is bounded by the range length, and
the observed cursor equals its initial value plus precisely that count.
Normal completion makes every successor; a break's actual cursor
remains below the captured upper endpoint. Each continuing increment
under the guard fits u64 and strictly decreases the range measure.

The abstract proof rule requires the user invariant at entry and
preserves it on **both** continuing backedges, but checks a distinct
actual-state postcondition on break, and a result condition on return.
The while rule also requires every fallthrough/continue to decrease
a natural measure strictly; sufficient mathematical fuel rules out
exhaustion. A concrete proof illustrates a valid break whose updated
state violates the loop invariant and whose guard would still be true.
This distinction prevents silently assuming a false guard or preserved
invariant on abrupt exit. An inner break is consumed by that inner loop,
resuming the outer body; function return propagates and skips outer
suffix statements.

Scope prefixes, invariant obligations and measures here are abstract
model premises. The independent proofs are not proof of the compiler,
borrow implementation, SMT translator, Cranelift or native decoder.
A decreasing natural measure is an algorithmic termination argument,
not a real-time instruction-cycle WCET.

Run:

~~~sh
LEAN=/path/to/lean-4.19.0/bin/lean bash ../src/formal/lean/check-structured-loop-control.sh --lean-only
cargo build --locked -p rable-cli
LEAN=/path/to/lean-4.19.0/bin/lean bash ../src/formal/lean/check-structured-loop-control.sh
~~~

Both stages pass on shared integration `c5e769d`, requiring all 35
Lean theorem axiom reports and admitting only standard Lean axioms or
none. Fifteen source fixtures parse; the labelled-break fixture is
deliberately malformed and fails syntax. Five actual verified programs
match native ELF, decoded ELF and MIR: actual break state (42), precise
while continue (42), mutable range-slice loan cleanup across continue
and break (42), nested match controlling nearest loop (42), and
maximum-u64 continue/break with nested function return (full bits
`0xfffffffffffffffe`, exit 254).

Eleven negatives reject outside-loop break/continue, unsupported
labelled break, unreachable suffix, a nondecreasing continue, failed
invariant preservation through continue, false guard/invariant-based
break postconditions, preserved enclosing exclusive loan, escaped
body loan and false early-return postcondition. Nondecreasing and
insufficient-invariant cases are **unknown** under the current
counterexample replay boundary; they deny admission without claiming
a concrete refutation. All other failures report their precise
syntax, MIR or verified obligation reason.
