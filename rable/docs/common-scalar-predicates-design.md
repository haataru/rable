# Common exact scalar predicates for ordinary values

Status: design proposal from the nested const-record checkpoint. The
[shared copy-field selection](common-copy-field-selection-design.md)
now gives finite sequence programs access to their initialized record
fields. A natural next ordinary expression is a scalar predicate over
those values. This should reuse the existing ordinary expression typing
and exact mathematical comparison rule, not introduce another scalar
type ladder or a general expression execution adapter.

## Current ordinary semantics that must not change

The ordinary source Builder already determines the operand type for a
comparison from `hint(left)`, then `hint(right)`, then the default i64.
The expected bool result does not force the operand to be bool. Typed
constant values and initialized local/field values supply exact hints;
a numerical literal, including a signed literal written with unary minus,
is context-sensitive. Both operands are lowered at that *same* exact
type, with no silent widening or signed/unsigned conversion. The
fixed-width integer predicate is `Ty::is_integer`, backed by the common
`Ty::integer_bounds`. Equality accepts bool and integers; ordered
comparison accepts integers only. Existing pure scalar enum/sum equality
and proof-only structural value equality are separate cases that must
remain unchanged.

In runtime mode ordinary MIR snapshots the left by-value operand before
evaluating the right. Comparisons are eager in that order; logical
`!` requires bool. Runtime `&&` and `||` already lower to explicit
short-circuit CFG branches in `lower::expr::short_circuit`. Specification
logic remains separately encoded, and specification integer intermediates
in `rable-semantics::machine` are mathematical BigInt values, potentially
outside the annotation's finite bounds. Do not change this to a fixed-width
comparison by converting all proof terms to machine words. Existing pure
runtime arithmetic/overflow, coercion restrictions, evaluation/capture
order, short-circuit behavior, enum/sum equality and symbolic SMT remain
unchanged.

The sequence SourceBuilder already admits initialized local/literal
operands and exact single direct copy-record field projection, but it does
not lower comparisons or bool negation; current conditions must be
explicit bool operands. The sequence graph, `Value`, `Ty` and shape
table already represent the required initialized scalar values with
exact signedness and widths. The sequence proof replays all finite ordinary
outcomes; it does not prove arbitrary symbolic contracts. The reference
implements the same exact language independently.

## One small common rule

Add a small shared MIR scalar-predicate module, not a new type system.
Reuse `Ty`, `BinOp`, `UnOp`. Expose the common exact typing rule for
the six comparison operators and boolean negation, e.g.:

~~~text
check_scalar_compare(op: BinOp, left: &Ty, right: &Ty, result: &Ty)
    -> Result<(), ScalarPredicateIssue>
check_scalar_not(operand: &Ty, result: &Ty)
    -> Result<(), ScalarPredicateIssue>
~~~

The only accepted binary operator/type rows are:

| Operator | Left and right | Result |
| --- | --- | --- |
| Eq, Ne | identical fixed-width integer type or Bool | Bool |
| Lt, Le, Gt, Ge | identical fixed-width integer type | Bool |
| Not (unary) | Bool | Bool |

Every other combination is rejected by this **scalar** rule, not
coerced, converted to a common wider type, or interpreted as false.
Signed and unsigned types of equal bit width are different types. Bool
is neither u8 nor a comparable integer. Preserve other existing ordinary
MIR rules through their own paths. The shared rule admits no arithmetic,
bitwise operation, cast, aggregate/owner/reference comparison, enum or sum,
quantifier, call, or short-circuit expression. In the first step keep
the finite source's `&&` and `||` rejected rather than lowering them
as eager comparisons.

A corresponding checked concrete evaluation function takes exact
scalar data and its existing declared `Ty` (e.g. bool or i128
mathematical integer as a temporary data carrier, not a new language
type). It validates both tags, declared type, operator, result type
and representability through existing `Ty::integer_bounds`; then
evaluates the mathematical order/equality or logical not. Every
ordinary fixed-width integer, including u64::MAX, fits i128 without
overflow or modulo arithmetic. Correct signed order uses negative
i128 values for negative signed integers and nonnegative values for
unsigned integers. No reinterpretation of a signed pattern as unsigned.
Reject malformed data or out-of-range values before comparison;
a successful evaluation is an exact bool.

Reuse this finite checked rule for ordinary **machine-mode scalar**
comparison and finite proof transitions. The ordinary machine model
already checks fixed-width representation; an adapter may extract a
finite i128 only under this existing condition. Leave its
specification-mode BigInt comparison (including out-of-representation
intermediates) and non-scalar modes untouched. The ordinary source
lowerer uses the shared scalar typing rule only for the already
accepted scalar predicate case; it retains the existing hint,
snapshot and MIR construction paths. The symbolic prover continues
to interpret its existing mathematical comparisons and boolean logic,
not call a concrete evaluator on symbolic values. No existing MIR
expression or artifact format changes.

For differential independence, the finite reference computes predicate
truth by its own exact typed value comparison (e.g. the corresponding
Rust signed/unsigned scalar variants), after checking the same public
type-domain rules and shapes. It must not depend on the proof engine's
transition/evaluator implementation. Comparing both profiles against
independently expected boundary cases checks the shared rule itself,
not just a duplicated result.

## Staged finite sequence operations and ordinary syntax

Add narrowly typed copy operations to the existing sequence graph:

~~~text
Compare { dest: LocalId, op: BinOp, left: Operand, right: Operand }
Not { dest: LocalId, operand: Operand }
~~~

Compare may only use the six specified operators. The structural checker
checks both operands' exact initialized copy shape IDs, the type-domain
rule, and bool destination (fresh immutable or assignable mutable).
Not analogously checks bool input/output. As for Project/Copy, malformed
dead sites are checked; a reachable transfer reads all operands before
writing destination and checks definite initialization. The operations
are effect-free, preserve all owner identities and contents, and consume
no allocation response. Do not reuse existing resource-specific arithmetic
operators or introduce a generalized expression node whose other BinOp
variants acquire meaning by accident.

Lower only exact scalar source predicates, through existing sequence
SourceBuilder's common `operand` path. Before elaboration, get lookup-only
type hints from the permitted direct initialized copy locals/fields,
typed constants, bool literals, and nested comparisons/not (bool).
Unsigned/signed numeric literals are unhinted except typed constants,
matching ordinary source; choose left hint then right hint then i64.
A small shared helper for selecting the default comparison operand type
may be used by both lowerers without changing ordinary hints.
Apply the common type rule, lower left operand then right operand at
the chosen type, materialize a fresh bool temporary, and return its
Operand::Local value. Reads and projection operands are captured at
their source position; no RHS call or mutation of the LHS is introduced.
For Not, lower exactly one bool operand. Existing ordinary source
type resolution and scalar literal checks (including signed minima and
exact typed constants) still apply. Owner values, stored references,
nested arbitrary calls, arithmetic and casts remain outside this
initial comparison fragment.

This supports explicit bool local declarations/assignments, direct
predicate conditions, bool copy-call actuals, bool returns and bool
copy values in existing collection operations through their normal
operand paths. Return contracts remain the current finite allowed
literal/parameter relations; owner return capacity/prefix contract
grammar is unchanged. No general predicate in ghost source contracts
is admitted by this runtime pure operand rule.

Proposed source example after the proof/reference/source layers:

~~~rb
struct Sample { tick:u64, reading:i16, active:bool }
#[verified]
fn main() -> bool effects [Alloc]
ensures { result == true || result == false }
{
    let mut buffer:Vec<Sample> = vec_empty::<Sample>();
    let ready:bool = vec_try_reserve(&mut buffer,1);
    if ready {
        let added:bool = vec_try_push(&mut buffer,new Sample{tick:7,reading:-3,active:true});
        match vec_try_pop(&mut buffer) {
            Option::<Sample>::Some(previous) => {
                let negative:bool = previous.reading < 0;
                if !previous.active {
                    vec_drop(buffer);
                    return false;
                } else {}
                vec_drop(buffer);
                return negative;
            },
            Option::<Sample>::None => {
                vec_drop(buffer);
                return false;
            },
        }
    } else {
        vec_drop(buffer);
        return false;
    }
}
~~~

This is a finite closed check, with false and true outcomes depending
on actual modeled growth response and ordinary control flow. It is
not a theorem that every input is negative, nor a new executable route.
The collection operations and cleanup remain explicit.

Keep `&&` and `||` for a later explicit finite acyclic CFG slice:
the left operand selects whether the right is lowered on a reachable
runtime path, result is joined from two initialized bool assignments,
and no unsupported RHS observation can occur on a skipped path.
Do not introduce a Boolean binary op evaluating both sides eagerly
under the name of short-circuit syntax. In the present slice both
comparison operands must be definite initialized on every reachable
path. This distinction preserves the existing ordinary lazy semantics
without enlarging finite source admission.

## Acceptance and integration

1. Shared exact scalar-domain/type rule and concrete checked evaluator;
   ordinary source/machine scalar paths adopt it without changing MIR
   representation, evaluation order, specification or non-scalar behavior.
2. Typed sequence operations and structural checks, staged explicit
   proof/reference rejection of new nodes even in dead sites until each
   transition is implemented.
3. Independent finite proof and reference transitions (charge both
   materialized operands and bool result against existing global
   work/fuel; exact observations at operation site, no growth/owner change).
   Enable the narrow common source operand route only after both agree.

Test all eight fixed integer widths at min/max/zero and adjacent values;
same math value with distinct signedness or width must reject as mixed
typed operands. Test all six operators including equal/unequal bool,
signed minima, u64::MAX ordering, bool not and double negation, a hint
from the right typed field/literal peer and default i64 for two numeric
literals. Negative raw/source cases: bool ordering, not-int/owner,
mixed exact types, literal out of range, result nonbool, unsupported
arithmetic/operator tag, unknown/uninitialized local, unavailable
conditional payload, wrong mutable/immutable producer, and malformed
dead node. Test existing ordinary lazy conditions and snapshot ordering
unchanged (not finite eager and/or); check ordinary spec comparison on
mathematical intermediates above a fixed-width bound stays as before.
Cross-check actual source predicates in ordinary pure reference and
closed sequence proof/reference over all finite schedules, plus an
independent expected truth table for boundaries. Keep the existing
failed-growth/owner cleanup paths unchanged. No new native, host,
memory/physical or executable admission claims are involved.
