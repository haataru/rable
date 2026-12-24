# Explicit lexical lifetime scopes for fixed-value programs

Status: implemented for the ordinary pure fixed-value source profile. This is a narrow usability
extension of existing pure-language loans, not a new lifetime calculus
or a claim about dynamic owned resources.

## Current lifetime inventory

The pure lowerer already maintains nested lexical binding maps. Function
bodies, conditional arms, loop bodies and match arms each introduce
lexical scope; the range induction variable and match payloads have
special bindings within their respective body scopes. A declaration
always initializes its typed local. Fixed scalar/aggregate values are
copied or materialized according to their existing value semantics;
they do not require a resource-consuming destructor at scope exit.

The existing reference forms have different lifetime responsibilities:

| Form | Authority and extent |
| --- | --- |
| Local whole-value loan `let r = &x` / `&mut x` | Immutable lexical loan binding to a preexisting whole owned local. Shared loans may coexist; an exclusive loan conflicts with every same-root loan. Direct reads conflict with an exclusive loan and direct writes conflict with either. |
| Local array view `let s = &a[lo..hi]` / `&mut a[lo..hi]` | Same whole-array origin reservation, even when empty. Immutable captured coordinates, checked against the backing extent. Lexical binding expires with its scope, not at its last use. |
| Ordinary internal fixed-array, scalar or dynamic-slice reference formal | Immutable parameter binding, capability visible to the callee only for the call. Scalar references normalize to bounded singleton cells; admitted shared/exclusive views preserve exact referent rules. |
| Admitted record reference specializations | Existing snapshot/shared or dedicated exclusive copy-in/out rules, not a general stored borrow. Preserve all present type/shape restrictions. |
| Immediate child of an incoming dynamic slice parameter | Exact same-mode shared/exclusive subview at a direct internal call. Captured relative endpoints; exclusive child suspends the whole parent through the call and restores the original geometry. No stored child or escaping reference. |

The ordinary pure lowerer deliberately rejects first-class reference
values, mutable reference bindings, reference returns and most projected
or computed lexical borrows. Local loans are source-level aliases, not
descriptor-valued runtime slots. `direct_access` checks all active
lexical scope maps, including hidden names, and call arguments have a
separate transient reservation discipline. A name shadowed in an inner
scope is not a dropped loan: it becomes available again afterwards.

A practical gap is that there is no standalone lexical block statement.
Users can currently shorten a borrow only by entering a conditional,
loop or other unrelated control construct. For a systems-language
example, a bounded collection often needs one scoped exclusive update,
then a direct read or a shared inspection of that same initialized
object. A synthetic `if true` solely for ending the first loan communicates
the wrong control-flow intent.

## Proposed single extension

Introduce a standalone statement-only scope:

~~~rb
#[verified] #[total]
fn replace_two() -> u8
ensures { result == 12 }
{
    let mut a: [u8; 3] = [1, 2, 3];
    {
        let v = &mut a[0..2];
        v[0] = 4;
        v[1] = 8;
    }
    return a[0] + a[1];
}
~~~

This illustrates the supported syntax and is covered by the pure proof regression.
Braces enter a new lexical scope containing ordinary statements and exit
it on normal fallthrough or control transfer. They are not an expression,
do not evaluate to a tail value, and cannot introduce a result reference.
Each statement uses its usual explicit semicolon; the block as a whole
needs no semicolon. Function signatures, requires/ensures, loop
invariants, decreases, aggregate literals and match arms retain their
existing grammar. No expression block, implicit return, explicit
lifetime annotation, reference rebinding, implicit subview, temporary
address or last-use analysis is bundled here.

Use lexical intervals, not a dynamic allocation or new effect:

* A local declaration is visible only after its initializer resolves
  in the existing environment. An inner declaration may shadow an
  outer name, but cannot end the outer loan or change its identity.
  Same-scope duplicates remain rejected.
* A loan created in the block reserves its existing origin from
  declaration until that exact block's exit. Any active outer loans
  and enclosing call reservations still participate in conflict
  checks. Multiple inner loans of a shared origin follow the current
  same-origin rules; retain the conservative whole-origin conflict
  rule for exclusive loans, including empty/disjoint-looking views.
* On normal fallthrough, remove only that block's bindings. An outer
  owner is now available if no surviving outer loan/reservation
  conflicts with it; mutations performed through the ended loan remain
  in the same outer value. There is no backing copy or rollback.
* On return, break or continue, leave each exited source scope. A
  nested block is not a loop target. Break/continue still address
  the innermost enclosing loop exactly as before. No lexical loan
  can persist beyond its scope or be stored in an outer variable or
  returned. The existing ordinary return/result materialization
  occurs before lexical scope exit. Since values are fixed and
  references are nonescaping, scope exit is not a runtime destructor.
* A block-local owned fixed value may be copied out through an
  ordinary admitted value assignment or return; escaping its
  reference remains rejected. Lowered MIR locals remain unique
  function-level IDs, even when the source name goes out of scope.
  Do not reuse retired compile-time local IDs for later declarations.

For example, the following shadowing deliberately does **not** release
the original loan:

~~~rb
let r = &mut x;
{
    let r: u64 = 0;
    // x is still reserved by the hidden outer r.
    // A direct access to x here remains invalid.
}
*r = 5;
~~~

No change to the pure function effect set or ABI; existing verified
checks own the arithmetic, memory and loop obligations. Scope blocks
must not become a backdoor into another specialized resource profile.

## Lowering and proof boundary

1. Add an exact `StmtKind::Block(Vec<Stmt>)` AST variant with the span of
   its braces, parsed as an ordinary statement only at a leading
   standalone opening brace. Reuse the parser's bounded nesting
   machinery. A missing closing brace or nonstatement tail remains a
   diagnostic, not skipped syntax.
2. Resolve names in a new lexical map for the body, using the existing
   pure `Builder::body` scope push/pop around statements. This same path
   already handles conditional bodies and ordinary loops. Keep
   unreachability diagnostics after unconditional control transfer;
   empty blocks are valid no-ops.
3. Update all recursive AST traversals, notably module resolution and
   generic/const monomorphization, to recurse into the body in its own
   semantic scope. Include nested name shadowing, generic calls and
   const expressions. Do not copy the body untouched if its expressions
   require specialization. Other restricted-source profiles must
   explicitly reject the new block form until they have their own
   ownership/effect semantics; never silently erase unsupported bodies.
4. Emit the actual body's typed operations in order, not a fake
   conditional or an extra invariant. No new MIR expression,
   reference descriptor, runtime op, artifact version or control edge
   is needed merely for a lexical scope. Existing body lowering
   emits the real control edges if the body contains control transfer.
   Preserve exact unique local IDs, bound-check snapshots, arithmetic
   checks and mutation sets; a block must not hide an outer-value
   mutation from a surrounding loop invariant.
5. The lexical name/loan scope restriction remains enforced at source
   lowering, just as for current conditional scopes. Raw typed MIR
   has the existing reference/operation admission checks; this proposal
   does not introduce raw MIR lifetime markers or prove
   source-to-MIR correspondence for all source programs. No new
   reference escape or ownership authority is inferred from the
   absence of a runtime scope instruction.

The independent reference interpreter should observe the same
typed instructions and values it already supports; a lexical block
adds no operational effect by itself. Existing proof machinery must
establish bounds and assertions on the resulting graph, including
loop havoc and control transfers. Source acceptance tests must
independently check the loan/name rules; a successful MIR proof
alone is not evidence that a forbidden source loan was rejected.

## Staged test matrix

| Case | Expected result |
| --- | --- |
| Mutate through short lexical whole-local loan, then read/write owner | Accepted, exact outer state preserved |
| Exclusive array slice ends, subsequent overlapping shared borrow | Accepted after scope only, exact initialized bounds |
| Direct owner access before loan scope ends | Diagnostic under existing whole-origin rules |
| Nested shadow of active outer loan | Hidden loan remains active; outer reference available after inner exit |
| Block-local shadow of ordinary value | Distinct local identity; outer value unchanged unless explicitly assigned |
| Same-scope duplicate name / invalid out-of-scope use | Diagnostic, even when names look identical |
| Copy ordinary block-local value into an outer binding | Allowed by existing value-copy semantics; reference escape not allowed |
| Empty block and nested blocks with scalar or const generic specialization | Accepted; same operations and values as equivalent unscoped pure statements when no name/loan conflict |
| Nested block return, break, continue, and unreachable statement after transfer | Correct existing target/cleanup; no extra target or fake return |
| Block updates outer value in a loop | Existing invariant obligations include mutation; false invariant fails |
| Ordinary parse/format/module resolver with nested blocks | Bound spans and exact body order; reject malformed delimiters and misplaced tails |
| Specialized non-pure routes receiving a block | Reject rather than bypass existing effects/cleanup checks |

After this small extension, separately evaluate a projected local
array/record loan or carefully specified lexical reborrow. Such features
need exact root/place paths, subview lifetime and independent frame
conditions. A future non-lexical last-use scheme requires explicit
liveness/control-flow treatment and should not be inferred simply
because standalone lexical scopes are now possible. The present
proposal covers only scope delimitation for the fixed-value language.
