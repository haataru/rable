# Common exact copy-value field selection

Status: implemented for direct initialized copy record field reads in both
explicit finite proof-only sequence source routes (`verify-sequence` and
`verify-sequence-module`), with exact proof and independent reference
transitions. No executable admission follows. The remaining discussion
records the scope and rationale of this implementation.
The bounded sequence module and the ordinary pure MIR have deliberately
different dynamic semantics and admission gates. They should not develop
different source-level definitions of a fully initialized copy value.
We should merge small exact elaboration rules, not force a new common
interpreter, weaken either checker, or treat a finite closed-module
proof as a general theorem.

## Inventory

The shared foundation is already substantial:

* `lower::mono` specializes concrete nominal record definitions, type
  and const arguments once; all routes use the same `Ty` and
  `resolve_nominal_catalog` instead of comparing byte-size-equivalent types.
  `records::closed_owned_value_type` already resolves the intersection
  (scalars, concrete records, bounded scalar/record arrays). The
  sequence route additionally checks `owned_sequence::shape` and
  `validate_value`; its logical capacity/cost and finite work bounds
  are intentional extra restrictions, not a second source type system.
* `records::record_initializers` already checks all named fields and
  returns declaration indices in evaluation order to both the ordinary
  Builder and the closed sequence literal walker. Preserve that order.
  Ordinary MIR captures each runtime value before the next expression
  can cause an effect; the literal-only sequence path requires a whole
  closed initialized value. Do not equate these evaluators or remove
  runtime snapshot operations to make the lowerers look similar.
* Lexical resolution is similar but state is not. Both pure Builder
  and SourceBuilder search nested scope maps inward to outward and reject
  duplicates in the current scope. Pure bindings can be values,
  loans/slices and forwarded references; sequence bindings are typed
  copy/owner identities with explicit consumption. Pure scope exit
  releases lexical loans; sequence scope exit checks remaining owners,
  joins require exact ownership maps and intersect copy initialization.
  A future generic name-map helper could share lookup/insertion only.
  It cannot replace either flow checker or invent a common destructor.
* Ordinary MIR expressions support field access, array expressions,
  arithmetic, matching, borrow-aware calls and proof-only structural
  equality. Sequence expressions still admit only a complete literal
  or a direct initialized copy local as an ordinary value operand,
  plus the typed sequence/call operations. Both returns use exact
  declared type, but ordinary MIR has its own effect/check semantics
  and possible unit fallthrough; sequence returns require explicit
  cleanup and complete declared finite result relations.

The principal gap for ordinary collection code is the ability to
consume an initialized record loaded from a sequence. It is not useful
to store a record if the language can only copy or return the entire
record afterward.

## Shared field resolution plus exact projection

Concrete field selection is already resolved three times in ordinary
MIR: `lower/expr.rs::hint`, `lower/records.rs::project` and the
field-assignment path in `lower/stmt.rs`, in addition to
`record_initializers`. Extract one common, data-only resolver, e.g.:

~~~rust
fn record_field(ty: &Ty, name: &str) -> Option<(usize, &Ty)>
~~~

Its only inputs are the **exact resolved nominal type** and field name;
it returns the declaration-order index and exact field type, never a
physical offset, structural name guess, coerced subtype or partial
value. Preserve the existing caller-specific diagnostic spans and
messages using thin wrappers. Reuse it for named initializers, ordinary
read/write and hint. The ordinary pure lowering still performs the
same direct-access/borrow checks, runtime materializations and
snapshot ordering; for a missing field the hint remains absent, and
the real expression lowerer emits an error as before. No change to
pure MIR node encoding or existing proof semantics.

Use the same resolver for the first new finite sequence value
expression: a direct initialized closed copy record local's named
field. It returns a by-value complete field, never an address,
owner, borrowed view, or partially moved aggregate. For example,
in the implemented proof-only sequence profile:

~~~rb
struct Sample { tick:u64, reading:i32 }
#[verified]
fn main() -> i32 effects [Alloc]
ensures { result == -7 || result == 0 }
{
    let mut buffer:Vec<Sample> = vec_empty::<Sample>();
    let ready:bool = vec_try_reserve(&mut buffer,1);
    if ready {
        let added:bool = vec_try_push(&mut buffer,new Sample{tick:3,reading:-7});
        match vec_try_pop(&mut buffer) {
            Option::<Sample>::Some(previous) => {
                let reading:i32 = previous.reading;
                vec_drop(buffer);
                return reading;
            },
            Option::<Sample>::None => {
                vec_drop(buffer);
                return 0;
            }
        }
    } else {
        vec_drop(buffer);
        return 0;
    }
}
~~~

Do not introduce a new arbitrary expression AST or general pure-to-resource
MIR execution adapter. Add one narrowly typed ordinary sequence
operation `Project { source: LocalId, field: usize, dest: LocalId }`
sharing the common typed local slots and `Ty::Record` declaration
order. First source accepts a single field access from a direct local,
not nested computation/call, array index, dereference, or mutable
field update. Resolve the name against the local's exact record
type using `record_field`; intern the exact result field shape via
the existing shared shape table. A field that is not an admitted
closed sequence value must reject; never broaden the element profile
based solely on pure field resolution.

Lower the projection to an explicit fresh copy temporary in
SourceBuilder's common `operand` path. It checks lexical binding
and exact expected type before emitting the operation, materializes
the fully evaluated field at that source position then returns
`Operand::Local(temp)`. This reuses the already shared source
operand handling for typed let and assignment, direct return,
copy-call arguments, push/replace copy values and bool conditions.
No new Owner operand form or hidden owner mutation. `return local.field`
does not gain a special statement rule: the current Return consumes
the same evaluated copy operand and performs the current owner cleanup.
The copy/owner result contract grammar is unchanged; in particular a
field expression in a ghost literal or old owner relation is not
silently evaluated or admitted. Nested field paths can extend this
same rule later, with an explicit bounded chain of projections.

The typed checker validates all Project nodes even in dead blocks:
source must be Value(shape), exact validated nominal record;
index must name a declared field; dest must be Value of the exact
field shape (including nominal identity and array extent).
For reachable nodes require definitely initialized source before
writing destination, and apply the existing single immutable producer
and mutable assignment rules. If source/dest happen to coincide in
a valid copy context, capture the whole selected field before writing,
as with copy. No owner state changes, capacity changes or joins.
This is a full-value read, not partial initialization.

Both exact finite proof and independent reference now perform explicit
matching transitions: use the
source's exact initialized record value, validate its nominal name
and declaration-order fields against the already checked source shape,
select exactly the declared field, validate its full result shape,
and copy it into destination. Charge inspected record/value nodes
and copied field nodes to existing global work/fuel budgets; a
zero-width array still has a real typed Value and initialized slot.
No growth response, descriptor identity, owner snapshot, branch or
new host event occurs. Independent observation should have this
exact field/result at the operation site; the earlier call/return
and reserve timelines remain correlated. Invalid typed data or
incomplete proof/ref work rejects; do not infer a field merely from
equal size or a proof summary.

## Integration discipline and acceptance (implemented stages)

1. Extract and adopt shared field resolver in ordinary MIR without
   changing its admitted source, runtime expression snapshots,
   artifact format or diagnostics. Keep first change reviewable.
2. Add staged typed Project and separate exact ordinary transition
   in sequence structural checker, proof and reference. Explicitly
   fail closed in any consumer until its transition is implemented.
3. Enable single-field source expression through the existing common
   operand route only after proof and reference agree. Preserve old
   literal/copy/owner fixtures and the same finite closed-profile
   gate; no native or external execution mechanism.

Validation: shared ordinary tests for named initializer order,
unknown/duplicate/missing fields, same-layout distinct nominal
records, mutable field assignment, nested pure field paths and
evaluation order across calls; no change in ordinary typed lowering.
Sequence positives for a scalar field of a popped generic record,
fixed-array field (including zero extent), nested-record typed field
copied whole, field passed to a copy helper, field returned from main
with owners explicitly retired. Compare all modeled growth schedules
and exact observations with independent reference. Reject wrong
field name, same-size wrong nominal result, wrong index/name/type,
nonrecord/owner/loan source, uninitialized local, unavailable Some
payload, immutable repeated producer and out-of-profile field type.
Retain all existing restrictions on owner/borrow and contract grammar;
keep the new finite source route proof-only and the ordinary pure field
semantics unchanged. Keep diagnostics and existing budgets intact.

This is preferable to combining whole scopes or IRs now: it shares
the actual duplicated semantic decision and enables an everyday
copy-value operation with no new partial ownership or dynamic
bounds obligation. Subsequent shared literal-width checking and
bounded record/array construction from initialized operands can
build on the same resolution discipline; they are separate proposals.
