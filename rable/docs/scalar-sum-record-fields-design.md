# Scalar option values in concrete records

Design proposal, not an implemented or admitted language feature. This
addresses the ordinary initialized record case (for example
`struct History<T,const N:u64>{data:[T;N],last:Option<T>}`), independently
of owned sequences and the paused scalar predicate work.

## Existing boundaries

Ordinary `Option<T>` is a *declared nominal sum*, e.g.
`enum Option<T>{None,Some(T)}`. There is no built-in Option layout or
representation shortcut. The existing generic enum specializer, constructor,
exhaustive match, tag predicates, payload expressions and whole-value copy
already implement scalar payloads. The standalone aggregate-sum profile
also admits certain sum-free owned record/array payloads.

Three independent gates prevent the new field today:

- `lower/mono.rs` validates const record template leaves and substitutes
  nested record applications, but does not recognize enum applications there.
- `lower/mod.rs::resolve_nominal_catalog` runs `records::collect` before
  `enums::collect`. Record fields therefore cannot reference a resolved sum.
- `record_layout.rs::Checker::record` accepts integer/bool, bounded
  scalar arrays and recursively owned records/record arrays, not sums.
  That layout is consumed by frontend, artifact/model/proof and execution
  admission. Simply changing one leaf match would broaden too many gates.

The ordinary checker even issues a private executable `VerifiedProgram`
token on complete success. A parser or MIR layout change alone must not
make any program with this new shape eligible for that token.

## Small initial extension

Admit a **direct field of a closed scalar-payload nominal sum**, preserving
the existing `Ty::Sum{name,variants}` and `Ty::Record{name,fields}` shapes.
This covers user-declared `Option<T>` for each of the eight fixed-width
integers and Bool, and other existing flat scalar-payload sums without
magic matching of the English names Option/Some/None. Each concrete
argument and variant payload must be an admitted scalar; a bound record
type parameter cannot silently broaden this to aggregate payloads.
A nongeneric concrete record may use the same direct field. Existing
const-bearing record templates may use scalar literals/types or their
own bound scalar type parameters as explicit sum arguments. Keep the
non-const generic-record template rules unchanged in this first slice.

Nested enclosing records and existing arrays of records can retain the
same recursively composed logical type, provided all sum leaves satisfy
this restriction. Do not admit direct arrays of sums, sums with sums
inside another sum's payload (even indirectly through a record or
zero-length array), Option of an owned record inside a record,
references, owners, dynamically allocated T, or any new borrow form.
Existing standalone sums with sum-free aggregate payloads stay unchanged.
No runtime/ABI or layout compatibility claim follows from this proposal.

The intended source shape uses ordinary explicit type applications and
existing guarded payload operations, not a new special primitive. A
future example (illustrative, not checked by this design) is:

~~~rb
enum Option<T>{None,Some(T)}
struct History<T,const N:u64>{data:[T;N],last:Option<T>}

#[verified] #[total]
fn remember(x:History<u16,const 2>, value:u16)->History<u16,const 2>
    ensures {result.data==old(x).data}
    ensures {is_variant(result.last,Option::<u16>::Some)}
    ensures {payload(result.last,Option::<u16>::Some,0)==value}
{
    return new History<u16,const 2>{
        data:x.data,last:Option::<u16>::Some(value)
    };
}
~~~

## Resolution and bounded logical shape

1. Reuse module-resolved declaration identities and the canonical enum
   instance key. Factor the existing enum specialization routine into
   argument resolution plus specialization of already concrete arguments.
   The record-field path resolves arguments with the enclosing record's
   bound type mapping, **not** a caller's function-generic substitutions.
   Validate declaration shape and exact arity even when a template is
   unused; reject non-scalar actuals at specialization. Keep the one
   shared instance cap, recursive traversal budget and post-child recheck.
   No duplicate mangler, Option-specific type or phantom-argument waiver.
2. Reserve all nominal names and validate duplicate/conflicting declarations
   before layout construction. Split catalog scheduling, not semantics:
   dependency-free concrete flat scalar sums can be resolved first using
   existing enum validation; then bounded records; then the established
   aggregate-sum phase. Only the early scalar-payload sum class is a legal
   direct record field. Other enums and sums remain late or excluded.
   Preserve catalog name/metadata budgets across the phases. Validate every
   definition including unused declarations. The early sum class has no
   record/sum dependencies, so record DAG checking plus the existing
   concrete recursive checks continue to reject self and mutual cycles.
   Reject all attempted cross-kind cycles, not just those used at runtime;
   zero extent does not erase the element-type dependency. The late sum
   payload gate must independently reject nested sums recursively.
3. Reuse one checked recursive layout algorithm under explicit policy.
   With the scalar-sum-field policy, a sum leaf occupies the existing
   logical tag word plus all declared scalar payload slots in order.
   Thus Option<u16> (None then Some) contributes exactly two words, even
   for None. History<u16,2> above contributes four words including its
   two data elements. Keep checked addition/multiplication, record depth
   at most 8, 16 fields, 32 aggregate words and 16,384 structural nodes;
   charge the sum node and every scalar payload even for zero-length
   enclosing arrays. The sum retains its existing 16 variants/15 payload
   slots/32 word ceiling. Layout metadata must agree with the independent
   catalog budget, not be recomputed by informal size guesses.
4. A single nominal registry must compare the exact complete type tree
   for every occurrence, including nested sums and dead MIR annotations.
   A scalar sum with the same name but different variants, order, types,
   or conflicting declaration kind is invalid regardless of equal
   widths. Register validated sum trees in the same consistency check as
   record trees. Existing artifact/execution layout behavior must stay
   unchanged until all consumers have deliberately adopted the policy;
   use an internal explicit staging gate, not a second default type system.

## Value, contract and frame requirements

A copy value contains complete record fields; a sum field contains
exactly its declared variant and initialized active scalar payload.
No source observation of inactive payload is legal. The existing
symbolic representation uses a canonical tag and default inactive slots;
fresh symbolic values must enforce tag domain, exact scalar ranges and
canonical inactive values recursively in each record/array field.
A constructor, copy, projection, record replacement or old snapshot
preserves the full typed value, not just its tag, width or shared identity.
Changing Some to None cannot retain an observable stale payload. Match
remains exhaustive and binds only the selected variant's payload.
Existing guarded `is_variant` / `payload` checks must retain their
definedness obligations, including result and old fields.

The existing ghost-only structural equality visitor in
`rable-logic/src/term.rs::owned_value_eq` currently admits only scalar,
record and array leaves. Extend its checked leaf rule explicitly to the
new scalar sum shape using exact type, tag equality and equality of
corresponding active fields. Under the proven canonical-inactive
invariant, equality of all canonical slots is equivalent. Charge this
recursive work and enforce exact lengths/slot types; never compare a
flattened integer encoding or equate two differently specialized sums.
An exact result contract may then compare a complete constructed record
or specify its fields and guarded active payload. Preserve ordinary
runtime aggregate equality restrictions. Independent logical reference,
counterexample reconstruction and whole-program scanners must agree:
no new hidden payload, missing child identity, or unsupported shape
may receive successful proof status.

## Integration and acceptance

First stage only common source/nominal/logical-shape support and explicit
staging rejection. Do not enable the new shape in the ordinary verifier's
executable-capable admission, artifact execution or native/model validation
by widening a shared layout helper. Ordinary source support is not
complete until the corresponding proof and independent reference value
rules, recursive domain/equality checks, whole-program type validation
and capability boundaries have been reviewed together. Keeping the
feature unadmitted pending those layers is preferable to a separate
special-case source type system. The native representation and backend
work are outside this proposal; existing runtime paths must keep their
current supported layout. The finite owned-sequence shape checker
currently rejects sum values and must continue to reject them, including
an enclosing record, until it has explicit Sum value/result semantics.

Representative acceptance matrix for later implementation:

- Some and None across all exact scalar types, signed minima and unsigned
  maxima; exact concrete specialized nominal identities, matching
  aliases, and a const capacity 0/1/2; nested enclosing record projection.
- Whole-field copy/return and field replacement; match both variants;
  old snapshot preservation; complete record result equality and
  separately guarded payload postconditions. A valid None is not a
  zero-valued Some. Equal tag with different payload must not satisfy a
  false equality contract; a None payload observation must not verify.
- Reject wrong argument arity/kind, wrong scalar specialization,
  uninitialized/missing field, non-exhaustive match, aggregate sum
  field, nested sum payload even through a zero array, ref/owner field,
  recursive declarations including unused cases, and exact metadata/
  word-limit excess. Cross-annotation nominal mismatches reject even
  in dead MIR. Keep all previously admitted sum-free shapes and existing
  standalone sum results unchanged.
- Compare complete independent logical values and actual verifier
  outcomes, not merely success counters. Until executable consumers
  adopt the new shape in a separate reviewed milestone, verify that
  no normal admission capability is returned for it.

None of these new source examples or implementation tasks has been
executed by this design-only milestone.
