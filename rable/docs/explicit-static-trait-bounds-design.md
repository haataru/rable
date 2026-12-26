# Explicit generic bounds on closed static traits

Status: first closed bound profile implemented. It extends
the [signature-only trait profile](static-copy-traits-design.md) with symbolic
selection inside an ordinary generic function or a bounded inherent method. It introduces no abstract
contract assumptions, universal proof, dynamic dispatch or new MIR operation.

## Surface

```rust
pub trait Magnitude {
    fn magnitude(self:Self) -> u64;
}

impl Magnitude for u64 {
    #[total]
    fn magnitude(self:u64) -> u64
        ensures { result == old(self) }
    {
        return self;
    }
}

#[total]
fn measure<T:Magnitude>(x:T) -> u64 {
    return <T as Magnitude>::magnitude(x);
}

#[total]
fn forward<U:Magnitude>(x:U) -> u64 {
    return measure::<U>(x);
}
```

The example illustrates forwarding, not an abstract correctness claim.
A real client of `measure::<u64>` can prove additional concrete conditions
if the wrapper states and proves them; a signature-only bound alone gives
no such guarantees.

First profile: ordinary project functions explicitly marked `#[total]`,
effect-free, with 1..=4 type parameters, each with exactly one named trait
bound. No const parameters in this first bounded profile, multiple bounds,
where clauses, bounds on record declarations or generic trait impls, inference,
associated items, trait objects or blanket impls. Unbounded generic functions
and const-generic methods retain their existing behavior. Parameter/result
types in a bounded function are scalar, named nongeneric owned record, bare
bound type parameter, or unit result. Concrete bound arguments must be the
scalar/bool or nongeneric owned record types already admitted as explicit
trait implementers; no borrowed, dynamically owned, array or generic-record arguments.

For an inherent `impl<T:Magnitude> Sample<T>`, the module resolver registers
each method's receiver bounds under its unique canonical function symbol.
Each generated signature may use **its own** receiver record with the exact
binder arguments. This exception is not available in a bounded free function.
A bounded inherent method still accepts only scalar/bool substitutions for
its receiver's type arguments, even if a named record also implements the
trait. The bounds apply to calls, not record construction. Duplicate method
names remain errors regardless of differing bounds. Methods do not have a
second independent list of type parameters.

In a bounded body only explicit `<T as Magnitude>::magnitude(x)` for the
declared bound on T is a new selection. The qualifier is the exact bound
parameter, not an inferred receiver type. A method name is part of the
named trait interface. A generic call `measure::<U>(x)` may forward a bound
parameter only if U declares that same canonical trait. A concrete type can
be supplied directly only if the matching impl exists. No subtype search,
trait implication, generic method synthesis or implicit contract inheritance.

## Source pipeline and implementation constraints

The ordinary raw module parser retains pending trait declarations, impls and
qualified calls. The ordinary module resolver canonicalizes traits, record
types, method symbols, imports and type binders; inherent method elaboration
previously rejected trait calls in any generic function. Concrete qualified calls
still erase before passing the flat source Program to the ordinary
monomorphizer. `traits::register` already verifies exact impl
signature shape and closed coherence and returns a concrete call catalog.

`lower/mono.rs::preprocess_profile` currently validates unused generic
templates by `Mono::function` with dummy i64 and zero substitutions under
`validation_only`. It checks lexical references, arity, syntax/profile
restrictions and structural consistency without inserting concrete instances,
then processes actual instantiated bodies from the worklist. That placeholder
traversal is not type checking or proof of the template. In particular,
dispatching a bound call on the dummy i64 would both reject valid traits with
no i64 implementation and mistakenly accept an invalid symbolic bound.
**Do not pick a placeholder implementer, nor skip bound-using unused
templates.**

- Parse function binders with an explicit optional trait-name clause; keep
  the existing record/impl const and type-binder parser unchanged. Store
  raw function-bound entries with spans in pending project metadata and
  reject them in local and specialized source entry points even when unused.
  Multiple/unknown bounds and duplicate/captured binders are errors.
- Resolve the trait name through the ordinary Trait namespace (honor
  imports/visibility), and alpha-rename the bound parameter using the same
  canonical binder identity as its function signature/body. Store exact
  per-template maps from canonical type binder to canonical trait identity,
  indexed by canonical function name. Bound names must not be captured by
  local/value/const/type parameter spellings. Only the ordinary raw project
  path introduces this metadata.
- Extend the existing registered trait catalog to retain *interface* member
  descriptors (name, signature, arity) independently of the concrete impl
  table. A declared nonempty trait may have zero implementations: an
  otherwise structurally valid unused bounded function need not have an
  implementer. Its use cannot instantiate until membership is established.
  Preserve these tables and bound maps as explicit source/preprocessing
  metadata, preferably encapsulated, with consistency checks for stale
  template/member/function entries. No string-prefix heuristics. Discard
  tables on creation of concrete Program; they are not proof certificates.
- At module rewriting, permit a qualified call whose implementer is exactly
  the canonical bare bound binder (no type arguments), not arbitrary
  unresolved type. In ordinary elaboration check the enclosing bounded
  function, runtime-only context, exact declared bound identity, interface
  member and arity; recurse to elaborate its value arguments. Keep that
  specific symbolic TraitCall pending until monomorphization (or a distinct
  checked symbolic source node, with the same checks). A generic unbounded
  caller, wrong trait, generic impl or signature/contract context still
  rejects it. Concrete qualification in a nongeneric caller continues to
  elaborate immediately. No pending trait call is admitted by typed MIR.

## Two checking phases, no fake implementer

1. **Structural phase.** Keep the existing unused-template traversal for
   ordinary syntax/type-shape checks, but maintain a separate active canonical
   *declared* bound environment for the function being visited. In the
   symbolic TraitCall branch, check the exact binder/trait/member/arity
   against that environment and interface table using the original symbolic
   AST, not the dummy substitution. Traverse all original argument
   expressions through the normal recursive structural visitor; spurious
   names, illegal specification calls, malformed arity, scope errors and
   unsupported syntax must still fail. Return a symbolic node in the
   discarded validation-only result; do not invent a function, select an
   impl, reserve an instance, emit MIR or claim a theorem.

   Similarly, in `generic_call` compare the source type arguments with
   callee bound maps *before* converting them to placeholder types. A bare
   caller binder must declare the identical trait. A literal scalar or
   canonical concrete nongeneric record must have a concrete impl in the
   table. A disallowed aggregate, generic nominal, unknown trait or missing
   impl for a concrete argument fails even in an unused template. No success
   based on placeholder i64 membership. Keep the existing structural
   argument/arity/type-shape checks on the rest of the call.

2. **Concrete phase.** During each actual `generic_call`, evaluate type
   substitutions using the existing machinery. Check **every** bounded
   concrete type parameter for exact catalog membership before reserving
   the normal instance identity, including phantom/unused parameters.
   Non-bounded generic specializations keep their previous argument domain.
   In the bounded function's concrete body, resolve each validated symbolic
   qualifier from its substitution; require the explicit canonical member
   mapping for the exact concrete implementer, create an ordinary Call to
   the synthesized impl function, and preserve argument evaluation order and
   source span. The existing typed call checker independently verifies
   argument/result nominal identities and arity. The generic worklist,
   resource limits, scalar-only inherent-method gate, recursion checks,
   concrete proof obligations and native ABI are unchanged.

   If the selected implementation is missing, malformed, not an ordinary
   concrete function, or does not verify, the client is not admitted. No
   unresolved trait calls or bound metadata survive into concrete MIR.

The placeholder traversal is only structural; for instance a generic
function with a valid member but a type-incompatible actual argument can
remain unused. It must fail ordinary typing when genuinely specialized.
Do not invent an abstract type-checking judgment or present a structurally
accepted unused bounded function as universally well-typed or proved.

## Contract boundary

The trait table contains signatures, never requirements or results to assume.
Every selected concrete impl's ordinary contract is checked by the existing
verification pipeline. A concrete call proves the actual callee preconditions
and may use its verified concrete postconditions. A generic wrapper must state
and prove its own concrete contracts per actual specialization; its bounds
are only dispatch/typing constraints. A good implementation cannot admit a
different bad specialization. No solver, proof kernel or backend changes.

## Acceptance

- Compare full typed MIR of a bounded wrapper and another bounded forwarding
  wrapper against explicit concrete free-function calls (only normalize
  generated names/spans). Verify/build/validate positive scalar, bool and
  copied record clients, including Self argument/result snapshots. Record
  real full MIR/x86 result and native exit, not only verification status.
- A trait implemented only for a named record (no i64 impl) supports an
  unused bounded function and then its actual record instance. A trait with
  zero impls accepts structurally valid unused wrappers without producing
  an instance, but rejects a concrete specialization. An unknown member,
  wrong bound, missing local, illegal specification context or bad arity in
  an unused wrapper fails before any concrete use. Unused forwarding
  `f<T:Other>` to `g::<T>` constrained by a distinct trait, unbounded
  forwarding, or concrete missing membership also fails. These cases
  specifically establish that no dummy implementer is consulted.
- Distinct same-named traits in sibling modules and copied records with
  identical layout remain separate. Imported aliases resolve to identical
  memberships and instantiation identity. Duplicate/captured/unknown bound,
  unsupported const/multiple bounds and specialized source profile use
  reject, even when unused. Phantom bounded arguments cannot evade membership.
- At least two actual concrete instantiations and a false concrete impl
  postcondition, unmet caller precondition, false wrapper contract and
  recursion/typed mismatch cases. Require the intended ordinary findings
  and no ELF for proof failures, rather than merely parser failure.
- Preserve all current generic, inherent-method, explicit static trait,
  module, proof and native tests; full integration CI before publication.

This is a nontrivial frontend/preprocessing increment: the structural
validator now needs an explicit symbolic bound environment and interface
descriptor table. Do not implement as a generic-call name rewrite with
placeholder lookup. Full abstract trait contract refinement, multiple bounds,
generic implementers and more general type-system reasoning require separate
work.
