# Source boundary for bounded typed owned sequences

Status: implemented source-to-typed-graph boundary with an explicit
`rable verify-sequence` proof-only CLI; no execution admission. At the
integrated typed sequence and finite-proof milestone, `owned_sequence::SequenceProgram`
is an independent closed, acyclic, one-frame graph. It admits fully
initialized values of exact concrete scalar/record/array shape, and
`verify_owned_sequence` checks all modeled abstract reserve outcomes
against a finite set of allowed normal results. At the design baseline neither accepted ordinary
source. This note specifies that boundary, without changing
the existing byte-owner or pure MIR routes.

## Existing reusable resolution machinery

Do not write a second general type checker for Vec elements.

* Source AST already has `Type::Named(name,args)`, ordinary generic
  calls, record construction, fixed/const array types, and explicit
  ownership-style borrow syntax. The parser grammar is not in need of
  a new generic container expression.
* `lower/mono.rs` preprocess resolves module-level constants, validates
  templates and concrete declaration names, resolves bounded const
  arguments, specializes records using deterministic names, and
  rewrites each concrete declaration's fields. `Mono::ty` and
  `Mono::named` do exact type argument handling, including nested
  specialized record arguments; `Mono::record_instance` and its
  declaration-relative field substitution must remain authoritative.
  Retain existing collision checks, bounded node/depth/instance limits,
  unused-template validation and phantom argument layout checks.
* `lower/records.rs::collect` resolves every concrete nominal DAG edge,
  including unused records and zero-length record-array element
  dependencies. It enforces full field shape, field-name uniqueness,
  recursion/depth, aggregate leaf counts and catalog work limits.
* `lower/enums.rs::payload_type` already defines the closed initialized
  scalar/record/one-dimensional scalar-or-record-array type resolver
  over a concrete nominal catalog. Its domain substantially matches
  the new owned-sequence shape subset. Extract it under a neutral
  name such as `closed_owned_value_type` and call it from both the
  existing payload/phantom-argument validation and the sequence
  source boundary. After resolving a copy type, the independent
  `owned_sequence::shape` gate still validates the sequence-specific
  type, leaf cost, capacity and structural metadata limits.
* Existing pure `lower::ty` is broader in some directions (nested
  scalar arrays) and rejects generic type args after preprocessing.
  Do not simply call it before specialization or accept its entire
  domain as sequence elements. Do not construct a `Ty` from textual
  type names or compare only layout counts. Exact concrete nominal
  identity, specialization and complete child shape remain required.

Concrete grammar evidence already in the test suite:

| Existing test | Accepted grammar fragment |
| --- | --- |
| `rable-mir/tests/resource_program_source.rs` ordinary helpers | `let v:Vec<u8>=vec_empty::<u8>();`, explicit `&mut v` / `&v`, typed owner moves and `vec_drop(v)` |
| `rable-mir/tests/owning_result.rs` nested Result | `Result<String,Vec<u8>>` including adjacent generic closing tokens |
| `rable-mir/tests/generic_records.rs` and `rable-mir/tests/modules.rs` record specialization | `Box<i64>` and `new ...<i64>{value:42}`, concrete record specialization and nominal rewriting |
| `rable-mir/tests/const_generic_functions.rs` const specialization | bounded explicit `const` arguments, named capacities and arrays of concrete specialized shapes |
| `rable-mir/tests/resource_program_source.rs` contract examples | `ensures {result==0||result==1}`, ordinary bool branch and explicit returns |

These establish the component grammar and shared code paths. The combined
`Vec<Sample<u16>>` source has separate typed-source and proof/reference tests.

## Separate explicit source profile

The independent source API is:

```
owned_sequence::lower_source(&ast::Program)
    -> Result<(SequenceProgram, Vec<Option<Value>>), Vec<Diagnostic>>
```

The pair is the precisely derived typed graph and finite allowed
result set. An admission consumer supplies this exact pair to
`verify_owned_sequence`; source lowering alone does not grant a
token. The `rable verify-sequence` CLI route is explicit opt-in proof-only,
not selected automatically from a Vec type name or a failed attempt
at a different verifier. Existing byte profiles accept Vec<u8> syntax
and already impose their own exact contracts. A source containing
Vec<u8> might fit either abstract graph after explicit selection;
never change the existing route's interpretation. No run/build
command, fallback, executable admission or effect weakening follows
from this API.

The grammar gate remains deliberately narrow: one standalone non-generic,
parameterless `#[verified] fn main` with exactly `effects [Alloc]`,
not `#[total]`, no decreases, no other callable functions. Alloc
here is the existing abstract resource effect vocabulary, not an
operation on real allocation or an ordinary pure MIR call. No modules,
imports or visibility in the first source route; record declarations
and bounded scalar constants are allowed, including existing scalar
and const-generic record templates as elements. Reject enum declarations,
owner-valued record fields and reserved Vec/primitive collisions in this
profile only. Ordinary pure source is unaffected. Require no requires,
or exact literal true (nothing else). Main returns unit or one exact
closed copy type; never owner/reference.

Support these typed source forms:

* Explicitly typed let bindings for Copy(T) and Vec<T>. Copy locals may
  initialize from a complete closed literal or another exact typed copy
  local, including fully initialized array/record literals. A mutable
  copy local may be assigned the same exact type. No implicit owner copy
  or overwrite, no inference of T from aggregate layout.
* Empty owner from `vec_empty::<T>()` with exactly one concrete element
  argument matching the Vec<T> declaration's resolved T. An owned
  move into a new explicit typed local consumes the old local.
* Complete primitive RHS forms:
  `vec_try_reserve(&mut v, target)` -> bool,
  `vec_try_push(&mut v, element)` -> bool,
  `vec_len(&v)` -> u64,
  `vec_at(&v, index)` -> T.
  Mutation requires mutable owning binding; borrow must be a direct
  exact whole-owner actual, no stored lexical loan. Other operands are
  complete supported literals, typed copy locals, or the direct field
  projection described below.
* Immediate exhaustive matches on `vec_try_pop(&mut v)` or
  `vec_try_replace(&mut v, index, complete_value)` with exactly
  `Option::<T>::Some(previous) => { ... }` and
  `Option::<T>::None => { ... }` arms (either order). The specialization
  must resolve to the owner's exact T, and Some binds one fresh immutable
  copy of the complete old value, only within its arm. No stored outcome
  wrapper or fabricated default on None. See the [conditional outcome
  design](owned-sequence-pop-replace-design.md) for precise semantics.
* Direct ordinary `local.field` reads of initialized copy records are
  supported, including records obtained by `vec_at` or the Some payload
  of pop/replace. A projection copies exactly one declaration-order field
  into a fresh typed value; it is not an alias or borrow. It can initialize
  or assign a matching copy local, serve as a supported primitive operand,
  bool guard, or return value. The module profile also accepts it as a
  copy-helper argument. A field may itself be a complete nested record or
  fixed array, including a zero-length array. Use another explicitly typed
  local for a subsequent projection; `local.inner.field` and temporary
  bases such as `vec_at(&v,0).field` remain unsupported.
* `vec_drop(v);` consumes that exact live owner. Explicit owner cleanup
  on every ordinary exit, including early-return branches.
* `if` condition bool literal, bool copy local, or direct bool field
  projection only (no executable operators in the current sequence graph). Ordinary branch/fallthrough
  scopes and explicit return; merge owner survivor identities and
  definite copy initialization through the typed checker. A branch-local
  owned Vec cannot survive scope exit except by explicit consumed
  transfer under the admitted rules. Standalone resource blocks and
  loops remain rejected until their own typed scope/flow rules exist.

The abstract one-frame profile does not support ordinary arithmetic,
array indexing or chained/temporary projections, field writes, mixed dynamic
record construction, general user calls, nested primitive calls, Bool
operators, owning results or borrowed formals. In particular
`vec_at(&v, i).field` and `new Sample {field: local}` are not accepted;
first bind a complete initialized record to a local, then read one field.
The separate module profile admits direct copy-helper calls and explicit
owner transfer under its own checked rules; see [owner transfer](owned-sequence-owner-transfer-design.md).
Direct fields are ordinary body operands, not new ghost expressions in
contracts: the declared return relation still uses its existing literal or
module parameter alternatives, not arbitrary `result == param.field`.

## Shared specialization and literal construction

Create a narrow profile-specific entry into the common monomorphization
front end. The pure preprocess remains the default with no Vec wrapper
or generic primitive extension. In the owned-sequence mode, only:

1. At a top-level owner local type annotation `Vec<T>`, resolve its sole
   argument through the existing concrete `Mono::ty` machinery and
   retain the outer Vec marker for the dedicated resource lowerer.
   Nested Vec, bare Vec and Vec in the result, record fields or unsupported
   positions reject before graph construction. Do not insert Vec into
   the pure nominal catalog.
2. At the specific permitted empty-creation generic call, resolve the
   single T by the same mechanism, retaining the actual generic call
   and exact concrete argument for sequence lowering. Do not queue or
   invent a user function instance named vec_empty. Other calls retain
   ordinary expression traversal; the restricted graph lowerer checks
   the actual intrinsic name, exact arity, argument order, modes and
   form. No unresolved unknown call can confer admission.
3. Reuse nominal and constant resolution for all type/constructor
   occurrences, including in allowed result literal terms. Preserve
   lexical constant shadowing and the ordinary source spans when
   rewriting them. Do not implement special generic record names,
   const substitution or pseudo pure helper functions just to extract
   type layouts. Use the actual source record instances, not a surrogate
   program of generated fixture functions.
4. Factor the common concrete nominal-catalog construction and
   argument-layout rechecks currently embedded in `lower_concrete`,
   keeping the existing pure path's semantics and diagnostics. The
   resulting catalog plus closed owned type resolver feeds a validated
   sequence shape interner. Each exact Ty receives one deterministic
   ShapeId (e.g. first occurrence in actual signature/body traversal);
   no same-layout interning of distinct nominal identities. Validate
   the complete shape before deduplication.

Typed literal construction must reuse ordinary pure literal and record
initializer checks. Factor shared field-name/ordinal matching from
the current record constructor so both pure and resource paths reject
missing, duplicate, unknown and mismatched fields. Preserve source
field evaluation order when checking expressions, then construct the
typed value in declaration order. The sequence's first literal subset
allows only exact fully literal field values, recursively, with no
effectful computations; no hidden operand evaluation or ignored fields.
Array literals require exact declared extent, recursively exact ordered
element values (zero-length arrays retain the declared shape). Integer
literals use the declared width and signed bounds, including signed
minimum literal spelling, no implicit casts or widening. Normalized
module constants must carry the exact declared scalar type even when
their mathematical value would fit another width. Use existing constant
validation and integer-bound helpers. Finally apply the sequence
`validate_value` function before constructing any Operand::Literal.
Local copy operands still require the same interned shape as the
destination.

Lower the actual source statements to the existing one-frame Op/Exit
graph with unique typed local IDs, ordinary source lexical name binding,
and actual branch/return structure. Maintain a source owner-moved
availability map for early name/use errors; do not rely on it as the
only checker. Preserve operation/exit spans in a diagnostic sidecar and
translate structural errors back to the real source. Run the independent
typed sequence check after lowering; it proves no dynamic index,
capacity or return property. Use shared exact scope/branch behavior
where possible, but do not reuse byte-owner lowering by erasing type T
or replacing the graph with a hand-built example.

## Restricted source postcondition

Bind exactly one explicit ensures to the current proof interface:

* for unit, exactly `ensures {true}`, allowed result list [None];
* for non-unit, a single literal equality
  `result == <complete T literal>` or a finite OR tree of such
  equalities. `result` must be on the left. No general logical
  predicates, arithmetic bounds, implicit true, nested negation,
  old(), quantified contracts or variable result specifications.

Normalize each literal with the same type/literal resolver used for
the body. Reject declared-but-unrepresented clauses. Return all exact
allowed results, including duplicates only according to the proof
interface's current canonical set rule; never infer allowed results
from execution observations. A false or incomplete contract must fail
verification even if the body and all typed operations are well formed.

## Motivating source

Implemented combined grammar, covered by the source/proof/reference regression:

~~~rb
struct Sample<T> { tick:u64, reading:T }

#[verified]
fn main() -> Sample<u16> effects [Alloc]
ensures {
    result == new Sample<u16>{tick:9,reading:7} ||
    result == new Sample<u16>{tick:0,reading:0}
}
{
    let mut v:Vec<Sample<u16>> = vec_empty::<Sample<u16>>();
    let ready:bool = vec_try_reserve(&mut v,1);
    if ready {} else {
        vec_drop(v);
        return new Sample<u16>{tick:0,reading:0};
    }
    let item:Sample<u16> = new Sample<u16>{tick:9,reading:7};
    let pushed:bool = vec_try_push(&mut v,item);
    if pushed {} else {
        vec_drop(v);
        return new Sample<u16>{tick:0,reading:0};
    }
    let w:Vec<Sample<u16>> = v;
    let observed:Sample<u16> = vec_at(&w,0);
    vec_drop(w);
    return observed;
}
~~~

This is an actual reusable typed shape specialized by the existing
record machinery, not a program-specific static plan. The sequence
profile's cost for Sample<u16> is two logical leaves and cap 32 elements.
The abstract verifier must establish bounds and enumerate both modeled
growth responses; the independent reference should observe actual full
typed records and same moved identity. A successful growth then failed
push branch is structurally present but infeasible under that exact
prefix relation, not removed merely because the source looks obvious.

## Acceptance checks

* Parse and lower the combined source above including reordered literal
  fields, nested concrete generic record elements, signed minimum values,
  named const capacities and literal arrays, preserving exact nominal
  identity and topological graph/operation correspondence.
* Reject counterfeit generic constructor args (same layout/wrong nominal),
  missing/unknown/duplicate record fields, wrong leaf type/range,
  wrong array extent, malformed unused record declaration, unsupported
  nested owner or reference type, duplicate shape or reserved intrinsic
  collision.
* Reject owner use after move/drop, repeated drop, leak on any ordinary
  path, overwrite, immutable mutation, nonlocal owner borrow and
  scalar/aggregate value used as owner. Branch survivor origins and
  copy definite initialization must be checked, not assumed.
* Verify exact allowed result set independently. Change observed literal
  in body without changing ensures, or remove one declaration of an
  allowed result; ensure a real mismatching modeled outcome rejects.
  Unproved initialized index, outside-profile reserve or incomplete
  proof cannot become an ordinary success. Compare both responses
  with the independent typed sequence model.
* Preserve pure record/generic/const and existing byte-resource
  regressions. Unsupported source forms fail closed in their
  original routes; no automatic fallback between profiles.
  No execution or native claim in documentation or CLI output until
  a separate explicitly reviewed boundary exists.
