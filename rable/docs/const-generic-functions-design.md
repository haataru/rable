# Proposed explicit bounded const-generic functions

The pure explicit bounded const-function extension is implemented within
this design. The [language guide](guide.md#bounded-const-generic-functions)
and [BoundedVec pilot](../examples/bounded-vec/README.md) describe the
admitted subset. The original engineering plan follows; no heap, borrow,
effect, proof-token or native ABI rules are widened.

## Motivation and scope

The compiler already specializes ordinary generic functions with closed
owned type arguments and specializes records with explicit bounded
constant arguments. For example, the existing
[const-generic buffer](../examples/const-generic-buffer/types.rb) defines
`Buffer<T,const N:u64>`, but its queue operations in
[queue4.rb](../examples/const-generic-buffer/queue4.rb) still specialize
the element type and capacity manually. The missing abstraction is
a function generic over both. That is a useful next step toward a
reusable collections library without changing the verifier's memory
model or pretending an inline array is dynamic heap storage.

Proposed syntax:

~~~rust
struct BoundedVec<T,const N:u64> {
    cells: [T;N],
    used: u64,
}

#[verified]
#[total]
fn try_push<T,const N:u64>(v: BoundedVec<T,const N>, item: T)
    -> BoundedVec<T,const N>
    requires { v.used <= N }
    ensures {
        (old(v).used == N && result.used == old(v).used) ||
        (old(v).used < N && result.used == old(v).used + 1)
    }
    ensures {
        old(v).used == N || result.cells[old(v).used] == item
    }
    ensures { forall k: u64 in 0..N {
        (old(v).used < N && k == old(v).used) ||
        result.cells[k] == old(v).cells[k]
    } }
{
    let mut next: BoundedVec<T,const N> = v;
    if next.used == N { return next; }
    next.cells[next.used] = item;
    next.used = next.used + 1;
    return next;
}
~~~

Call with e.g. `try_push::<u16,const 4>(v, 7)`. Both the explicit
literal and a declared exact-u64 constant with value 4 select the same
specialization. The proposed pilot is intentionally by value, using
the current *deep-copy* semantics of bounded aggregates; prior snapshots
remain independent. It is not a move-only heap vector. Each backing cell
is physically/logically initialized by the caller when constructing the
record, including inactive cells. The `used` field defines a logical
active prefix, not uninitialized spare memory. No default element trait,
repeat-array syntax, implicit fill, destructor or allocation is added.

The first library pilot can also use `peek<T,const N:u64>` with
`index < v.used <= N` and exact result, and `drop_last<T,const N:u64>`
with a saturating-by-branch decrement, unchanged backing array and
explicitly defined empty behavior. A caller reads the final element
before dropping it if desired. A failed push is the unchanged value;
the caller distinguishes success by the prior count or returned count.
This avoids introducing a nested const-generic result record or
reference-with-status ABI merely to build a collection. It does not
introduce a general Result for owning allocations. For the pilot,
scalar integer/bool elements have the existing equality needed by
these exact contracts. Aggregate element instantiations with unsupported
whole-record equality remain rejected, rather than weakening a frame.
Other function bodies can use existing supported aggregate arguments
and by-value returns with field-specific contracts.

## Surface restriction and name resolution

- A function declaration accepts explicit type parameters followed by
  `const N:u64` parameters, with 1..4 distinct parameters in total.
  Const-only declarations are valid. No inferred, implicit, default,
  signed/Boolean or expression-valued const parameters. As in the
  existing record profile, capacities are exact u64 values in 0..=32.
  Zero is not a loophole around type/layout checks.
- Every call supplies all parameters in declaration order. A value
  argument requires the existing explicit `const` marker, followed
  by a u64 literal or resolved constant name. A bound const parameter
  can forward to another explicit const argument and can appear as an
  array extent, record capacity, ordinary typed u64 expression,
  contract/quantifier bound or loop measure. A runtime local or
  argument never determines a type capacity.
- A function const binder shadows a same-spelled visible global constant
  in both type and value lookup. To avoid ambiguous early lifetime and
  value semantics, reject a parameter, let binding, pattern binder,
  quantifier binder or range index that reuses a const binder's spelling
  anywhere in its function (including dead/unused templates). This is
  a deliberately stricter new binder rule, not a change to ordinary
  local shadowing of global constants outside such templates. A const
  binder cannot be an assignment target, mutable reference target,
  function/type name or `old` parameter. Type and const binder
  names must be distinct. Values of const binders are immutable, and
  retain exact u64 type rather than being context-retagged literals.
- Never substitute using raw string matching after module resolution.
  Reuse the module resolver's distinct const-binder namespace and
  lexical scopes; in flat source apply equivalent checks. Imported
  constants and declaration identities must resolve in the declaration
  module. A caller's equally named local/import cannot change the
  selected specialization or capture the callee's binder.
- Generic main/exported native entry, effectful generic functions,
  recursive/mutually recursive graphs, arbitrary heap/reference/slice
  type arguments, generic enum const params, dynamic array capacities,
  arbitrary constant-expression arguments and dependent lifetime
  parameters remain outside this extension. Ordinary fixed reference
  signatures may be specialized only if their eventual concrete
  signatures already pass the existing reference profile; no new
  reference kind, escaping loan, lifetime inference or aggregate loan
  mixing is authorized.

## Current implementation seams

The checked source tree has independent generic record and function
paths. The proposed change belongs in the source AST and deterministic
preprocessing, before ordinary typed MIR:

1. `rable-syntax/src/lib.rs` has `Function.generics` but no
   `const_generics` (StructDecl already has both).
   Parser `func` uses `generics`; `record_generics` and
   `generic_argument` already parse the intended bounded declaration
   and explicit argument shape. Reuse those rules without making enums
   accept const parameters. Keep `Type::ConstArg` argument-only,
   not a standalone type. All AST constructors and tests must set
   the new field explicitly.
2. `rable-mir/src/modules.rs` already has `const_bound`,
   `const_generic_names` and `constant_reference` for records;
   `function` currently establishes only type binders, and
   expression Var resolves only ordinary lexical values/global constants.
   Establish function const binders before resolving signature,
   contracts/body and forwarded type arguments. Capture/assignment
   rejection must happen on binder identities, before transformed
   names obscure duplicate raw spellings.
3. `lower/mono.rs` has `FunctionInstance.args: Vec<Type>`,
   `generic_call`, a lexical type substitution map and a separate
   record-capacity map. Separate closed type and resolved const argument
   lists, with a const substitution map scoped to the current function
   instance. Resolve capacities through that map before global
   evaluated constants in array extents and explicit const arguments.
   Lower each unshadowed const binder expression to the existing
   typed `ConstValue { ty: U64, value: Int(n) }`. Use the existing
   typed constant validation on that value. Do not mutate the global
   constant environment, copy the caller's map into a callee, or
   leak the map between worklist iterations. Restore/clear both maps.
4. Type-only functions retain byte-identical historical instance keys.
   Add a disjoint function-const key family with declaration-length
   frame, separate type/const arity, length-delimited exact owned type
   tokens, and tagged normalized capacities in order. A const phantom
   changes the key even when absent from the implementation;
   equivalent named/literal capacities deduplicate. Do not reuse
   the generic record key namespace. Keep the 4096-byte generated
   name limit and the existing 256-instance, node/depth and nominal
   caps. The worklist reserves each exact function key before
   expanding its body, including cycles detected by the existing
   concrete call-graph pass. Different const instances cannot share
   code or proof results through shape equality alone.
5. The existing `validation_only` pass uses placeholder scalar types
   for unused templates without constructing executable bodies. Extend
   structural validation to const binders and forwarded const argument
   kinds, using a distinct unresolved-binder representation or bounded
   placeholder only for structural traversal. Never use a placeholder
   result as a concrete specialization, prove an operation, waive a
   malformed explicit argument, or silently prune dead syntax. Concrete
   type/nominal/ABI checking and contract checking still occur for
   each used specialization. A structurally valid but unused body
   is not a proof for every capacity.
6. Treat a function as generic if either binder list is nonempty.
   Audit every guard on `generics.is_empty()`, especially
   `lower/mod.rs` concrete Builder, `lower/calls.rs`,
   `ownership/byte_buffer/source.rs`, `stream_loop/source.rs`,
   `bulk_stream_loop/source.rs` and the evolving file-effect entry.
   A const-only `main` or unsupported effect template cannot
   acquire admission through an old type-only guard. After preprocessing,
   assert no generic binders, const arguments or symbolic array extents
   survive, including in contracts and constructor/call types.

No new serialized MIR operation, physical representation, arithmetic
rule or backend primitive is needed for an accepted pure specialization.
Every concrete instance is still lowered, validated and verified with
the existing canonical MIR, proof artifacts, contract calls and native
model. Verify that serialization/hash identity includes all relevant
concrete type/name/body data before reusing a proof; no artifact
generated for one distinct capacity can certify another. Do not change
artifact versions merely for altered syntax if the concrete format and
semantics are unchanged; bump/reject older artifacts if any actual
format/semantic change becomes necessary.

## Layout and proof obligations

Each specialization must satisfy the exact current domain for its
concrete function type arguments, record/array layout and private
call ABI. Bounded const argument <=32 is not an admission promise for
every function using that capacity. For example, the pilot scalar
record has N+1 words, and by-value `try_push` uses N+1 input
record words + one item + one hidden aggregate result word, so N<=29
is a necessary private 32-word bound. The actual existing layout
checker remains authoritative; no hidden sentinel or zero-length
capacity exempts it. There is also the existing narrower limit for
one-dimensional scalar-array values at a function boundary, distinct
from inline record field layout. Test both independent bounds.

Main proof obligations:

- specialization preserves resolved declaration identity and ordered
  exact type/value arguments; names and literal constants with the
  same value normalize identically; distinct types/capacities/phantoms
  cannot collide; type-only names remain unchanged;
- capture-free substitution is consistent across the function signature,
  record construction, array lengths, expressions, contracts and nested
  explicit calls, including module imports and scoped binders;
- concrete admission independently checks exact valid layout and
  ABI, including phantom type arguments, unused malformed syntax,
  zero length/capacity and ordinary dead branches;
- for try_push, under used<=N, full state is unchanged, otherwise
  read/write index strictly below N, new count=old+1 without overflow,
  exactly one data cell replaced with the exact item, all other
  backing cells unchanged and old snapshot independent. The logical
  active prefix is preserved plus one element on success.
- for peek, prove strict active index bound, not merely physical
  capacity; drop_last has exact nonnegative count decrement or
  empty identity and no backing mutation.

An independent Lean theorem suite can model tagged structural
function keys, const substitution on binder identities, the initialized
inline array update/frame and active-prefix behavior. These are models
of specialization and collection properties, not a theorem about the
Rust parser, monomorphizer, SMT solver, Cranelift or native ABI. Use
existing exact MIR proof/replay and machine validation for those concrete
instances. No assumptions of default value, Copy trait, parametric
equality of arbitrary records, lifetime polymorphism or heap allocation.

## Test and integration plan

| Boundary | Positive and rejected cases |
| --- | --- |
| Syntax and identity | Const-only helper; mixed scalar/const helper; named/literal alias dedup; multiple capacities, scalar/bool types and ordered phantom arguments; existing type-only keys stable; zero/32 capacity key. Wrong marker/arity/order/kind, duplicate binder, oversized const, non-u64, runtime name, malformed template or reserved prefix reject. |
| Scope | Nested forwarding of N through caller and callee with differently named binders; multi-module literal/named constants and a same-named unrelated global constant; contract quantified bound and runtime typed-u64 expression agree. Attempted binder capture, shadow, assignment, old(N), borrow, incomplete/unknown const and nested malformed use reject even in unused template/dead branch. |
| Layout | N=0,1,4, near actual ABI cap with scalar backing; distinct Bool/u16 plus exact owned aggregate function signatures where existing contracts support their shape. N=32 may be valid phantom but too large with actual storage. Reject layout/ABI cap even in phantom, array-of-array, ref/slice/heap argument and wrong nominal capacity. |
| Semantics | Instantiate one shared library body for at least u16, i64 and bool and two capacities including N=0. Fill completely, deny push without mutation, preserve earlier snapshot, peek exact active last, drop to empty; ordinary native full-width result plus independent decoded and reference observations. |
| Negative contracts | False unchanged frame, wrong element/value or count, unproved old used<=N at call, inactive-but-in-storage peek, omitted full guard, zero-capacity store, unsupported element equality, mismatched type alias, distinct const capacity and phantom key. Keep actual counterexample or structural diagnosis for each. |
| Work limits | Dedup stable; finite nested forwarding; exact recursive and changing-capacity recursive graphs reject, instance/node/name limits deny rather than truncate any proof. |
| Prior rejection | The existing const-function rejection fixture should become a genuinely invalid declaration (e.g. const N:u32) or a misuse of capacity, not disappear. Preserve every existing unrelated negative test expectation and effectful/const-main rejection. |

Implement on a semantic feature branch after integrating the file branch.
Coordinate parser/MIR first; native/logic/model workers audit concrete
instances and proof artifacts independently, not introduce duplicate
changes to the resource profiles. Run pinned syntax/MIR tests, full
workspace tests and existing source/native/negative fixtures with the
serialized capped build guard. Require the module pilot to pass
`verify` and per-fixture `validate` on actual x86-64 ELF, plus
an independent Lean check and CI. A proof engine Unknown or exceeded
bound remains non-admission. Only then update the language guide from
proposed to supported. This is a credible reusable inline collection
foundation, not yet a general heap Vec or full Rust ownership/lifetimes.
