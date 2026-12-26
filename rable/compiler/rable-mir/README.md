# Rable typed MIR

`lower(&rable_syntax::Program)` either returns a typed, explicit-local CFG for
each function, or returns diagnostics and **no program**. It does not prove a
function's contracts and its output is not authorization to omit a check.

## Values and control flow

* Values are `i8/i16/i32/i64`, `u8/u16/u32/u64`, `bool`, unit, and
  fixed-size arrays of values.
  Arrays have value (copy/snapshot) semantics, not an implicit pointer.
  There are no implicit numeric casts. An unsuffixed integer literal uses its
  context, otherwise `i64`. A folded minimum signed literal such as
  `-128` at type `i8` is accepted; unsigned negation is not. A fixed array's
  `len` is a `u64`, and indices must be explicitly `i64` or `u64`.
* Local IDs are fresh, including shadowed names, temporaries, and bounded
  quantifier binders. A let initializer runs before the binding becomes
  visible. All local reads resolve to a parameter, a binder, or a lexical
  declaration with an initializer. Branch- and loop-local variables do not
  leak to the continuation. There are no uninitialized declarations.
* Blocks have one terminator. Conditionals stitch only live exits to a join.
  Loop backedges enter the annotated header; a condition may itself introduce
  blocks for short-circuit evaluation. A while loop in a `#[total]` function must
  declare an integer measure. A checked range loop generates its measure.
  Lowering does **not** prove either.
* Ordinary subexpressions evaluate left-to-right. `&&` and `||` execute the
  right operand only when necessary. Earlier by-value operands and array
  elements are completed before later potentially mutating expressions.
  Array store snapshots the RHS before evaluating the target index. Direct
  array-place reads load the indexed cell after evaluating its index, without
  copying the whole owner. Assignments place resulting values into local IDs,
  not names.
  This stage is **not SSA**. Downstream passes may translate to SSA.

### Checked half-open ranges

`for i:u64 in start..end invariant { P } { body }` is a bounded range,
not implicit iterator dispatch. Every fixed-width integer induction type is
allowed in ordinary pure lowering. Exact endpoint expressions execute
left-to-right once, with each result copied into its own immutable
compiler-private local before the next expression is evaluated. Then a
compiler-controlled mutable counter of the declared type is initialized
from the saved start.
Only the range scope sees the source induction binding; it is read-only
and cannot be exclusively borrowed or redeclared in that same scope.
Nonescaping shared lexical loans remain allowed inside the body and end
before increment. Nested scopes may shadow the induction name; endpoints
use the surrounding scope.

The preheader branches on `saved_start <= saved_end`. A reversed range
bypasses the loop and does not check or assume user invariants. Ordered
ranges (including equal endpoints) enter a header with ordinary proof
obligations `saved_start <= i`, `i <= saved_end`, followed by each user
invariant. This header additionally carries the mathematical decreasing
measure `saved_end - i` and branches to the body only if `i < saved_end`.
Thus equal endpoints still require the initialization proof but execute
no body. No generated bound is assumed without the verifier's normal
invariant initialization and preservation checks.

A live body continuation computes the checked integer successor, emits the
explicit overflow `Fits` check, assigns the private counter, and returns to
the header. Since the counter is source-immutable and the body entered with
`i < saved_end <= TYPE_MAX`, the maximum value itself is never incremented.
A source `return` exits the function directly (no synthesized increment);
ordinary function postcondition proof still applies. There is no hidden
cast, wrapping operation, runtime invariant instruction or new MIR/codec
representation. Ordinary while loop conditions and measures are unchanged.

### Structured loop control

`break;` and `continue;` are executable, unlabeled, valueless statements.
Each targets exactly the innermost lexically enclosing while or range loop.
A break branches directly to the shared loop exit with the state at that
point. It does not evaluate the loop guard again, imply the guard false,
reestablish the invariant or execute a range increment. Code after the loop
must establish its properties for every actual break edge and guard-false
edge, including changed local/borrowed values.

A while continue branches to the original annotated loop header; the
verifier checks invariant preservation and the total function's decreasing
measure exactly as for ordinary fallthrough. A range continue branches
to the one compiler-generated checked increment block, then the original
annotated range header. When the loop has a continue, any normal live
body fallthrough also passes through that block. Break/return paths skip it;
a loop without a live continuation or continue has no synthesized increment.
No source-accessible induction mutation or duplicate step is introduced.

All source block scopes and nonescaping lexical loans end normally on
the outgoing edge. Compiler synthesis happens outside the loop body scope.
Nested loops restore surrounding control targets after lowering; there are
no labels, break values, jumps to arbitrary blocks, or control statements
in specifications. Statements after an unconditional control transfer
in a source block reject, as after a return. Dead but structurally present
conditional branches still undergo type checking. Existing Goto/Branch
terminators express the edges without a new runtime or artifact construct;
the verifier handles loop cutpoint state on actual paths.

## Numeric and specification semantics

* Runtime integers never silently wrap. Every add/subtract/multiply and
  signed negation (except a representable folded negative literal) emits
  `Check(Overflow, Fits(target, exact expression))`. Every division and
  remainder emits a check excluding zero divisors and signed `MIN / -1`
  or `MIN % -1`, with MIN taken from the actual signed width. Every
  executable indexed read or write emits a check for
  `0 <= index && index < length`. Assertions also get a check.
  Check IDs are unique **per function**, monotonically assigned while lowering.
* Preconditions, postconditions, invariants, and measures are typed pure
  expressions, not extra executable instructions. Their integer arithmetic
  is mathematical, but literal constants must still fit their contextual
  width. The proof consumer must check definedness before using
  them, including spec array accesses and quantifier bodies. It must not
  assume an implicit stronger input domain. Division/remainder in specs are
  rejected in this language subset rather than leaving partiality implicit.
* Quantifiers have fresh integer binder IDs and half-open ranges
  `[lower, upper)`. `result` exists only in postconditions. `old(x)` names an
  input's entry value, not its most recent assignment; a local shadow of an
  input cannot be used with `old`.
* CFG reachability is structural here; this stage may conservatively reject
  fallthrough even when a particular precondition makes it infeasible.

## Lexical loans, not a general Rust borrow checker

A let initializer may borrow a **whole, already-initialized local**:
`let r = &x;` or `let r = &mut x;`. The binding is immutable and nonescaping.
The target local must be mutable for an exclusive loan. Shared loans coexist
and allow direct reads, but no writes to the original. An exclusive loan bars
both direct reads and writes. `*r` accesses the target; `*r = v` and
`(*r)[i] = v` require an exclusive loan. All loans end at the end of their
lexical scope, not at their last use. Shadowing the loan's name does not release
it early. No heap, destructors, raw addresses or aliasable value fields exist;
internal array and shared-slice parameter borrowing is described separately below.

The checker substitutes the exact original local ID for each admitted
dereference. This erases the static loan *after* checking its uses; it neither
allocates a second array nor needs backend pointer tracking for local loans.
First-class refs, ref returns, assignment of a ref value, borrows of array elements
or temporaries, and reborrows are rejected. The exported `Ty::Ref` and
`ExprKind::Borrow/Deref/BorrowSlice` variants are emitted only at checked
internal reference boundaries. Unsized first-class values and recursion
are unsupported, not ignored.

Run `cargo test -p rable-mir` for parser-to-MIR regression tests.

## Direct calls with immutable value arguments

Named helper calls may target functions declared anywhere in the same
source program. Parameters must be immutable and passed by value, either
scalar fixed-width integer/bool/unit-enum, bounded owned records, or one-dimensional
arrays of those scalars (0 to 16 elements inclusive), or bounded arrays
of owned records. The signature is capped at 32 flattened ABI words
(one word per scalar, array element, or flattened scalar record leaf). Results may be scalar
or a supported aggregate; an aggregate result counts one additional hidden
ABI word. A called helper must explicitly declare `#[total]`; the verifier must
actually prove termination and contracts before using those contracts.
Function names occupy a separate namespace from locals. The call graph is a
DAG: direct and indirect recursion are rejected even in unreachable branches.
The process entrypoint `main`, unknown/external functions, and calls inside
specifications are not supported. Shared and exclusive fixed-array references
may cross internal call boundaries; nested arrays and unit parameters are unsupported.
Unit results are supported for total internal procedures; no reference results.
A by-value array parameter cannot be mutated or borrowed exclusively. A local array
copy may be mutated independently, leaving the entry parameter unchanged.

Each argument is evaluated and copied to a fresh local in source order before
lowering the next argument. The resulting MIR call writes a fresh typed
destination local; only this value enters the surrounding expression.
Short-circuit expressions execute the call only on the evaluated branch.
Call preconditions and postconditions remain proof-engine obligations.

## Explicit checked integer casts

`cast::<T>(x)` converts an integer to another integer width or signedness
without changing its mathematical value. It is not a truncation, wrapping
operation, or reinterpretation. The operand is evaluated and typed first,
with no contextual type from the destination: `cast::<u8>(255)` begins
with an i64 literal.

Runtime MIR evaluates the operand's own checks before a numbered overflow
guard `Fits(target, operand)`, then materializes a typed `Cast` node.
The guard carries the exact destination type and original source expression;
a source-width arithmetic guard cannot substitute for a narrower cast guard.
In contracts and measures it stays a pure typed Cast node, whose explicit
partiality requires representability in the destination interval. No
noninteger conversion is admitted. Explicit casts are the only way to change
integer widths; array indices still require i64 or u64.

## Nominal owned records

Concrete structs declare one to sixteen distinct fields, each a scalar
integer/bool, fixed scalar array (0..32 elements), fixed record array of
bounded flattened width, or a named owned record. The declaration graph is resolved
before lowering, including unused definitions; cycles and unsupported
fields are rejected. There are at most 1024 concrete nominal declarations,
eight record nodes per nesting path and 1..32 flattened scalar words per
record. Zero-length array fields have zero words and are permitted only
inside a record with other stored words. Named layouts remain distinct even if their field names and types
match. A non-generic record may contain an exact concrete specialization of a
type- or const-generic record. Non-const templates retain their direct-parameter-field
restriction.
A constructor `new Name { field: value, ... }` must initialize each declared
field exactly once. Field expressions get their declared type context;
at runtime each is evaluated and materialized in source order. The typed
record expression then arranges those independent values into declaration
layout order. Projection `value.field` is read-only and carries the checked
field index and exact type into MIR; contracts may project `old(param).field`.

Record storage is by value, so a mutable whole-local replacement changes
neither its previously copied locals nor helper parameters. Nested
projections such as `old(param).inner.x` remain exact typed
declaration-index projections. Helpers may receive immutable records,
counted recursively as one ABI word per scalar leaf within the existing
32-word limit. No implicit layout or type conversion exists. The shared
`Ty::record_layout()` descriptor reports checked immediate field offsets
and widths, total word count and depth; offsets are in private ABI words,
not bytes or host C layout.

For an initialized mutable owned record local, `state.meta.cursor = next;`
and exact subrecord replacement `state.meta = copy;` lower to
`Place::Field { local, path }`, where path contains declaration-order
field indices. Only direct local roots are admitted, never parameters,
borrowed, dereferenced, indexed, or computed bases. The complete exact
scalar/subrecord RHS is snapshotted into a fresh immutable temporary before
the store, including when it reads another field of the same root.
`Ty::record_field_path()` validates the complete record tree and nonempty
path and returns its checked word offset and terminal type; the helper
does not confer permission to mutate a place. No arrays of arrays inside fields, contained sums/references,
whole-record equality or raw pointer writes are admitted.

Scalar array fields participate in the same exact static paths and value
snapshots. Their whole-field replacement uses ordinary `Place::Field`;
a relative indexed assignment `state.inner.data[i] = v;` uses
`Place::FieldIndex { local, path, index }` with the exact field path.
The RHS is snapshotted before evaluating the wide `i64` or `u64` index;
an explicit bounds obligation checks that relative index against the
field length, never the enclosing record's total storage. Direct
`state.inner.data[i]` reads retain the original checked field place until
the index is evaluated; passing or copying `state.inner.data` by value
instead produces an independent array value. The layout descriptor's
array field width is its exact stored element count, and zero-width
fields may have a checked offset equal to the record's end without
admitting any cell access.


## Aggregate helper results

Explicitly total, non-entrypoint helpers may return a bounded owned nominal record or
a one-dimensional fixed scalar array (0..16 elements). The entire helper
signature is validated at declaration even when the helper is uncalled; all
parameters must be immutable and ABI-admitted. A result reserves one extra
word in the 32-word call limit, including an empty array result. Source and
MIR retain value semantics and do not expose this backend-private word
as a pointer.

Every return expression has the declared exact layout and type. Call results
are fresh typed locals, suitable for direct field/index projection, ordinary
copy/reassignment and onward by-value calls. Postconditions can inspect
`result.field` and `result[index]`; the input entry snapshot remains available
through `old(param)`. Uninitialized aggregate construction is impossible.
Aggregate main results, non-total aggregate helpers, unsupported layouts,
and mutable helper parameters reject at lowering.

## Nominal enumerations and exhaustive matches

Non-generic enums declare 1..16 distinct named unit variants, with a unique
nominal name shared across structs, enums and function declarations. A
typed constructor such as `State::Ready` maps to its declaration-order tag;
no integer-to-enum cast or raw tag access exists. Only same-type `==` and
`!=` are admitted. Values can be copied, returned by helpers and compared
in contracts (including `old(param)` and `result`). The process entrypoint
cannot return an enum. Enums occupy one scalar ABI word; nested enum fields,
arrays of enums, references, nested aggregates, and enum quantification are rejected.

A match requires exactly one arm for every variant. The scrutinee is
evaluated once and materialized into an immutable temporary. Arms are tested
in source order with typed enum equality, including the last exhaustive arm.
The unmatched false path is an explicit trapping Unreachable terminator,
which the verifier must establish impossible.
Each arm has its own source scope; only live exits reach the shared
continuation. No unmatched/wildcard fallback or implicit tag coercion exists.

## Bounded owned payload sums

An enum with nonempty *declared payload fields* is a distinct nominal
`Ty::Sum`, not a unit enum. There are 1..16 variants and at most 15 total
declared payload fields, including across alternative variants. A field
may be an integer/bool, a bounded owned record, a flat scalar array or a
one-dimensional bounded array of records. The existing scalar-only sums
retain exactly their previous 16-word maximum including tag. Aggregate
sums admit at most 32 flattened words including the tag; a zero-length
array contributes no words but still counts as a declared field and has
its element layout checked. Recursive/nested sums, contained unit enums,
references and nested arrays remain rejected. Generic sum templates declare only scalar or bound-parameter fields, but
explicit sum specialization admits bounded owned aggregate arguments.

`Ty::sum_layout()` independently validates the closed layout and reports
word widths and absolute word offsets for every immediate variant field.
The tag is word 0. Every variant's fields occupy their own consecutive
flattened slots in declaration order. Inactive scalar leaves use
canonical zero/false representation (recursively within any aggregate)
in later layers. Record layout and nominal identity must be valid even in
inactive variants and zero-length arrays. The structural API is not a
proof of value initialization, tag validity or program behavior.

Explicit `R::V(x, y)` constructors evaluate, typecheck and snapshot the
active arguments left to right with exact declared types, while a unit
variant of the same sum uses bare `R::Empty`. Contract constructors are
pure terms. Same-type sum equality and inequality remain supported only
for scalar payload sums (no implicit aggregate equality). No integer
coercion or raw layout conversion is admitted.

`is_variant(value, R::V)` lowers to an exact tag comparison. A
`payload(value, R::V, 0)` read is typed but partial, represented by
`SumField`. The verifier and interpreter enforce active-tag definedness, and
native lowering retains a tag trap. An aggregate read copies the entire
active value, and supports ordinary owned field/index projection (including
`old`/result specifications). MIR never supplies an unchecked default
payload value for the wrong tag.

An exhaustive sum match binds exactly the declared payload fields into fresh,
immutable locals in that arm only. They are projected after its tag branch
and cannot escape lexical scope. Sum calls use initialized by-value argument
copies, and sum-return helpers must be total and non-main. Their hidden
result word contributes to the same 32-word ABI limit as fixed aggregate
results. No heap, raw pointers, record fields/arrays of sums or reference
borrowing of sums is admitted.


## Explicit scalar and const generic records

A template such as `struct Box<T> { value:T }` is validated independently
even if never instantiated. It may have one to four distinct type parameters
and one to sixteen flat fields, each either a builtin integer/bool or an
exact bound parameter. All concrete uses provide explicit integer/bool type
arguments, such as `Box<i8>` and `new Box<i8> { value:7 }`. No inference,
recursive template expansion, nested
aggregate argument, or implicit type conversion exists.

A deterministic preprocessing pass traverses every source type and term
(including contracts, declarations and dead syntax), instantiates exact
record specializations, and removes unused templates. It rewrites to
ordinary nominal records with injective compiler-only names, e.g.
`__rable_mono_3_Box_i8`: original name length, original name, and ordered
concrete scalar type tokens. Source identifiers using the reserved
`__rable_mono_` prefix are rejected, including when the public lowerer is
given an AST directly. Identical uses reuse a specialization; different
type arguments remain nominally distinct even if a parameter is unused
by the layout. There are at most 256 instantiated specializations, with
bounded preprocessing traversal depth/nodes and normal nominal layout
limits. The existing typed MIR, proof and codegen stages see only these
ordinary concrete records; there is no unchecked generic representation.

Concrete record arguments may also be bounded owned record instances or one-dimensional scalar/record arrays. Each argument, including phantom parameters, must satisfy the ordinary record layout domain; nested arrays, sums, references and recursive records are rejected. Length-delimited aggregate instance names preserve exact nominal identity. Scalar-only names are unchanged.

A record template may also declare explicit u64 const capacity parameters
after the scalar type parameters, with at most four parameters total:
`struct Buffer<T, const N:u64>{data:[T;N],count:u64}`. Uses are
`Buffer<u16,const 4>` or `Buffer<u16,const CAP>`, where `CAP` resolves
through the compile-time immutable constant evaluator to an exact u64.
Literal/alias spellings with the same numerical value instantiate the same
nominal record. Capacity is bounded to 0..32 (even for phantom parameters);
the concrete record must still satisfy the existing positive total
word count, depth, metadata, nominal DAG, and ABI caps.

Const binders scope only record-declaration capacity positions such as
`[T;N]`; they shadow same-spelling global constants there, not the type
namespace. Type and const parameter names cannot duplicate one another.
At use sites, explicit const argument names select declared constants,
not runtime local variables. Module resolution alpha-renames const binders
and resolves global constant aliases before specialization. Const-bearing
templates may contain supported scalar fields, ordinary owned records or
one-dimensional arrays of scalar/bound or concrete owned record elements.
A type-generic record child may use closed owned template type parameters.
Nested const-bearing template applications *within* const-generic
template fields remain unsupported, as do recursive layouts, references,
const arithmetic in argument lists, implicit inference and runtime lengths.

Const-bearing specialization uses the distinct compiler-reserved prefix
`__rable_mono_record_const_<name_length>_<name>_<arg_count>_<kind_tokens>`,
where `t<scalar>` denotes an exact scalar type token and `c<decimal>`
an exact capacity. Names are bounded to 4096 bytes; scalar-only generic
names above remain unchanged. Actual fields are substituted into ordinary
concrete record declarations and admitted by the same layout DAG; if a
scalar record child specialization is discovered, the shared nominal
budget is rechecked. Validation-only generic function traversal produces
no executable instances. There are no new generic MIR types or runtime
slots, and the canonical artifact encoding remains unchanged.

## Generic functions

Generic functions with 1..4 bound type parameters use explicit calls
such as `identity::<i16>(x)` or `identity::<Box<i64>>(record)`. Closed
owned records, enums/sums, scalar arrays of up to 16 elements, and bounded
one-dimensional arrays of records use the ordinary private call ABI. Its
layout checks also apply to phantom arguments. References, slices and
nested arrays cannot be supplied as type arguments. A generic function may use its parameters in
annotations, scalar casts, field types of explicit generic record instances,
and further explicit generic calls. Ordinary non-generic pure callers may
omit type arguments if every type parameter has exact scalar or typed owned record/array evidence from
a direct argument or matching nested non-const record and literal-length array shapes within the existing layout budgets, as described in the [guide](../../docs/guide.md#generic-functions). A top-level
formal array with a const binder may additionally infer its canonical length;
all type and const witnesses must match exactly. An unannotated local
also carries evidence from an exact scalar initializer, known variable
alias, resolved record constructor, or the declared Copy result of a direct
call to a non-generic pure function; this does not add a type annotation
to the source let or bypass ordinary type checking.
The elaborator selects the same concrete specialization as an explicit call.
No implicit conversion, return-context inference, or generic `main` is added;
declared static trait bounds still apply.

The preprocessing pass checks every template structurally, including
unused ones: declaration and binding names, type argument references,
generic call arities, constructor references and lexical scopes. It does
not prove a universal theorem about unused templates. Concrete instances
are discovered in deterministic source traversal order and reserved on a
bounded worklist before expanding bodies. Each instance name is injective,
e.g. `__rable_mono_fn_8_identity_i16`; at most 256 concrete function instances
are generated independently of the generic nominal instance cap. A repeated specialization
reuses its single name. All expanded calls are ordinary typed calls, so the
existing cycle check rejects direct or mutual recursion. Each concrete body
is independently typechecked and its contracts independently verified;
a failing concrete type or proof is not rescued by another passing instance.

Generated names are compiler-owned and are forbidden as source identifiers
and external freestanding entry names. Generic helpers can be reached only
through concrete, ordinary source wrappers.

## Checked lexical slices

A borrowed range such as `let s: &[i64] = &data[low..high];` or
`let s = &mut data[low..high];` aliases an existing one-dimensional owned
scalar array. The compiler snapshots the two `u64` bounds in left-to-right
order, establishes `low <= high <= data.len()` and materializes the checked
length. The lexical slice binding records only the owner ID and immutable
offset/length local IDs; no reference-valued runtime slot, copied array or
heap allocation is introduced.

Shared/exclusive conflicts reserve the whole backing owner conservatively,
even when two ranges appear disjoint. Hiding a binding by shadowing does not
end a loan. An exclusive slice allows interior writes through its own
indexing syntax; a shared slice does not. Direct owner accesses follow the
existing whole-loan conflict rule, and ordinary access is restored at the
owner loan's lexical scope end. Slices cannot be moved, returned, passed,
reborrowed, assigned or dereferenced as whole values.

A runtime read or write establishes the dynamic `index < length` bound,
checked `start + index`, then the backing-array bound, before using an
ordinary MIR index into the original owner. Indexes and bounds require
u64 (contextual literals are accepted). In invariants and specifications
the partial `SliceIndex` expression references that same owner and the
captured offset/length. The proof and reference semantics must independently
check the view extent and dynamic index; native code never executes this
specification-only node. Empty slices at valid endpoints are permitted.

## Internal fixed-array references

A total, internal helper may declare an immutable binding `r: &[T; N]`
for a one-dimensional scalar array of length 0..256. Such a helper has a
normal callable signature within the flattened 32-word cap; its reference
uses one ABI word. The caller may pass a direct shared borrow of a live
owned local, a live shared whole-array lexical loan, or forward an existing
shared reference parameter. Shared ownership conflict checks remain
conservative over the whole owner. No dynamic slice argument, temporary address, reborrow, reference-valued
result or external entry parameter is admitted. An exclusive reference
`r: &mut [T; N]` grants bounded referent mutation, not reassignment of the
reference binding.

The MIR call argument is exactly a typed `Borrow` of the owned local or
the forwarded reference parameter local. No reference-valued temporaries
are created. Reading `(*r)[i]` or `(*r).len()` uses the typed array
`Deref` expression; `old(*r)` in a postcondition dereferences the immutable
entry snapshot. Explicit copying `*r` is an ordinary array value copy,
subject to existing value ABI limits. The private native ABI and independent reference model must preserve the
borrow lifetime invariant. Shared references remain read-only, and no
first-class pointer operations are admitted.

## Exclusive array reference effects

An exclusive fixed-array parameter `r: &mut [T; N]` permits indexed
referent stores `(*r)[i] = value`. MIR uses the explicit
`Place::DerefIndex` after the ordinary checked backing-array index;
the reference parameter binding remains immutable. Whole-reference
stores, casts, shared/exclusive coercions, slices as fixed-array reference arguments,
reference returns, first-class pointers and external entry references
remain unsupported. `old(*r)` denotes the entry referent snapshot while
`(*r)[i]` denotes the current referent, including updated post-state.

Call actuals are lowered left-to-right. Each reference origin is reserved
as soon as its actual is resolved, through all later expressions and
nested calls; duplicate shared origins are allowed but any mutable
conflict rejects. Direct owner accesses and lexical or parameter
dereferences consult the pending reservation stack. An exclusive lexical
loan authorizes its own matching transfer once, and resumes access after
the call. Ordinary value arguments are materialized immediately, including
array copies, before later mutating calls. The compiler does not silently
reinterpret an earlier value as the updated referent.

The MIR call's observable write footprint is each exclusive actual origin,
either a checked `Borrow` of an owned array or a forwarded reference
parameter. Proof and reference semantics must apply those effects to the
caller and include them in loop havoc, preserving separately the old
entry values. Exact effects follow from the admitted callee postconditions;
the borrow checker does not manufacture an unstated postcondition.

## Internal dynamic slice reference parameters

A total internal helper may declare an immutable parameter `r: &[T]` or `r: &mut [T]`,
where `T` is a fixed-width integer or bool. It consumes two words in
the private callable ABI. Only exclusive references permit referent mutation. The reference binding is immutable and
the inferred unsized referent itself is not a value or local slot.
Only `(*r)[i]` (exact `u64` index), exclusive indexed stores, and `(*r).len()` are allowed,
including `old(*r)` as their base inside ensures. Runtime indexing emits
an explicit relative bound `i < Len(Deref(r))` before the cell load or relative store. Stores complete the RHS value before
evaluating an effectful index, then write `Place::DerefIndex`.

Callers must use an existing checked lexical slice of the exact mode, a direct
range borrow `&data[start..end]` or `&mut data[start..end]`, or forward an
exact slice parameter. Exclusive borrows require a mutable owner. Direct bounds evaluate once left-to-right and are captured in
immutable locals; a checked ordered extent and checked subtraction yield
the length. The backing array is at most 256 scalar cells and the ABI
additionally requires a proof of length <= 64 (the current proof-resource
profile). Lexical slices outside the parameter ABI retain their existing
range rules. The exact owner/start/length is expressed by `BorrowSlice`
only as an immediate call argument, and its whole owner is reserved
against conflicting accesses until the call returns. Only shared/shared
aliases are permitted, even when two exclusive ranges would be disjoint. No implicit whole-array
coercion, shared/exclusive conversion, reborrow, unsized copy, pointer
operation, external entry reference, or reference result is permitted.
## Source module resolution

`resolve_modules(&[ModuleUnit])` is a pure AST pass before generic
specialization and typed lowering. Every unit has an explicit module path
(root is empty), parsed module file and checked virtual byte offset. The
resolver validates the declared tree, creates deterministic declaration
catalogs and imports only actual declarations with correct visibility.
Imports cannot overwrite declarations, child-module names or prior aliases.
No implicit imports or alias re-exports exist. Qualified enum constructors
use the local enum name or imported alias.

Child declarations receive injective length-delimited internal names
(`__rable_module_` is reserved for source identifiers); root names are
unchanged. All types, generic arguments, constructors, helper calls,
patterns and contracts are rewritten using the same scoped catalog.
Local variables, fields, variant names and bound generic type parameters
retain their original identity. All AST spans are shifted, including
nested expression/statement/arm spans, with checked arithmetic.
The resolver neither opens files nor bypasses the verifier; it retains all
declarations for ordinary concrete lowering and verification.

## Explicit owned generic sums

Generic enum declarations use one to four distinct type parameters:
`enum Option<T>{None,Some(T)}` or `enum Result<T,E>{Ok(T),Err(E)}`.
Payload fields in the template are built-in integer/bool or exact bound
parameters. Valid templates need not be instantiated; a malformed template
(e.g. recursive fields, nested arrays of bound parameters, references) is
rejected even when unused. A concrete instance can substitute a scalar,
bounded owned record (including scalar- or const-generic record specialization), or
bounded one-dimensional scalar/record array. Generic record/function *type*
arguments remain scalar (records may also accept const capacities), but scalar substitution can
resolve an owned generic sum in a concrete function body or result type.
No nested sum argument, reference, unit type, recursive type application,
implicit generic inference or unrestricted polymorphism is admitted.

All generic enum paths have explicit type arguments, for example
`Option::<i64>::None`, `Option::<Handle<u16>>::Some(h)`,
`payload(value,Option::<[u16;CAP]>::Some,0)` and
`match r { Result::<Handle<u16>,bool>::Ok(h) => {...}, Result::<Handle<u16>,bool>::Err(flag) => {...} }`.
The same syntax works with imported enum/record/constant aliases and scalar
parameters inside generic function contracts and bodies. Array capacity is
resolved to an exact checked u64 value before mangling.

Concrete specialization preserves historical scalar-only names
`__rable_mono_enum_<length>_<name>_<scalar_args>`. A specialization containing
any aggregate argument has the distinct prefix and structural encoding
`__rable_mono_enum_agg_<name_length>_<name>_<arg_count>_<token_length>_<token>...`.
Each token is the existing scalar spelling, `r<canonical_name_length>_<canonical_name>`
for a resolved record, or `a<array_length>_<element_token_length>_<element_token>`
for a one-dimensional array. All lengths are canonical decimal ASCII byte
counts (the array length is an element count). This encoding uses no hash,
and aggregate generated names are bounded to 4096 bytes. Length delimiters,
type tags and compiler-reserved prefixes distinguish exact canonical names,
array lengths (including zero), scalar signedness and argument order.
Module aliases resolve before encoding; same-layout distinct declarations
and different concrete record specializations remain nominally distinct.

Every actual non-scalar argument is checked against the resolved bounded
record catalog, including phantom parameters that never appear in a payload.
The generated concrete enum then passes the same `Ty::sum_layout()` checks
and private ABI limits as any other nominal sum. Unused generic function
validation uses scalar placeholders only for structural traversal, producing
neither executable instances nor proof evidence. All actual instances undergo
typed lowering and proof admission. No generic path remains in MIR, and
the canonical codec needs no new variant.

Record and enum specializations together share the existing
256-nominal-instance budget; function specialization has its own existing
256-instance budget. These are compiler preprocessing bounds, not runtime
allocation or proof claims.

## Checked scalar freestanding entry selection

`freestanding_scalar_entry(program, name)` selects a distinct external
signature policy, leaving the parameterless `freestanding_entry` policy
unchanged. The chosen ordinary source-named root function is unique, has
explicit total and verified attributes, has 0..8 immutable parameters of
integer/bool types, and returns an integer, bool or unit. Parameter local
indices must exist and be unique; their vector order defines argument
order. Only empty or literal-true, correctly typed preconditions are
admitted, and the entry block must exist. Generated nominal or module
names and aggregate/reference arguments are not external entries.

This selector does not itself produce a wrapper, decode machine-word
transport or prove the body. The separate backend and admitted proof path
must enforce those requirements before publishing any executable object.
## Exact fixed-width bitwise expressions

`&`, `|`, `^` and unary `~` operate on a declared fixed-width
integer word; binary operands have the exact same integer width and
signedness, and the result has that same type. Boolean `!` and
short-circuit `&&`/`||` stay distinct. Shifts require a separate exact
`u64` count, independent of the left operand type. Unsuffixed literals
receive normal contextual typing, with no silent promotion. Runtime
`<<`/`>>` lower to a materialized typed expression after a numbered
`Check(Shift, count < declared_width)`. The finite-word left shift
truncates the high bits, signed right shift is arithmetic, and unsigned
right shift is logical; these are not wrapping versions of ordinary
checked arithmetic.

Specification bitwise nodes remain explicit typed expressions rather
than executable checks. The proof layer must establish representability
of mathematical operands and nonnegative count below width before
interpreting the finite word, even if an earlier mathematical expression
has exceeded the declared integer range. Runtime bitwise operations do
not emit unrelated arithmetic overflow checks; ordinary addition,
subtraction, multiplication, division and casts retain their existing
checked behavior. Earlier by-value operands are materialized as needed
before later effectful expressions.

## Canonical MIR artifacts

`encode_program(&Program)` and `decode_program(&[u8])` expose the
bounded version-1 structural codec documented in [ARTIFACT.md](ARTIFACT.md).
The exact ordered program, types, expressions, places, checks and spans
roundtrip without relying on Debug or host enum layout. Decoding is not
proof admission; all executable use must independently verify the decoded
program. No admitted verifier token is serialized.

## Typed compile-time constants and named capacities

A top-level `const CAPACITY:u64 = 8;` names an immutable scalar integer
or bool value, not a local storage slot, pointer or mutable global.
References to constants in expressions have the exact declared type;
there is no implicit width conversion. All declarations, including
unused ones, are evaluated in a deterministic bounded dependency graph.
Forward references are admitted and cycles rejected, including a
reference occurring only in an inactive Boolean arm. Inactive arms are
still type checked and their referenced declarations evaluated, but
partial operations in the arm itself are not executed.

Compile-time arithmetic uses the same checked fixed-width runtime
semantics, including overflow, division/remainder guards, checked
integer casts, finite-word bitwise operators and exact u64 shift counts.
There are at most 4096 declarations, 200,000 evaluation/hint nodes and
128 combined expression/dependency depth. All constant expression
diagnostics identify the declaration and retain the offending source span.

Lexical value bindings shadow a constant in ordinary expressions,
including parameters, match and quantified binders; let initializers
see the previous scope. Named length syntax `[T; CAPACITY]` instead
always resolves in the constant namespace and requires an exact u64
value convertible to a host length before applying existing array/layout
bounds. Module constants participate in ordinary declaration/import
visibility and conflicts; even root constant identities are compiler
renamed to avoid capture when imported under an alias.

Typed constant values are substituted into existing literal MIR and
named capacities into existing fixed-array types before verification.
Constants are not themselves first-class runtime storage: assignment,
borrowing and addressing are unsupported. No new canonical MIR artifact
tag or proof assumption is needed.

## Bounded owned record arrays

A one-dimensional `[Slot; CAP]` stores exact owned nominal record elements,
including an explicitly specialized scalar- or const-generic record. Arrays may be
standalone values or fields of another owned record, and records within
an array can themselves contain bounded record arrays through the same
nonrecursive nominal DAG. `Ty::owned_record_array_layout()` returns the
exact length, element stride in private ABI words, total checked product
and record depth. Length and flattened width are each at most 32; every
element layout is checked even when the length is zero, and record depth
is at most eight. Every nonempty record still requires at least one stored
word. Expanded nominal type metadata is independently capped at 16,384
structural nodes per layout and 200,000 total resolved catalog nodes to
bound zero-width declaration expansion before cloning child trees.

Element reads yield independent owned record snapshots. A whole element
store `slots[i] = replacement;` or
`table.slots[i] = replacement;` uses the ordinary checked
`Place::Index` or `Place::FieldIndex`, exact nominal type and a complete
RHS snapshot before the relative array index is evaluated. The explicit
bound is against array length, not physical parent words; the proof and
native backend must separately preserve the exact element stride/frame.
Whole array copies and exact by-value helper ABI arguments/results are
admitted, including empty arrays with valid element types. The existing
32-word callable limit includes the hidden aggregate result word, and
the prior scalar-array argument cap is unchanged.

Record-array parameters are immutable, including standalone declarations;
create a mutable owned local copy to update elements. No references or
slices of record elements, nested arrays of record arrays, arrays of sums,
array equality, or partial dynamic field assignment such as
`slots[i].value = v;` are admitted. Existing nested local scalar arrays
retain their previous restrictions. No new MIR artifact tags are needed.

## Shared owned-reference normalization

In the pure profile, a shared reference to a closed bounded record or
one-dimensional record array is an immutable value snapshot in MIR.
The frontend binds its source parameter as `SnapshotRef` rather than an
owned variable. Dereferencing and entry-state dereferencing select the
snapshot, and forwarding requires an exact source shared-reference
binding, a matching lexical shared loan or an explicit shared borrow of
a whole owned local. Direct access to the source reference as a value
is rejected. The original owner is reserved for the call during
left-to-right argument evaluation. Lexical loans protect that original
owner until the end of scope; shared loans can coexist. Existing record
value ABI width checks, old-value semantics, call admission and native
value copies apply unchanged. No general lifetime inference, exclusive
record-reference ABI, pointer identity, escape, reborrow, heap references
or external raw pointer access are implemented by this normalization.

## Exclusive owned reference procedures

The pure frontend supports a restricted in/out procedure: a total helper
with source result unit and exactly one reference parameter of type
`&mut Record` or `&mut [Record; N]`; all other parameters are owned values.
It normalizes that parameter into a checked immutable input and a
mutable internal local, with the final complete local as a hidden owned
result. Source `requires` reads the input; `old(*p)` selects the entry
snapshot; `ensures` reads the hidden result at each normal return.
The ordinary aggregate-result proof and private ABI (including the hidden
result word) check this lowered signature. The original source result
remains unit, not the aggregate.

The caller supplies an explicit mutable whole-local borrow or forwards
the exact exclusive procedure parameter. Reserve the actual source
owner before evaluating later arguments, take its immutable input
snapshot, and write the complete certified owned output back before the
next source expression. Shared loans, direct reads through the reserved
place, conflicting nested calls and mismatched nominal types are
rejected. Field and record-array element **updates through the admitted
parameter** can use existing typed local paths, not arbitrary pointers.
Return, forward calls and fallthrough restore the same source owner;
proof admission uses ordinary concrete contract checking, so an
unproved preservation claim cannot authorize emission.

No arbitrary output tuple, two mutable aggregates, other simultaneous
reference parameters, exclusive lexical aggregate loans, reborrowing,
field references, pointer identity, external ABI, heap or unwinding is
admitted by this profile. Copy-in/copy-out relies on the isolated pure
source semantics, not unrestricted Rust reference equivalence.
