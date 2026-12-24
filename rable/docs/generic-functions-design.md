# Explicit generic functions

The explicit bounded const-function extension is described in the
[const-generic function design](const-generic-functions-design.md) and
[language guide](guide.md#bounded-const-generic-functions). The design
below records the earlier type-only phases.

The original scalar design below documents the first implementation. Stage 1
also accepts explicitly selected closed owned values in the ordinary private
function ABI: nominal records, enums/sums, scalar arrays of up to 16 elements
and bounded one-dimensional arrays of records. Closed array and nominal
arguments use length-delimited keys; scalar-only instance names are unchanged.
Constant array capacities resolve before keying. Phantom arguments pass the
same layout checks as used arguments. An instance still owes all ordinary
typing, totality and contract checks; references and unsized slices are not
type arguments. Substituting an aggregate for a scalar-only record parameter
is rejected; function support does not widen record or sum field layout rules.

## Phase 15 (historical): explicitly monomorphized scalar-parameter generic functions

Generic `fn identity<T>(x:T)->T`, `fn make<T>(x:T)->Box<T>`, `fn swap<A,B>(p:Pair<A,B>)->Pair<B,A>`. Explicit source call `identity::<i16>(x)`, no type inference, overloads, trait system or implicit conversions. Bound type arguments fixed scalar integers/bool only, 1..4 distinct params. Generic template cannot be `main` or exported freestanding entry; caller supplies a concrete wrapper. Generic enum remains excluded. Each used concrete function instance goes through ordinary MIR and contract proof independently (not a universal generic theorem). Templates validate name/type parameter/structural references even if unused; full operation typechecking is on used concrete instantiations. No claim all unused template bodies are type-correct for every type.

Syntax AST `ExprKind::GenericCall { name:String, type_args:Vec<Type>, args:Vec<Expr> }` and parser `f::<T>(...)` distinguishes existing qualified calls and explicit enum constructor paths. Reject missing/empty angle/type args, wrong arity, generic args on non-generic function, unknown type param, non-scalar/nested concrete arguments; preserve ordinary `Call`. Type argument syntax inside generic template can name its bound scalar parameter. Source reserves `__rable_mono_`; name mangle injective e.g. `__rable_mono_fn_{len}_{Name}_{type...}`. Existing nominal record prefix distinct. Source references to generated internal names prohibited. At most 256 instantiated functions (in addition to 256 record instances) and bounded preprocessing depth/nodes/work. Resolve all concrete ordinary function bodies/contract types and explicit generic call graph, including dead syntax. Generic calls only Runtime (existing no calls in contracts).

MIR preprocessing expands concrete record and function instances deterministically. Keep lexical generic substitution map, substitute every annotated type (params/result, locals, quantifier binders, cast targets, record type args, generic call type args) then reuse existing record instantiation. Reserve discovered function instance name before recursively processing its body; stable worklist/dedup and limits prevent infinite expansion; any actual recursion/mutual cycle rejected by existing typed call graph. Name collision checks across nominal records/generic functions. Generic functions may call other generic instances with explicit type args, including fixed type and bound parameter; concrete function can use `Box<T>` and return by value via existing ABI. Mangled output contains no uninstantiated generic types/calls; proof and codegen see concrete ordinary functions. No general trait constraints yet, numeric ops fail on Bool instantiation, even if a different int instantiation works. Use ordinary source spans from template for diagnostics, document generated function names may appear in trace, not misrepresent generic proofs.

Independent logic/backend/semantics audits use concrete named instances, field/overflow witnesses, helper graph, ABI, typed identity/copy; tests compile and run real native for signed/unsigned/Bool identity, swapped Pair, nested explicit generic call chain, fixed aggregate result, cast from bound scalar type if allowed, all boundary types, wrong type args and mismatched nominal. Verify exact bad instance is rejected even alongside good one; unused template structural validation, concrete recursive specialization fails, non-total generic helper called fails, no mangled prefix collisions. CLI examples+docs; syntax/MIR own preprocessing. Branch/worktree per agent from common interface base; lightweight review ordinary modules, strict proof/codegen boundary, full CI before main.
