# Pure value methods (design proposal)

The local and ordinary module-visible copy-record profiles are implemented
(see the [guide](guide.md#copy-value-record-methods) and
[module resolution](module-visible-value-methods-design.md)).
Scalar extensions and typed expression receivers remain future work.
The project compiler elaborates typed local receivers after canonical
module resolution, using collision-checked ordinary symbols that are not
exposed as source-level free functions. Standalone AST parsing still
elaborates its closed file-local profile before module resolution. Methods
should be ordinary statically resolved functions whose
first argument is a copied value. The proposal does not add ownership
rules, references, lifetimes, traits, dispatch tables, effects, unsafe code,
or new proof assumptions.

## The first profile

Illustrative source for the initial local profile:

```rust
struct Point { x: i16, y: i16 }

impl Point {
    #[verified]
    #[total]
    fn sum(self: Point) -> i16
        requires { -100 <= self.x && self.x <= 100 }
        requires { -100 <= self.y && self.y <= 100 }
        ensures { result == old(self).x + old(self).y }
    {
        return self.x + self.y;
    }

    #[verified]
    #[total]
    fn replace_x(self: Point, x: i16) -> Point
        ensures { result.x == x && result.y == old(self).y }
    {
        return new Point { x, y: self.y };
    }
}

#[verified]
fn main() -> i16 ensures { result == 12 } {
    let point: Point = new Point { x: 5, y: 7 };
    return point.sum();
}
```

A method declaration must have an immutable first parameter named `self`
with an explicit type identical to the surrounding `impl` receiver type.
There is no implicit `Self` type, autoref, autoderef or mutable receiver.
The receiver must be a fixed-width integer, bool or an admitted concrete,
nongeneric owned record. Other parameters and the result are restricted to
these ordinary copied types (and unit result). The ordinary limits on record
layout, argument word counts, return values, explicit totality, supported
expressions and function calls remain in force. A copied receiver remains
available unchanged in the caller; a returned record is a separate value.

A record method belongs to its record declaration's module and cannot be
added to another module's record. Permit scalar methods as local extensions
only: e.g. `impl u16 { #[total] fn low(self: u16) -> u16 { return self; } }`.
Scalar extensions belong to their declaring module, are not exported, and
are not looked up in other modules. These restrictions avoid coherence
ambiguities without introducing traits or a global extension registry.

Phase one accepts a receiver that is an ordinary statically typed local
binding or parameter. A later phase may accept typed record constructors,
call results, fields and other supported copy-valued expressions, including
chains, provided resolution does not evaluate the receiver. Untyped literal
receivers and expressions without a unique type hint require an explicit
type annotation on a local. No inference of generic receiver types or
specialization on type arguments is introduced. Generic methods, methods on
sums, arrays, slices or heap owners and calls on references are deferred.

## Current integration points

- `compiler/rable-syntax/src/parser.rs`: top-level declarations are parsed by
  `module_file`; `func` parses ordinary attributes, parameters, contracts
  and bodies. Postfix parsing in `prefix` currently recognizes field
  projection and reserved `.len()`. A user method `p.x()` is currently a
  parser error (documented by the syntax tests).
- `compiler/rable-syntax/src/lib.rs`: `Function`, `Program` and `ModuleFile`
  separate function declarations and source visibility. `ExprKind::Call`
  and `Field` are distinct. A method needs a distinct source expression
  until receiver resolution; treating every `.m()` as a free function
  name in the parser loses its receiver identity.
- `compiler/rable-mir/src/modules.rs`: `resolve_modules` resolves source
  names, imports, visibility and spans to canonical declarations. The CLI
  invokes it even for a single-file project. `rable_mir::lower` also accepts
  a standalone AST. Both entry paths must have the same method rules.
- `compiler/rable-mir/src/lower/mono.rs`: specialization preprocesses and
  validates the entire program, including unused generic templates. Method
  metadata must be processed here, not dropped while walking ordinary
  expressions.
- `compiler/rable-mir/src/lower/expr.rs`: `Builder::hint` is a read-only
  type hint, not an evaluator, and `Builder::expr` enforces expected types.
  Receiver inspection must not create statements or duplicate evaluation.
- `compiler/rable-mir/src/lower/calls.rs`: `Builder::call` checks the mode,
  callee, totality, parameter/result types and argument count, then
  materializes actuals left to right and emits ordinary MIR
  `Statement::Call`. `acyclic` checks the resulting complete graph.
  `lower_concrete` in `lower/mod.rs` builds the nominal catalog and concrete
  declaration map before lowering function bodies.

## Resolution and lowering

1. Parse an inherent `impl` block for a concrete type and its list of
   ordinary functions. Parse postfix `receiver.method(args)` separately
   from `receiver.field`. Keep the method name's exact span as well as the
   full expression span. Reuse existing parser nesting/token limits.
2. Collect all impl declarations before resolving calls. Use a typed
   method key: (canonical nominal record ID, method name), or (declaring
   module ID, exact scalar type, method name) for scalar extensions. Reject
   duplicates even across multiple impl blocks. No search of overload
   candidates, no fallback to a similarly named free function, and no
   layout-based type matching. Resolve record names using existing
   module aliases; two identically spelled types from different modules
   never share a method table.
3. Preserve the source module of each method call through module flattening
   and monomorphization. Private record methods are callable only from
   their declaration module; a `pub fn` method on a public record can be
   selected on a visible value of that record type from another module.
   Method names are not importable free functions. A public method on a
   private record, a public scalar extension, or an impl for an imported
   record is rejected. Standalone AST lowering uses the root namespace.
4. Materialize each valid method as an ordinary synthetic function
   declaration with `self` as its first formal parameter, preserving its
   body, contracts, attributes, and source spans. Generate an injective
   internal symbol derived from the typed key using the existing reserved
   compiler namespace strategy and length-prefixed components, not string
   concatenation of unqualified user names. Insert generated names after
   source-identifier validation; ensure users cannot address these symbols
   with a raw ordinary call. A method named `main` must not become an entry
   symbol; for the first profile reject that name altogether. Any diagnostic
   involving a generated identity should display the original type, method
   name and span where available.
5. At a method call, determine the exact receiver type without evaluating
   its expression. Locate the method by the typed key, check visibility
   and call mode, then lower using the normal call machinery with actuals
   `[receiver, arg1, ...]`. Do not implement a second call ABI or directly
   emit a call bypassing validation. If no unique type hint exists, ask for
   a typed local rather than selecting a default overload. For ordinary
   expression receivers, materialize the receiver before the first
   explicit argument using the existing argument evaluation loop.
6. Existing call lowering, call graph validation, contract substitution,
   totality checks, interpreter and backend handle the resulting ordinary
   functions and calls. Methods are not callable in pure specification
   expressions, just as ordinary function calls are not currently admitted
   there. The proposed feature does not replace failed or unknown proof
   results with success. Every generated method function, even an unused
   one, must pass the same admission checks as a free function.

Informally the runtime call `point.sum()` becomes
`point_sum(point)`, where `point_sum` denotes a generated internal
symbol, not a source-level name. The method body is precisely the ordinary
function body with the same typed parameters and contracts. This is a
design rationale for reusing existing semantics; it is not a theorem about
the compiler, verifier or backend.

## Compatibility and diagnostics

Keep `impl` contextual at top-level declaration positions and `self`
contextual as the first parameter of a method rather than globally reserving
otherwise legal identifiers; ordinary functions and variables can retain
these names. `p.x` remains field projection, and a field may share a name
with a method because the parentheses disambiguate. Reserved accessor
spellings (`len`, `payload`, `is_variant`) are not user method names.
Existing `.len()` behavior, including its type checks, is unchanged.
Record initializers, shorthand fields, enum constructors and free functions
keep their existing grammar. Associated calls such as `Point::sum(p)`
are not part of this proposal; existing qualified-call and enum syntax
continues to mean what it does today.

Distinguish unknown method on a known type, missing receiver type, duplicate
method, impl outside its declaration module, inaccessible private method,
wrong receiver, non-total declaration, unsupported receiver/parameter/result,
wrong arity and ordinary argument mismatch. Preserve exact offending source
spans, including child-file offsets. Direct and mutual recursive method
calls use the existing call-cycle diagnostic. AST visitors in specialized
source profiles must explicitly reject new impl declarations and method
expressions until they are supported; they must never omit them, reinterpret
them as an existing operation, or admit a source that ordinary lowering
rejects. Update direct AST construction tests and exhaustive walkers in
syntax, module resolution, monomorphization and alternate source profiles
before parser admission is enabled.

## Incremental milestones and acceptance tests

1. **Parser and explicit rejection.** AST nodes, contextual syntax,
   source spans and grammar limits; all other source profiles reject method
   syntax with a clear unsupported-feature diagnostic. Tests cover malformed
   impl blocks and receiver parameters, projection vs method vs `.len()`,
   and prior identifier/initializer/enum syntax.
2. **Concrete local receivers.** Catalog validation, synthetic function
   declarations, private calls on immutable scalar/record values and
   materialization through ordinary lowering. Tests compare explicit
   free-function programs with method equivalents at the typed MIR level
   (normalize generated function identities and source spans only).
   Multiple methods with the same spelling but distinct receiver types
   resolve independently. Verify unknown method, mismatched type, wrong
   arity, absent `#[total]`, duplicate and recursive declarations fail.
3. **Project resolution.** Test two modules declaring the same record name,
   imports under different aliases, private/public access, no cross-module
   scalar extension lookup and forbidden foreign impl declarations.
   Confirm useful child-file diagnostics and order-independent identity
   resolution. Reject synthetic symbol collisions or direct user references
   to generated functions. Support the same rules through `lower(parse(...))`
   and the CLI project loader.
4. **Typed expression receivers.** Only expand calls that can use the same
   unambiguous exact type lookup. Instrument MIR fixtures to confirm
   `make_point().method(arg())` evaluates each subexpression exactly once,
   receiver first; chaining preserves the computed type. Verify multiple
   receiver copies remain independent, nested records keep layout, scalar
   overflow and existing aggregate ABI limits remain unchanged.
5. **End-to-end gate.** Test a verified point client with immutable copy
   behavior and a scalar receiver boundary value, plus a deliberately false
   postcondition and a call outside the method's precondition. Require
   successful ordinary verification, independent MIR execution, decoded
   x86 model comparison and native Linux ELF result for the valid fixture;
   require rejection and no ELF for the invalid examples. Run existing
   workspace tests, rustfmt, Clippy and relevant CI checks using the
   configured guarded build setup. No method is released through an alternate
   compiler command until that command uses the same admitted lowering.

No changes to the verifier, ownership model, runtime or backend are necessary
for the initial copied-value profile. Adding method syntax must not be used
to claim broader language support, type-theoretic soundness or proof of
native equivalence outside the actual validation scope.
