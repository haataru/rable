# Methods on generic copy-valued records

Status: the first scalar/const receiver profile is implemented for ordinary
project compilation. See [copy-value record methods](guide.md#copy-value-record-methods).
It elaborates to an existing explicitly specialized function, not a new
verification or calling convention. Symbolic forwarding from generic callers
and method bodies is implemented through ordinary specialization. Aggregate receiver arguments and other
more general domains remain unsupported.

## Surface profile

Surface example:

```rust
pub struct Buffer<T,const N:u64> {
    data:[T;N], used:u64
}

impl<T,const N:u64> Buffer<T,const N> {
    #[verified]
    #[total]
    pub fn capacity(self:Buffer<T,const N>) -> u64
        ensures { result == N }
    {
        return N;
    }

    #[verified]
    #[total]
    pub fn peek(self:Buffer<T,const N>, i:u64) -> T
        requires { i < self.used && self.used <= N }
        ensures { result == old(self).data[i] }
    {
        return self.data[i];
    }
}
```

A client explicitly annotates its receiver, for example
`let b:Buffer<u16,const 4> = new Buffer<u16,const 4>{...};`, then calls
`b.peek(0)`. The type and capacity arguments come solely from that existing
annotation, not from inference over ordinary argument values, layouts,
contracts or the expected result type.

The first coherent implementation should admit scalar type arguments
(fixed-width integers and bool), including const-only records and mixed
type/const binders. Later extend to the already admitted closed bounded
record/array argument domain, with explicit tests for copied aggregate
returns and unsupported concrete equality. Do not silently widen the
current method parameter/result domain by accepting every nominal type.
The existing generic record and generic function specialization restrictions
remain mandatory even for phantom arguments, zero capacities and unused
declarations. In particular capacities are exact-u64 compile-time values
in 0..=32, binders are type-first then const, with 1..=4 total; layout and
flattened ABI limits remain unchanged.

An impl declares exactly the type/const parameter arity and kinds of its
own record template, and its target arguments must repeat those impl
binders in positional order. Impl binder names may differ from the
record declaration's names. Reject duplicate binders, capture of the
record name by a binder, incorrect binder kind/order, missing/repeated
target arguments and partially specialized impls such as
`impl Buffer<u8,const 4>`. The method's first parameter remains immutable
and explicit `self:Buffer<T,const N>`, identical to the impl target.
The method-local type extension accepts an explicit `fn pick<U>` in an
unbounded impl, with call syntax `value.pick::<u16>(...)`. The receiver's
binders are a distinct prefix of the types in the canonical function
template; the method's local type binders follow that prefix. All const
binders remain owner consts and follow the complete type argument list.
Receiver validation compares only the owner binders; call validation checks
exact arity and kinds independently for each group. Explicit method-local
arguments are resolved in the caller, with the same scalar-only check
applied again after substitution. The combined generic parameter limit is
four. No inference, local const or trait bounds, or mixed bounded impl and
method-local parameters are admitted. Existing calls without local type
arguments use the old syntax.

No overloads, reference receivers,
temporary receivers, scalar extensions, implicit lifetime/effect changes
or public methods on private records. The same template cannot declare two
methods of the same name, even in differently spelled impl blocks.

## Existing machinery to reuse

- Syntax `parser.rs::bounded_generics`, `type_arguments` and
  `generic_argument` already implement the explicit type/const grammar
  and `Type::ConstArg` marker. Extend the raw impl node, not the ordinary
  call or declaration grammar.
- `modules.rs::generic_names`, `const_generic_names` and `typ` already
  rewrite bound names, canonical record names, and named const arguments
  without capturing imported aliases or runtime locals. An inherent impl
  registers only against the defining module's own record symbol.
- The current shared `methods.rs` elaborator tracks explicit lexical
  types, resolves the canonical record/method key, validates visibility and
  replaces `MethodCall` with an ordinary `Call`. It currently rejects
  every receiver with nonempty type arguments and excludes generic
  functions from method call sites.
- `lower/mono.rs::generic_call` validates explicit type/const argument
  count and kind, substitutes types, normalizes exact const capacities,
  checks arity, and schedules ordinary function specializations.
  `function_instance_name` length-frames the template identity, owned
  type tokens and normalized const capacities. `record_instance`
  separately generates the existing canonical specialized record identity.
  The concrete call checker compares the actual record type with the
  specialized receiver parameter type; equal layout is not identity.
- `mono::preprocess` validates generic template structure even when unused,
  then processes concrete calls and queued function instances. Preserve
  its ordinary concrete proof obligations, its 256 function-instance
  budget, its 256 combined nominal-instance budget, name length and
  AST limits. A generic template is not a universally verified theorem.

## Exact identity and elaboration strategy

1. Parse the generic impl header with the existing bounded binder list and
   explicit record target arguments. Store impl binders separately until
   checking the record's own declaration, arity/kinds and exact binder
   pattern. Copy these binders into every synthesized method function
   template. Validate its immutable first receiver's exact source type.
2. Canonicalize through the ordinary project resolver. The synthetic method
   function's inherited binders participate in the ordinary function
   rewriting rules. Recheck that the canonical receiver parameter is
   `Type::Named(canonical_template, [its canonical type binders, its
   canonical const binders])`. Compare positions and kinds, not local
   source binder spelling from the record declaration. The method table
   entry is keyed by (canonical **record template** identity, method
   name); preserve origin module and visibility as for local methods.
3. Generate one synthetic generic function template per method using the
   existing collision-checked method symbol encoding. Its parameters,
   return type, contracts, flags and body are the original declaration
   with the inherited binders. The symbol remains absent from ordinary
   source/import namespaces. No method-specific instantiation cache or
   instance-name algorithm is introduced.
4. Select a method from an explicitly typed local/parameter in a pure
   ordinary caller (including a generic function). Its canonical receiver annotation must reference
   that template and contain the complete explicit type/const arguments.
   Validate the scalar/const shape, allowing bare caller type binders in
   type argument positions, then emit the existing
   `GenericCall { name: synthetic_template, type_args: receiver_args,
   args: [receiver, ...] }`. Preserve source spans and the receiver-first
   evaluation order. The receiver arguments are copied as canonical AST
   type/const arguments, not guessed from the receiver's layout, converted
   into runtime operands or prematurely evaluated in the elaborator.
5. The ordinary monomorphizer independently specializes both the
   receiver type and function. It determines the actual function instance
   identity by (synthetic canonical **method template** identity,
   normalized concrete type arguments, normalized const capacities).
   Since the method's first parameter is the exact original pattern,
   concrete ordinary call validation must check the same nominal receiver
   instance as the caller. A named const with value 4 and `const 4` select
   the same existing receiver and method instance; different capacities
   or type identities remain distinct even if unused by layout. An import
   alias cannot create another specialization for the same nominal type.
6. A generic method call is resolved lexically before specialization. Its
   receiver must name a declared record, never solely a type parameter.
   Bare caller type and const binders forward through `GenericCall` as
   canonical arguments. An exact set of synthesized generic method template
   identities accompanies the ordinary source program to preprocessing.
   Since ordinary generic function arguments also admit bounded owned
   aggregates, the monomorphizer checks every method type argument
   *after* substitution to retain the scalar-only receiver domain (even
   for phantom arguments), before reserving an instance. The caller's
   placeholder traversal is only structural; real concrete bodies receive
   the same ordinary typed checks and obligations as free-function calls.
   No late dynamic lookup or recursive-call exception is introduced.

Implement through ordinary raw project inputs and the shared method
elaborator. Keep specialized source frontends on their existing admitted
profiles; an unsupported generic impl must fail explicitly, never have
its declaration silently discarded. No ownership, allocation, effect,
proof kernel, native ABI, or backend changes are necessary.

## Acceptance cases

- Pure `Box<T>`, const-only `Buffer<const N:u64>`, and
  `Buffer<T,const N:u64>` methods with scalar closed receivers. Compare
  their final typed MIR with the corresponding explicit generic
  free-function implementation, normalizing generated names and spans only.
- Import the same record under two aliases, and use two sibling modules
  declaring identically spelled templates with the same method name.
  Reorder discovered modules and require deterministic canonical keys.
  Different type arguments and phantom/const capacities must remain
  different nominal receiver/specialization identities. Equal-valued
  named and literal const arguments, including an imported const alias,
  must reuse one existing function instance.
- Reject a foreign impl, public method on private record, duplicate or
  specialized impl, binder capture, wrong parameter kinds/order/arity,
  incorrect self type/mutability, missing receiver arguments and method
  calls from unsupported generic/specification contexts. Reject out-of-range
  const values, a runtime local used as const, type/const kind mismatches,
  unsupported receiver/type-argument shapes and synthetic symbol access.
- Keep an unused malformed method template in tests: it must fail ordinary
  structural validation. An unused structurally valid generic method is not
  claimed verified. Test distinct concrete scalar specializations with
  different arithmetic limits, and require a concrete counterexample
  rather than admitting a previously successful method instance.
- Validate a pure multi-file executable using an imported const-capacity
  buffer method, with old and returned snapshots remaining independent.
  Compare full MIR, decoded x86 model and real Linux execution. For a false
  concrete postcondition, a call violating a precondition and unsupported
  specialization, require the intended ordinary rejection and no ELF.
  Run all existing module, generic function, const-generic record and
  copy-method tests before integration.

Generic methods are complete only for the documented closed profile;
the existence of ordinary generic specialization machinery does not
establish support for arbitrary dependent, owned or borrowed receivers.


## Exact method-local inference

After resolving an explicitly typed receiver and its defining module, a
non-generic caller may omit the complete list of method-local scalar type
arguments. Only direct argument witnesses for method-local binders
participate. The shared scalar evidence helper recognizes typed variables,
boolean literals and scalar casts; unresolved or conflicting evidence is
an error. Receiver arguments, method arguments, and receiver const arguments
are then combined in the original explicit specialization order. The
ordinary typed lowerer and proof obligations are unchanged. Enum conversions
such as `item.ok_or(error)` use the same path; generic callers still use
explicit type arguments and the existing method/trait restrictions remain.
