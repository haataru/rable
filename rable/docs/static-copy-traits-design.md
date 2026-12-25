# Explicit static traits on copy values

Status: first closed signature-only profile implemented for ordinary projects. A trait in the first
profile is a named **signature interface**, not an abstract proof or a
run-time object. Its implementation always resolves to a concrete ordinary
function before MIR lowering. No new calling convention or proof rule.

## Proposed surface

```rust
pub trait Magnitude {
    fn magnitude(self:Self) -> u64;
}

pub struct Distance { value:u64 }

impl Magnitude for Distance {
    #[verified]
    #[total]
    fn magnitude(self:Distance) -> u64
        ensures { result == old(self).value }
    {
        return self.value;
    }
}

impl Magnitude for u64 {
    #[verified]
    #[total]
    fn magnitude(self:u64) -> u64
        ensures { result == old(self) }
    {
        return self;
    }
}

#[total]
fn main() -> u64
    ensures { result == 42 }
{
    let distance:Distance = new Distance{value:35};
    let n:u64 = <Distance as Magnitude>::magnitude(distance);
    return n + <u64 as Magnitude>::magnitude(7);
}
```

This profile admits fixed-width integers, bool and existing nongeneric owned
record types as implementers. A signature has an immutable first parameter
`self:Self`; other parameters are scalar or `Self` and the result is
scalar, `Self` or unit. Here `Self` is a distinguished signature placeholder,
not a nominal name, global alias or runtime type. Each impl writes its exact
concrete first parameter and argument/result types, without a `Self`
substitution in code. The receiver value is explicit, like any ordinary
function argument, and checked by the existing concrete checker.

An impl defines exactly one body of every declared interface method, no
additional methods and no method-local generic parameters. All impl methods
must be effect-free and `#[total]`, with ordinary concrete contracts and
normal body checking. Their first parameter is immutable. Parameter names
other than `self` need not match; the interface has no contracts to bind
them. Visibility comes from the trait and the ability to name the concrete
type; impl methods are not separately public or importable as free functions.

No trait objects, inference, default methods, associated
types/constants, blanket implementations, borrowed or generic receivers,
dynamic dispatch or calls in contracts. Inherent methods keep their existing
behavior. Concrete qualified calls are ordinary nongeneric effect-free copy-value
functions (including impl bodies). The separate
[explicit generic bound profile](explicit-static-trait-bounds-design.md)
supports symbolic bound qualification, not abstract contracts.

## Closed catalog and elaboration

- The parser's ordinary `impl Record` and generic inherent method grammar
  are unchanged. Add `trait Name { fn ...; }` and a distinct
  `impl Name for Type` case, with no impl binders. Trait keywords can remain
  contextual at their declaration positions. In expression-primary position
  `<Type as Trait>::name(args)` starts with a distinct '<' token; comparison
  expressions, normal calls and existing enum/generic paths are unchanged.
  Raw declarations, impl bodies and qualified calls enter the pending
  ordinary-project source representation, not an already elaborated
  `Program`. No silent discarding by `parse` / `parse_module` or specialized
  source frontends: those paths reject even unused interface declarations.
- Extend the existing module declaration catalog with a trait symbol kind.
  Reuse canonical module identity, alias imports and visibility checks, with
  one namespace and no name collisions across symbol kinds. Resolve the
  concrete qualifier independently: it must be a scalar variant or exact
  canonical nongeneric record name, not merely an equal layout. Traits
  themselves cannot be used as value/type names. All method scopes use the
  ordinary module rewriting and source span shifting.
- For the first closed coherence rule, an impl must be declared in its
  trait's defining module. That module may import a public record to implement
  the trait; scalars have no separate owning module. No foreign impls (even
  via a trait alias). Use a deterministic BTreeMap keyed by the canonical
  trait identity and the exact concrete implementer (scalar tag or canonical
  record symbol). Reject a second impl for the same key regardless of
  spelling/alias. Same-named traits in sibling modules remain distinct.
  Complete the declaration and impl catalogs before resolving any call.
- Check every declared method name and signature even if unused. Reject
  duplicate methods, empty interfaces/impls, wrong arity, missing/extra
  methods, mutable/incorrect receiver, invalid shape and exact type or kind
  mismatches. Substitute only the distinguished interface `Self` in the
  signature with the impl's concrete type; compare the resulting ordinary
  types positionally. This is signature checking, not verification of
  implementation semantics. Layout and scalar/owned-value ABI restrictions
  still come from ordinary MIR lowering.
- Convert each concrete impl body to an ordinary function with a
  collision-checked, length-framed compiler-generated name. The identity
  includes the canonical trait, exact implementer type, method, and defining
  module. Keep these functions outside source imports/call lookup (as with
  existing inherent methods). Reuse declaration/AST depth and node budgets;
  account for all generated functions, parameter types, body nodes and spans.
  Do not let a user spell a generated name to bypass lookup.
- Lower each qualified call only after exact trait visibility and impl lookup
  succeeds, selecting the matching concrete function and replacing the raw
  call with an ordinary `Call` preserving source span, argument order and
  single evaluation. No implicit cast or structural matching. This is a
  frontend transformation like existing inherent-method elaboration; there
  is no trait construct in finished source `Program`, MIR, Cranelift or the
  executable. Unsupported/missing calls must fail, including unused concrete
  impl bodies. The ordinary call graph still rejects actual recursion.

## Contract boundary

The first signature-only interface deliberately has **no requires/ensures,
invariants, decreases or abstract contract syntax**. Reject them rather than
accepting or hiding them. A trait signature cannot assert semantic laws and
is never assumed by the solver. Implementation contracts remain on the
synthesized ordinary functions: ordinary verification proves their bodies,
and each concrete call must prove its actual selected preconditions before
using its actual selected postconditions. A verified call on one impl says
nothing about any other. No implicit common trait contract, no abstract
proof on a generic type bound, no proof by testing.

If contract-bearing interfaces are added later, an abstract invocation may
only use interface requirements/results after every admitted concrete impl
has discharged its own ordinary proof obligations plus separate checked
refinement obligations. With equal value types and shared entry snapshots,
trait precondition P must imply concrete precondition p, and P together
with concrete postcondition q must imply trait postcondition Q for the same
entry state and result. Termination, purity, any declared effects and
observable state must be compatible. Such obligations must be represented
and checked explicitly, not inferred from textual similarity or admitted
from an SMT unknown. Until then, a signature-only trait has no abstract
contract assumptions and no trait-bound generic code.

## Acceptance

- Compile the example through ordinary project verify/build/validate; compare
  full MIR, decoded x86 model and real Linux execution with an explicit
  concrete free-function baseline (normalize only generated names/spans).
  Exercise scalar, bool, copied record, `Self` result and additional
  `Self` argument, with old/copy snapshots remaining unchanged.
- Distinct interfaces can each implement a same-named method for the same
  type. Same-spelled traits/records from sibling modules stay distinct even
  with identical layouts. Imported aliases resolve to one canonical key;
  reorder module discovery and get the identical flat source/MIR identities.
- Reject foreign/duplicate impls (including aliases), private trait/type
  access, generated symbol access, missing/extra/duplicate methods, signature
  mismatch, incorrect receiver, empty interface, unsupported abstract
  contracts, unknown trait/type/method, missing implementation, call arity or
  wrong nominal receiver. Invalid unused bodies and cyclic calls must fail
  rather than vanish. Verify old parser/source profile rejects new syntax
  even if unused. Existing enum paths, comparisons, inherent methods and
  generic methods remain unchanged.
- A concrete impl with a false postcondition is refuted; an otherwise valid
  impl with an unmet precondition rejects the concrete client. A successful
  impl must not admit another with a false contract, including an unused
  concrete impl, and neither failing case may emit an ELF. Check exact
  verifier findings; do not treat a mere parse error as proof refutation.
- No changes to proof admission, solver limits, ownership, native backend or
  specialized effects routes. Full ordinary source, MIR, native and CI
  regression checks are required at integration, not just syntax acceptance.

This is a small closed interface system, not Rust trait parity. Generic
interface bounds, associated types, contract refinement and open-world
coherence require separate design and validation.
