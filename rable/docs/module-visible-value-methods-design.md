# Module-visible copy-record methods (next increment)

Status: the raw-input boundary has been separated; module-visible method
resolution remains a design. The implemented [local value methods](pure-value-methods-design.md)
still require a file without `mod` or `use`. This proposal extends their
namespace, not their execution or verification model.

The syntax crate now exposes opaque `RawProjectModule` through
`parse_project_module`; its child/import declarations support discovery,
but it cannot yield an ordinary AST until `elaborate_local` succeeds.
The existing `parse` and `parse_module` APIs perform that transition.
The MIR crate exposes `resolve_project_modules` over `RawModuleUnit`,
returning the same flat AST after current local elaboration and ordinary
module rewriting. Ordinary CLI and specialized loaders continue using
their established elaborated inputs; the CLI has not switched prematurely
to a raw graph that can retain unresolved cross-module methods.

## Why this is not a one-line extension

The current parser elaborates methods inside
`compiler/rable-syntax/src/methods.rs` before the module resolver runs.
Its lookup keys are local record spellings. Removing the `mod`/`use`
restriction would let an alias pick the wrong nominal type or fail to
recognize a method on an imported record.

The existing module resolver (`compiler/rable-mir/src/modules.rs`) already
constructs a validated module catalog, resolves imports into a
`Namespace`, and rewrites every declaration, type and call to its canonical
identity. Reusing these identities is preferable to a separate import
resolver in the syntax crate. The existing lexical elaborator can then run
on the rewritten, typed source AST; it need not duplicate type inference or
emit MIR.

There is also a source-profile boundary to preserve. In
`compiler/rable-cli/src/project.rs`, ordinary `load` invokes
`resolve_modules`, while several specialized loaders consume
`file.program` directly. Pending impl declarations and unelaborated calls
must not disappear from their input if a new syntax representation is
introduced. A module API that exposes an ordinary-looking incomplete
`Program` is therefore not a sufficient migration by itself.

## Intended source profile

```rust
// geometry.rb
pub struct Point { x:i16, y:i16 }

impl Point {
    #[verified]
    #[total]
    pub fn x(self:Point) -> i16
        ensures { result == old(self).x }
    {
        return self.x;
    }
}
```

```rust
// main.rb
mod geometry;
use crate::geometry::Point as Coordinate;

#[verified]
fn main() -> i16 ensures { result == 12 } {
    let point:Coordinate = new Coordinate { x:12, y:0 };
    return point.x();
}
```

These examples are prospective. The receiver is still an explicitly typed
local or parameter for a concrete nongeneric record. No receiver inference,
scalar extensions, traits, reference receivers, effects, new ownership rules
or dynamic dispatch are introduced. A private method is callable only from
its record's declaration module. A public method requires a public record.
An impl block may be written only in the same module as its record, never
against an imported alias. Method names cannot themselves be imported.
Field projection and `.len()` retain their existing meaning. Function
arguments and results keep the current copied-value restriction and normal
layout/ABI limits.

## Migration plan

1. **Represent unresolved project methods explicitly.** Split raw project
   parsing from the existing eager standalone/local elaboration path. Use
   a dedicated raw module input type (e.g. `ProjectModuleFile` containing
   source declarations, imports, raw method declarations with visibility
   and spans, and pending `MethodCall` expressions). Do not expose it as an
   ordinary `Program` that a specialized compiler can accidentally consume.
   Keep the existing standalone `parse` behavior and compatibility tests.
   Refactor the parser body to construct the raw form once, then choose
   either local elaboration or project resolution at its public boundary.
   The ordinary CLI loader opts into the project input; specialized source
   entry points retain their existing admitted input types and reject
   module-visible method syntax. Use a single shared file loader, not a
   second project-discovery implementation.

2. **Collect method identities after ordinary module catalog validation.**
   Use the existing catalog entry for the record declaration in its own
   module; require a concrete `Struct` symbol and no type/const parameters.
   Build a separate method table keyed by (canonical record identity,
   source method name). Each entry stores the declaration module,
   visibility, source span, and a deterministic synthetic function symbol
   formed by length-framing the canonical record identity and method
   name. Check for duplicate methods and collisions with every flattened
   ordinary declaration. The method table is not an ordinary namespace:
   neither `use crate::geometry::x` nor a manually spelled synthetic
   symbol can access it. Existing source-name validation must run before
   any compiler-generated declarations are inserted. A private method's
   synthetic symbol is not made public merely to enable lowering.

3. **Reuse module rewriting.** In the ordinary resolver, keep pending
   `MethodCall` nodes until canonical rewriting has processed their receiver
   and arguments, and shift both the expression span and method-name span.
   Rewrite method bodies and signatures using precisely the declaration
   module's existing scope and the ordinary function rewriting machinery;
   supply the synthetic declaration identity directly rather than looking
   it up as a source name. This preserves existing lexical/local/constant
   shadowing, import visibility, generic handling and source offsets.
   Preserve each rewritten function's origin module in metadata used only
   by the elaborator. Canonical nominal types in local annotations and
   parameters now refer to the same records as the method table.

4. **Elaborate with one shared lexical pass.** Refactor the current
   `methods.rs` elaborator to accept a resolved declaration catalog,
   method table and per-function origin. Use it both for the local
   profile (root identity, no public methods) and the project profile.
   Existing scope handling already tracks explicit parameter/let types and
   untyped shadowing; it must inspect canonical types in the project
   path. Look up only the exact nominal receiver identity; check visibility
   using the current function's origin module, then replace the pending
   expression with `Call(synthetic_symbol, [receiver, args...])`.
   Confirm that the rewritten first parameter is immutable `self` of
   exactly that record type. Keep nongeneric, total, effect-free and
   copied-signature checks. Reject calls in specification/assignment
   places and all unsupported receiver forms exactly as in the local
   profile. No unresolved method declaration or expression can remain
   in the flat `Program` passed to normal lowering.

5. **Leave downstream checks unchanged.** Ordinary `lower::{mono,expr,calls}`
   accepts the generated declaration and call precisely like other concrete
   functions. Retain the guards rejecting an unelaborated method node.
   The ordinary argument, return, nominal-layout, totality, recursion,
   precondition and postcondition checks remain mandatory. No change to
   the verifier, ownership model, runtime, native ABI or x86 model is
   needed for this proposal. Avoid adding direct call construction to
   those components.

This order permits the raw/ordinary input boundary to be tested before
enabling cross-file method lookup. In particular, adding public methods
to the existing local elaborator without module identity resolution is
not an acceptable intermediate state.

## Acceptance matrix

- Compare local `parse` and ordinary CLI project lowering for the existing
  method fixture after normalizing only generated identities and spans.
  Keep all current method declaration, receiver, shadowing, collision and
  pure-specification rejection tests.
- Two sibling modules each define `Point` and a public `x()`; import them
  under distinct aliases and check each method resolves to the corresponding
  nominal record identity. Also test multiple aliases for the same record,
  reordered module input, and a private method callable within its own
  module. Never resolve by matching field layout or last-component spelling.
- Reject a cross-module private method, foreign impl, public method on a
  private record, duplicate method in split impl blocks, raw synthetic
  symbol attempt and attempted method import. Test that a separate ordinary
  free function with the same spelling remains a valid imported symbol.
- Reject generic/temporary/untyped receiver, wrong arguments, recursive
  calls across modules and unsupported special-profile entry points.
  Diagnostics must retain the actual child filename and exact offending
  method-name span. Test the raw input boundary with an invalid *unused*
  method declaration: no alternate lowering route may silently drop it.
- Run a pure multi-file native example, with a separate false-contract
  method and a caller violating a precondition. Require `verify` and
  `validate` to succeed for valid source with exact MIR/model/native
  agreement; require specific refutation and no ELF for invalid source.
  Run the existing guarded suite, including module-resolution tests and
  all ordinary call tests, before integrating.

The first useful implementation should be the whole resolution path plus
these ordinary tests, not a compatibility bypass. Broader method dispatch
remains independent work.
