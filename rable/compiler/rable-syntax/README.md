# Rable surface grammar

`rable_syntax::parse(&str)` parses one entire UTF-8 file. Success produces the
public syntax tree in `src/lib.rs`. `parse_module(&str)` instead returns a
`ModuleFile` with the same program, child module declarations, explicit
imports and public item names; it does not load or resolve files. Standalone
`parse` rejects module/import directives with a project-resolution diagnostic
but accepts `pub` on an ordinary item without preserving visibility metadata. Failure returns one deterministic diagnostic
and no partial program. Spans are half-open **byte** ranges into that original
file, including a node’s own delimiters and excluding surrounding whitespace.
Contract braces delimit the clause and are not part of its expression child. EOF has an
empty span. Lexing precedes parsing, so a lexical error takes precedence.
This crate makes *no* assertion that a parsed program type-checks, terminates,
satisfies its contracts, or can be compiled by the prototype backend.

~~~ebnf
file          = { function | struct-decl | enum-decl | const-decl | mod-decl | import-decl }, EOF ;
mod-decl      = "mod", ident, ";" ;
import-decl   = "use", "crate", "::", path, ["as", ident], ";" ;
function      = { "#", "[", ("total" | "verified"), "]" },
                ["pub"], "fn", ident, [generics], "(", list(param), ")", ["->", type],
                { fn-clause }, block ;
generics      = "<", nonempty-list(ident), ">" ;
record-generics = "<", nonempty-list(record-binder), ">" ;
record-binder = ident | "const", ident, ":", "u64" ;
generic-arg   = type | "const", (nat | ident) ;
param         = ["mut"], ident, ":", type ;
field         = field-ident, ":", type ;
struct-decl   = ["pub"], "struct", ident, [record-generics], "{", list(field), "}" ;
enum-decl     = ["pub"], "enum", ident, [generics], "{", list(variant), "}" ;
const-decl    = ["pub"], "const", ident, ":", type, "=", expr, ";" ;
variant       = ident, ["(", nonempty-list(type), ")"] ;
type          = "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64"
              | "bool" | "(", ")"
              | "&", ["mut"], type | "[", type, [";", (nat | ident)], "]"
              | path, ["<", nonempty-list(generic-arg), ">"] ;
path          = ident, { "::", ident } ;
fn-clause     = ("requires" | "ensures" | "decreases"), braced-expr ;
loop-clause   = ("invariant" | "decreases"), braced-expr ;
braced-expr   = "{", expr, "}" ;
block         = "{", {stmt}, "}" ;
stmt          = "let", ["mut"], ident, [":", type], "=", expr, ";"
              | "return", [expr], ";" | "assert", "(", expr, ")", ";"
              | "break", ";" | "continue", ";"
              | if-stmt | "while", expr, {loop-clause}, block
              | "for", ident, ":", type, "in", expr, "..", expr,
                { "invariant", braced-expr }, block
              | "match", expr, "{", list(match-arm), "}"
              | expr, ["=", expr], ";" ;
if-stmt       = "if", expr, block, ["else", (block | if-stmt)] ;
match-arm     = enum-path, ["(", nonempty-list(ident), ")"], "=>", block ;
enum-path     = ident, "::", ["<", nonempty-list(generic-arg), ">", "::"], ident ;
expr          = disjunction ;
disjunction   = conjunction, {"||", conjunction} ;
conjunction   = equality, {"&&", equality} ;
equality      = relation, {("==" | "!="), relation} ;
relation      = bit-or, {("<" | "<=" | ">" | ">="), bit-or} ;
bit-or        = bit-xor, {"|", bit-xor} ;
bit-xor       = bit-and, {"^", bit-and} ;
bit-and       = shift, {"&", shift} ;
shift         = sum, {("<<" | ">>"), sum} ;
sum           = product, {("+" | "-"), product} ;
product       = prefix, {("*" | "/" | "%"), prefix} ;
prefix        = ("!" | "~" | "-" | "*"), prefix | "&", ["mut"], prefix | postfix ;
postfix       = atom, { "[", expr, ["..", expr], "]"
                       | ".", field-ident | ".", "len", "(", ")" } ;
atom          = nat | "true" | "false" | "result" | ident
              | path, "(", list(expr), ")" | "(", expr, ")"
              | ident, "::", "<", nonempty-list(generic-arg), ">", "(", list(expr), ")"
              | ident, "::", ident
              | ident, "::", "<", nonempty-list(generic-arg), ">", "::", ident,
                ["(", nonempty-list(expr), ")"]
              | "is_variant", "(", expr, ",", enum-path, ")"
              | "payload", "(", expr, ",", enum-path, ",", nat, ")"
              | "[", list(expr), "]" | ("old" | "len"), "(", expr, ")"
              | "cast", "::", "<", type, ">", "(", expr, ")"
              | "new", ident, ["<", nonempty-list(generic-arg), ">"], "{", list(record-field), "}"
              | ("forall" | "exists"), ident, ":", type,
                "in", expr, "..", expr, braced-expr ;
record-field  = field-ident, ":", expr ;
field-ident   = ident | "payload" | "is_variant" ;
nonempty-list(X) = X, { ",", X }, [","] ;
list(X)          = [nonempty-list(X)] ;
~~~

- Identifiers are case-sensitive ASCII: a letter or underscore, then letters,
  decimal digits, or underscores. Generated nominal and module identity prefixes
  `__rable_mono_` and `__rable_module_` are reserved lexically on every source
  word, including names inside unreachable branches and explicit paths. Grammar
  keywords (including `mod`, `use`, `crate`, `as`, `const` and `pub`) are reserved; attribute
  names are contextual. Decimal integers are digits without suffix/separators;
  literal magnitudes must fit a positive signed 128-bit integer (or zero),
  and array lengths a host `usize`. Narrowing to a machine type is not parsing.
  Signed and unsigned integer type keywords are reserved at each width (8, 16,
  32, 64). Literal suffixes and implicit casts are not introduced; the later
  type checker selects a contextual type and checks representability. In the
  executable subset, array indices remain i64/u64 and `len` is u64.
- Module-scope immutable constants use an explicit type and initializer,
  e.g. `pub const CAPACITY: u64 = 8;` and `const MASK: u8 = (1 << 4) - 1;`.
  Their declarations and initializer spans are retained; ordinary expression
  references parse as identifiers. Named fixed-array lengths such as
  `[i64; CAPACITY]` have a distinct type node; imports may supply an alias
  for that single identifier. Arbitrary length expressions, qualified paths
  in length positions, local constant declarations, and attributes on
  constants are not accepted. The parser preserves ordinary expressions in
  initializers; the constant checker determines supported scalar types,
  dependency resolution, scope, immutability and exact evaluation.
  The compiler-only typed constant literal node is never emitted by parsing.
- Longest-match operators, ASCII whitespace, `//` line comments and non-nesting
  `/* ... */` comments; text in comments may use any Unicode. For example,
  write `Box<T> = ...` with a space so the lexer does not form `>=`. Likewise,
  a nested reference is written `& &T` to distinguish it from the `&&` operator.
- Bitwise operators are `&`, `|`, `^` and prefix `~`; `!` is Boolean
  negation. Shift operators `<<` and `>>` require **adjacent** angle tokens
  in an infix expression position, so `Outer<Inner<u8>>` and explicit generic
  enum paths retain their existing type-argument meanings. Whitespace or a
  comment between the two angle tokens does not produce a shift. Prefix `&`
  remains a borrow; `&&` and `||` remain distinct logical operators.
  Tightest to loosest, precedence is prefix, multiplicative, additive,
  shift, bitwise AND, XOR, OR, relational, equality, logical AND, OR.
  Types, exact operand widths, explicit u64 shift counts and range
  obligations are checked downstream, not inferred by parsing.
- All binary operators associate left. Logical comparison chains are not
  mathematical sugar: `a < b < c` parses as `(a < b) < c`. Grouping parentheses
  extend the expression span without inserting a semantic node.
- The upper bound of a quantified range is **exclusive**. `old(e)` and
  `result` have their own AST forms rather than being user-defined calls.
  `len(x)` and `x.len()` produce the same AST kind. A qualified expression
  with call arguments is a call (`Vec::at(xs, i)`); an exactly two-component
  path without parentheses is a unit enum constructor (`State::Ready`). A
  qualified payload constructor such as `Maybe::Some(1)` shares the qualified
  call AST and is resolved by nominal type checking. Other
  method-call sugar and bare longer paths are not supported.
- `cast::<i32>(expr)` is an explicit checked conversion, not a generic function
  call or a syntactic type annotation. It binds as an atom, can be nested,
  and accepts one operand with no trailing comma. The reserved keyword
  `cast` cannot be a user identifier. Convert only between fixed-width integers
  in the checked subset; other grammar-accepted target types are rejected by
  MIR. Operand expressions are typed independently of the cast target, so
  an unsuffixed operand literal defaults to i64 unless its own context
  determines otherwise. The mathematical value is preserved and the target
  integer representation must be proved; no implicit narrowing, wrapping,
  saturation, `as` syntax, or literal suffix syntax is introduced.
- Multi-file project source declares a child with `mod memory;` and imports
  an item by its crate-relative path with `use crate::memory::Arena;` or
  `use crate::buffer::push as queue_push;`. The import AST stores identifier
  components after `crate::`, including the final item, and an optional
  alias; module/import spans include their keyword and semicolon. Only
  named top-level `fn`, `struct` and `enum` declarations can have `pub`.
  Function attributes precede `pub` (e.g. `#[total] pub fn ...`); there are
  no public modules, reexports, inline module bodies, wildcard/grouped
  imports, string filenames or absolute paths. Duplicate declarations,
  module collisions, visibility and the existence and kinds of imported
  items are semantic resolver checks. Imported names appear as ordinary
  local type/function/enum names in the syntax tree; no automatic import
  or direct crate-qualified expression syntax is added.
- A source module need not contain a function named `main`. For example,
  `#[verified] #[total] fn boot_main() -> i64 { return 42; }` is a complete
  source module. Which function can serve as a Linux executable or a
  freestanding object entry is a target-specific semantic check, not a
  grammar rule; the parser preserves attributes, parameters and contracts
  for that check.
- Attributes cannot repeat; only functions accept them. Each function or loop
  takes at most one `decreases`. Omitting `-> T` selects `()`; explicit return
  syntax is `return x;`, not a Rust-style tail expression. Assignment targets,
  names, old-state legality, and types are checked downstream, never inferred
  by the parser.
- A direct call such as `helper(a, inner(b),)` is an explicit AST node.
  Arguments remain in source order; calls bind as tightly as other atoms,
  so `helper(a) * 2` multiplies the call result. The verified-calls subset
  admits only direct, nonrecursive calls to named, explicitly `#[total]`
  functions in executable expressions. Integer types of all four supported
  widths and bool are supported scalar parameter/result types. Immutable
  fixed scalar arrays and supported nominal records can also be passed
  by value, and supported aggregate results can be returned by value from
  helpers. Record and array result expressions use ordinary postfix
  syntax, such as `make_point(x).x` or `make_array(x)[0]`; postconditions
  can observe `result.x` or `result[0]`. Aggregate process entry returns
  remain unsupported. There is no method dispatch, first-class callable
  value, external call, or call in a pure specification.
  Qualified paths (such as `Vec::at(a, i)`) parse but are not resolved as
  callable namespace members. A generic function is called explicitly,
  e.g. `identity::<i16>(x)` after `fn identity<T>(x: T) -> T`. The
  `::<...>` is required for a generic call, the type argument list is nonempty,
  and the call AST preserves ordered type arguments separately from ordinary
  value arguments. Within a generic template the type arguments may name
  its own bound type parameters. Generic calls name a direct function;
  an additional `::Variant` after the type arguments instead explicitly
  constructs a nominal enum variant. There is no implicit type inference or overload resolution;
  actual owned type-argument domains, arity, instantiation, signatures,
  preconditions, termination and expression evaluation order are checked
  downstream, not by syntax.
- Explicit bounded range loops use `for i: u64 in start..end invariant {...} {...}`.
  In the ordinary pure profile, the induction type must resolve to a fixed-width
  integer, with no implicit conversion.
  Endpoints are executable expressions evaluated once, start then end,
  before the induction name enters scope. The range is half-open; reversed
  ranges are empty and bypass the loop proof header. Equal endpoints enter
  the header (so initialization invariants must still hold) but execute no
  body. Invariants are pure expressions at the header and every backedge;
  an explicit `decreases` clause is rejected because MIR generates the
  mathematical measure `end-i`. The binder is read-only throughout the
  invariant/body scope; no same-scope redeclaration, mutable borrow, iterator
  dispatch, or inclusive `..=` is supported.
- Unlabeled executable statements `break;` and `continue;` target the nearest
  lexically enclosing while/range loop. A break exits directly; continue
  reaches a while header or the range loop's checked successor and header.
  There are no values, labels, alternate loop targets, or specification
  control statements. Loop context, lexical loans and proof obligations
  are checked downstream.
- Nominal value records use `struct Point { x: i32, y: i32 }`,
  `let p: Point = new Point { y: 2, x: 1 };`, and `p.x`.
  The `new` keyword explicitly introduces a constructor; an ordinary
  condition followed by a brace still starts a control-flow block.
  Initializer fields retain source order (without silently reordering or
  dropping duplicates); the checker subsequently resolves their declared
  types, identity and completeness. Field projection is an ordinary postfix
  and can follow `old(p)` in a contract. `len` remains reserved and only
  `p.len()` is syntactically a length operation. No arbitrary method-call
  syntax is introduced.
- The current MIR supports nominal structs with scalar fields and
  whole-value storage/copy semantics. Generic records use an explicit
  template `struct Box<T> { value: T }`, concrete type `Box<i64>` and
  explicit constructor `new Box<i64> { value: 42 }`. Type argument order is
  preserved and no type arguments are inferred from initializer values.
  A constructor without type arguments is parsed as an ordinary record
  constructor; MIR rejects using it for a generic template.
  Non-const generic record templates have integer/bool and bound type
  fields. A record may additionally declare const u64 capacity parameters,
  e.g. `struct Buffer<T, const N: u64> { data: [T; N], count: u64 }`.
  Type binders precede const binders. Concrete uses must specify the kind:
  `Buffer<u16, const 4>` or `Buffer<u16, const CAP>` (an exact u64 constant).
  Bare `CAP` parses as a type name, never an inferred const argument.
  Const argument expressions, negative/overflowing numeric values, const
  binders on enums, and standalone const arguments in type positions are
  unsupported. Const binders on supported generic functions are explicit.
  MIR validates parameter kind/arity, duplicate binders, concrete layout
  and capacity bounds; no runtime const slot is created.
  Const-bearing records allow bounded owned array fields, including scalar
  and supported concrete-record elements. Their fields may instantiate a
  nonrecursive const-bearing record template with explicit literal, bound
  const parameter or exact u64 constant arguments. References and recursive
  layouts remain rejected, including zero-length recursive arrays.
  All supported concrete owned field assignment uses normal checked MIR rules.
- Unit enumerations use `enum State { Idle, Ready, Done }`, with variants
  written `State::Ready`, and statement-level `match state { State::Idle => { ... }, ... }`.
  Match arms use qualified variant names, an explicit `=>` and a block;
  trailing commas are optional. Flat scalar payload-bearing sums use
  `enum Maybe { None, Some(i64) }`, constructors `Maybe::Some(x)` and
  payload-binding arms `Maybe::Some(value) => { ... }`. Parenthesized
  patterns require a nonempty list of identifiers, and wildcards (`_`),
  literal patterns, nested patterns and empty parentheses are rejected.
  Empty, duplicate or wrong-nominal arms and invalid binding counts/names
  are structurally representable but rejected downstream.
  Unit variants are declared without parentheses; an empty payload such as
  `Idle()` is rejected rather than silently treated as a unit variant.
  The reserved forms `is_variant(value, Maybe::Some)` and
  `payload(value, Maybe::Some, 0)` have explicit AST nodes, not function
  calls. Both keywords remain contextual identifiers in record field
  declarations, initializers and projections (e.g. `p.payload`), preserving
  existing records without allowing function names or ordinary bindings to
  shadow the accessor forms. Payload index syntax requires one nonnegative decimal integer
  literal representable as a host `usize`; MIR checks the index against
  the particular variant's declared arity. Payload access also requires
  a matching active tag, including in specifications.
- Generic sums use `enum Option<T> { None, Some(T) }` or
  `enum Result<T,E> { Ok(T), Err(E) }`. Types use `Option<i64>`;
  variant paths in expressions, match patterns and specification accessors
  use an explicit turbofish, e.g. `Option::<i64>::None`,
  `Option::<i64>::Some(1)`, `Option::<i64>::Some(x) => { ... }`,
  `is_variant(result, Option::<i64>::Some)` and
  `payload(result, Option::<i64>::Some, 0)`. Unit constructors omit
  parentheses and an explicit generic payload constructor must have at
  least one argument. The syntax tree stores type arguments on enum
  paths in their original order; generic payload construction has its own
  node, distinct from generic function calls. Nongeneric paths have no
  type arguments, and their existing constructor syntax is unchanged.
  Type arguments may include bound template parameters or other
  grammar-accepted types; the checker, not parsing, determines which
  concrete instantiations and payload layouts are supported and requires
  exact nominal identity in contracts and exhaustive match arms. No
  implicit inference, wildcard patterns, arbitrary qualified paths,
  enum arithmetic or integer conversions are added.
- MIR supports lexical, immutable, nonescaping loan bindings
  `let r = &local;` and `let r = &mut local;` (optionally with an explicit
  reference type), followed by an admissible dereference `*r` or exclusive
  write `*r = value;` / `(*r)[i] = value;`. Lexical array slice borrows use
  `let s: &[i64] = &data[start..end];` or
  `let s: &mut [i64] = &mut data[start..end];`. Explicit half-open endpoints
  are required: open ends, inclusive ranges and standalone range expressions
  are not part of the grammar. A range-index postfix is represented in the AST
  even outside a borrow; MIR admits lexical slice declarations and shared
  range borrows as internal helper arguments. Slice annotations and the start/end/index types are
  checked downstream, along with interval bounds and borrow conflicts.
  Internal pure total helpers can also receive immutable shared fixed-array
  references such as `fn read(r: &[i64; 4]) -> i64 { return (*r)[0]; }`,
  with direct call borrow `read(&data)` or a live lexical shared loan
  `let r = &data; read(r)`. A shared reference parameter can be forwarded
  to another supported helper; its dereferenced array can be indexed or
  observed with `(*r).len()`. Contracts can read the immutable entry
  referent via `old(*r)[i]`. This uses existing borrow, reference type,
  dereference and call syntax; the internal shared ABI and its restrictions
  are semantic. Exclusive fixed-array reference parameters additionally use
  `r: &mut [T; N]`, indexed assignment `(*r)[i] = value`, and entry snapshots
  `old(*r)[i]` in postconditions. Their referent is mutable but the parameter
  binding is not reassigned. Calls preserve source argument order; earlier
  by-value expressions snapshot their values, and an earlier exclusive
  reference argument reserves its owner against later accesses (including
  nested call arguments). These effects and conflicts are checked by MIR
  and verification, not by parsing. Internal read-only scalar slice parameters
  use the distinct unsized type `r: &[T]`, direct range borrow
  `read(&data[lo..hi])`, an immutable lexical shared slice, or forwarding the
  exact slice parameter. Relative index and length observations are written
  `(*r)[i]` and `(*r).len()`; the checked logical length cap is 64. No implicit
  fixed-array-to-slice conversion occurs. Exclusive dynamic slice parameters
  use the existing syntax `r: &mut [T]`, direct mutable range argument
  `write(&mut data[lo..hi])`, an exclusive lexical slice or forwarding the
  exact mutable parameter. Relative stores are `(*r)[i] = value`; the
  parameter binding itself remains immutable. Contract snapshots can observe
  `old(*r)[i]` and `old(*r).len()`. Extent, cap, whole-owner reservation,
  exact access mode, and effects are semantic checks, not parser admission.
  Reference returns, source reborrows and direct borrows of individual array
  elements remain rejected downstream. MIR restricts `old(name)` and supported referent
  snapshots to function parameters in postconditions, `result` to
  postconditions, and bounded quantifiers
  to specification expressions. See the [MIR crate](../rable-mir) for the
  supported lowering and static loan rules.
- The prototype limits recursive parser depth (48 frames) and an individual
  expression (192 tokens). No AST is produced when those limits are exceeded.
  The limits are resource guards, not language proof obligations.

Example:

~~~rust
#[verified]
#[total]
fn advance(mut i: i64, n: i64) -> i64
  requires { 0 <= i && i <= n }
  ensures { result == n }
{
    while i < n invariant { 0 <= i && i <= n } decreases { n - i } {
        i = i + 1;
    }
    return i;
}
~~~
