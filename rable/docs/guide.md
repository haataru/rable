# Rable language guide

Run the commands below from the `rable/` Cargo workspace unless indicated otherwise.

Rable is an experimental language for writing small programs whose behavior can be checked against explicit contracts **before** emitting a Linux x86-64 executable. Files use the `.rb` extension; they are not Ruby. A postcondition is a claim to prove, not a way to make the program behave as specified.

```rust
#[verified]
fn bounded_next(x: i64) -> i64
    requires { 0 <= x }
    requires { x <= 1 }
    ensures { result <= 1 }
{
    return x + 1;
}
```

This function is wrong: when `x = 1`, it returns `2`. The compiler must not produce an executable for a module containing this failed proof. Changing the postcondition to `result <= 2` describes what this implementation actually does; returning `x` retains the original upper bound. Those are different fixes, and the compiler cannot decide which behavior you intended.

## Build and try it

For the options and behavior of a single command, use `rable help build` (or `rable build --help`). Use `rable --help` for the full command list.

Use x86-64 Linux, a Rust toolchain supporting edition 2024, GNU binutils (`as` and `ld`), and the Z3 shared library (`libz3.so.4` or `libz3.so`). The compiler needs Z3 for proof search; a generated static ELF does not. No LLVM installation is needed for Rable code generation.

```sh
cargo build --locked -p rable-cli
cargo test --locked --workspace
target/debug/rable verify examples/answer.rb

mkdir -p out
target/debug/rable build examples/answer.rb -o out/answer
./out/answer; echo "$?"                      # 42
target/debug/rable run examples/answer.rb; echo "$?"   # 42
target/debug/rable validate examples/answer.rb         # 0 on agreement

target/debug/rable verify examples/negative/off_by_one.rb  # expected failure
target/debug/rable verify --json examples/negative/off_by_one.rb
```

* `verify` parses, typechecks and checks the whole module, including functions other than `main`. A solver counterexample and an inconclusive obligation are different outcomes; neither admits code generation.
* `build` also requires a parameterless `main` with no precondition except literal `true`. A standalone process has no caller to establish any other precondition. Publication is atomic and never replaces an existing output; choose a fresh path for a second build.
* `run` interprets MIR with a step budget, emits a fresh ELF, executes it with a deadline, and compares the exit status. On agreement it returns the program's exit status, which need not be zero. A `return 300;` is externally observable as exit code 44, not 300.
* `validate` additionally decodes and executes that same ELF with an independent, partial x86 model. It returns zero only when the full 64-bit exit argument in the model agrees with MIR and the OS-visible exit byte agrees with the real process. An unsupported instruction or exhausted model budget is **inconclusive**, not proof of a mismatch or success.

## Freestanding object target

For explicitly checked external scalar calls from C/assembly, see [the separate scalar transport ABI](scalar-external-abi.md). The existing parameterless object convention is unchanged.

`build-object` emits a verified static x86-64 ELF relocatable object (`ET_REL`) for embedding in an independently supplied application or freestanding runtime. Unlike ordinary Linux ELF build, it has no Linux `_start` wrapper, process exit syscall, libc startup or linker invocation. A source module need not declare `main`.

```rust
#[verified]
#[total]
fn boot_value() -> i64
    ensures { result == 42 }
{
    return 42;
}
```

```sh
mkdir -p out
target/debug/rable build-object examples/freestanding/entry.rb --entry boot_value -o out/compute.o
target/debug/rable build-linear-object examples/freestanding/entry.rb --entry boot_value -o out/compute-linear.o
readelf -h out/compute.o
nm -g out/compute.o
```

Both the selected entry and output path are mandatory. The object contains one exported fixed symbol, `rable_entry`; reachable verified helpers are private. The selected source entry must explicitly bear `#[verified]` and `#[total]`, accept no arguments, return an integer/bool/unit, and have no preconditions other than literal true. The verifier still checks every function in the source module. `build-linear-object` additionally requires independent linear certificates and never falls back to ordinary verification.

The output uses a private x86-64 System V integer calling convention and requires an external caller providing a valid, correctly aligned stack. It does not initialize memory, configure a boot environment, install interrupt handlers, or provide an allocator. This is a freestanding *computation object*, not a bootable kernel, an external arbitrary-input ABI, or proof of interrupt/concurrency safety. The Linux `run` and `validate` commands still apply to sources with the usual closed `main` and do not run this object file. See [freestanding target design](freestanding-design.md) for the boundary and hosted harness verification.

## Multi-file source projects

A root .rb file may declare local modules and explicitly import public functions,
records and enums. For example:

```sh
target/debug/rable verify examples/modules/demo/main.rb
target/debug/rable validate examples/modules/demo/main.rb
```

The example imports a generic record and helper with a nested module, a
payload enum, and two modules with same-named private helpers. All source
commands share the bounded deterministic local loader; each file retains its
own diagnostic coordinates. No wildcard imports or network/package lookup.
See [CLI source projects](cli.md#local-multi-file-source-projects).

## Canonical typed MIR artifacts

```sh
target/debug/rable emit-mir examples/modules/demo/main.rb -o out/demo.rmir
target/debug/rable check-mir examples/modules/demo/main.rb out/demo.rmir --json
```

This checks exact canonical identity of freshly lowered typed MIR (including
its contracts and checks), rather than generating or importing a proof.
The bounded artifact cannot grant native admission. See the [artifact
identity and JSON interface](canonical-mir-cli.md).

## Portable independently replayed linear proofs

```sh
target/debug/rable generate-portable examples/linear/affine.rb -o out/affine.rprf
target/debug/rable check-portable examples/linear/affine.rb out/affine.rprf --json
target/debug/rable build-portable examples/linear/affine.rb out/affine.rprf -o out/affine
```

The supported linear proof profile records exact canonical typed MIR and
complete SAT/UNSAT query evidence. Checking and building independently
replay the original source-derived obligations without a solver fallback;
unlike the identity-only MIR artifact, successful replay creates a fresh
private proof admission. See the [portable evidence format and boundaries](portable-proof-envelope.md).

## Verification diagnostics

```sh
target/debug/rable verify --json examples/negative/off_by_one.rb
target/debug/rable verify --emit-vcs out/trace.json examples/binary_search.rb
```

The JSON report separates the final admission decision, source diagnostics, proof findings and replayed counterexamples. The optional trace exports the exact SMT-LIB queries actually sent to the solver, including their raw satisfiability status. It is reproducibility evidence, not an independently checked proof. See [the report schema and replay instructions](cli.md).

## Explicit dependent proof kernel

[Tessera](../../tessera/) is the separate proof assistant for explicit dependent proof terms. Both its standalone CLI and the Rable proof commands use the same checker. Proofs use `.rproof` files rather than executable `.rb` source. The checker has predicative universes, dependent functions (`Pi`/lambda/application), dependent pairs (`Sigma`/projections), Nat, Bool, Unit and Empty with their dependent elimination rules, homogeneous equality, reflexivity and transport. Empty has no constructor. Type checking uses capture-avoiding substitution and definitional equality by normalization.

```lisp
(theorem identity_nat
  (pi nat nat)
  (lam nat (var 0)))
```

```sh
target/debug/rable prove examples/proofs/dependent_composition.rproof
target/debug/rable prove examples/proofs/nat_zero_add.rproof
target/debug/rable prove examples/proofs/negative/wrong_refl.rproof  # expected failure
```

The mathematical fragment includes [dependent composition](../examples/proofs/dependent_composition.rproof), [induction on natural numbers](../examples/proofs/nat_zero_add.rproof), [equality transport](../examples/proofs/dependent_transport.rproof), and [dependent Sigma projection](../examples/proofs/sigma_second.rproof). The checker accepts only closed explicit terms, without assumed axioms, proof holes, SMT fallback or proof search. Exceeding a resource budget is inconclusive, never acceptance.

The [finite dependent kernel checks](../formal/lean/check-finite-kernel.sh) compare original corresponding Bool, Unit and Empty theorem statements in Lean and Rable, including dependent families and invalid branches. The two checkers run independently.

For comparison, [independent Lean models](../formal/lean/) formalize mathematical properties and corresponding theorem statements. Neither the Lean model nor this dependent-term kernel establishes the correctness of the Rust compiler as a whole. In particular `rable prove` does **not** certify MIR, generate an executable, or certify solver answers. It is an exploratory dependent-calculus fragment, not an implementation of AnTT.

### Named proof modules

For larger explicit proofs, named modules (`.rmodule`) offer readable binders and sequential declaration reuse:

```lisp
(module basics
  (def identity (pi A (sort 0) (pi x A A))
    (lam A (sort 0) (lam x A x)))
  (theorem zeroIdentity (eq nat (app (app identity nat) zero) zero)
    (refl nat zero))
  (theorem reuse (eq nat (app (app identity nat) zero) zero)
    zeroIdentity))
```

```sh
target/debug/rable prove-module examples/proof-modules/functions.rmodule
target/debug/rable prove-module examples/proof-modules/naturals.rmodule
target/debug/rable prove-module examples/proof-modules/dependent_pairs.rmodule
```

The elaborator resolves each name to its nearest lexical binder or a previously checked closed declaration, then checks the resulting de Bruijn term with the same dependent kernel. Both `def` and `theorem` require explicit types and values; declaration reuse is transparent, not an unchecked assumption. Duplicates, forward references, recursive definitions and holes are rejected. Success means every declaration in that module was checked. The proof subsystem remains separate from executable MIR verification: see [named module design](named-proof-modules.md).

## Independently checked linear certificates

For the supported linear-integer subset, certification adds an independent check of actual UNSAT solver queries to ordinary verification. Each supported query is normalized into a bounded sequence of linear-inequality branches. Every branch needs a checked nonnegative combination of rows whose variable coefficients cancel and whose constant bound is negative. The checker recomputes these sums with checked integer arithmetic; a solver's UNSAT answer alone is insufficient.

```sh
target/debug/rable certify-linear examples/linear/affine.rb
target/debug/rable build-linear examples/linear/affine.rb -o out/affine
target/debug/rable certify-linear examples/linear/affine.rb --emit-certificates out/affine-certs.json

target/debug/rable certify-query examples/linear/queries/disjunction.smt2 > out/query.rlinear
target/debug/rable check-linear-query examples/linear/queries/disjunction.smt2 out/query.rlinear
```

Raw query checking does not use Z3; `certify-linear` still uses the ordinary verifier to generate the query trace and checks its actual UNSAT results independently. Inconclusive, nonlinear and other unsupported queries prevent certification; there is no fallback in `build-linear`. SAT feasibility queries, direct verifier simplifications, MIR-to-logic translation and native code generation are not independently certified by this layer. See [the certificate mathematics](linear-certificates.md) and [the CLI formats](cli.md). It is not a full certificate system for arbitrary Rable programs or AnTT.

## Examples to inspect

| Program | What the proof checks | Native fixture exit |
| --- | --- | ---: |
| [Verified scalar call chain](../examples/verified_calls.rb) | One callee's proved postcondition establishes the next callee's precondition; the caller proves its own result for all legal inputs. | 42 |
| [Unsigned and boolean calls](../examples/boolean_calls.rb) | Typed scalar contracts allow a caller to establish its return value from a conditional on a boolean result. | 0 |
| [Loop calling a verified helper](../examples/loop_calls.rb) | A symbolic callee postcondition establishes invariant preservation and strict progress. | 10 |
| [Array and logical slice access](../examples/bounded_at.rb) | A two-helper call chain proves that a qualifying slice index stays within the backing array, including overflow safety for its offset. | 7 |
| [Binary search](../examples/binary_search.rb) | For four *arbitrary sorted integers*, including duplicates, the returned index partitions the array into keys below the needle and keys at least equal to it. Quantified loop invariants and a decreasing interval justify the result. The closed main invokes this proved function directly. | 3 |
| [Packet field](../examples/read_packet.rb) | Two integer fields constrained to octets decode an unsigned big-endian payload length, represented by a nonnegative `i64` in `0..=65535`. | 12 |
| [Immutable array-value calls](../examples/array_calls.rb) | A seven-element array crosses the register/stack call boundary; mutating a local copy leaves the caller's input unchanged. The callee proves its result using an entry snapshot. | 11 |
| [Lexical mutable borrow](../examples/local_loan.rb) | An exclusive local borrow can update its owner, but a second overlapping loan is rejected. | 7 |
| [Countdown](../examples/countdown.rb) | The loop maintains a nonnegative counter and strictly decreases until zero. | 0 |

Modules can contain both a parameterized function checked for all legal inputs and a closed `main` fixture. Native code for `main` and its reachable callees is emitted; the verifier does not infer a general property from a single fixture.

### Checked fixed-width arithmetic

See [typed compile-time constants and named capacities](named-capacity-artifact.md) for a concrete configured queue, metadata masks, lexical shadowing and native comparison with literal equivalents.

The [finite-width bitfield library](fixed-width-bitwise.md) adds explicit integer masks, checked shifts and a verified page-status codec, not implicit wrapping arithmetic.

Executable scalar integers have distinct types: signed `i8/i16/i32/i64` and unsigned `u8/u16/u32/u64`. Arithmetic is checked at the declared width. Signed division and remainder reject the minimum representable value combined with divisor -1, even when the mathematical remainder would be zero. There are no implicit integer conversions or wrapping arithmetic operators. Explicit finite-width bitwise operators and checked shift counts have their own semantics, described above. Array indices use `i64` or `u64`; `.len()` returns `u64`. Contracts use exact mathematical arithmetic for supported expressions; division and remainder are not yet specification operators.

```sh
target/debug/rable validate examples/numeric/signed8.rb
target/debug/rable verify --json examples/numeric/negative/overflow_i8.rb
```

The first example returns signed -128. Validation compares the full canonical sign-extended representation `0xffffffffffffff80` in the decoded machine model with the reference semantics, and the OS-visible exit code 128 with the actual Linux process. Narrow unsigned values are zero-extended. The second example produces the concrete boundary counterexample `x=127` for `x+1` in an `i8` body. [Numeric examples](../examples/numeric) exercise every narrow width, array argument passing, multiplication, division and remainder; the [negative suite](../examples/numeric/negative) includes overflow, signed division/remainder edge cases and type mismatches.

### Integer literal notation

Unsuffixed integers can be written in decimal (`1_000`), hexadecimal
(`0xff`), binary (`0b1010_0101`) or octal (`0o755`). Hexadecimal digits
are case-insensitive; prefixes are lowercase. A single underscore may
appear between digits, never immediately after a prefix or at either end.
The spelling denotes the same mathematical integer as its decimal form;
negative numbers still use the ordinary unary minus operator. A literal
does not select a fixed-width type or reinterpret signed bits: `0xff`
fits `u8` but not `i8`. Existing contextual typing, overflow checks and
bounds for array extents, explicit const arguments and payload indices are
unchanged.

See the [native radix example](../examples/numeric/radix_literals.rb).

### Explicit checked conversions

Convert integer types with `cast::<TARGET>(expression)`. A cast preserves the mathematical value and must prove that the target type can represent it; there is no truncation, wrapping, saturation or signed-bit reinterpretation. The compiler checks executable operand arithmetic **before** the conversion, so `cast::<i64>(x + 1)` still overflows for `x: u8` equal to 255. Widening the operand first is the correct implementation when the intended result is 256.

```rust
#[verified]
#[total]
fn narrow(x: i64) -> u8
    requires { 0 <= x && x <= 255 }
    ensures { result == cast::<u8>(x) }
{
    return cast::<u8>(x);
}
```

Contracts may contain casts as long as their target-domain definedness is proved under the surrounding assumptions and short-circuit guards. Unsuffixed operands use their ordinary contextual type (otherwise `i64`), not the cast target; for a larger unsigned constant, declare a typed `u64` binding first. For array lengths use `cast::<u32>(len(array))` when the bound can be proved. Noninteger source/target types are rejected.

```sh
target/debug/rable validate examples/casts/guarded_narrow.rb
target/debug/rable validate examples/casts/mixed_width.rb
target/debug/rable verify --json examples/casts/negative/u64_max_to_signed.rb
```

The [cast fixtures](../examples/casts) include signed widening, signed and unsigned narrowing, signedness changes, length conversion, guarded parametric casts, and mixed-width octet arithmetic. A negative case witnesses the exact value `18446744073709551615`, which is outside signed 64-bit range.

### Nominal owned records

The [owned slot-table artifact](owned-slot-table.md) stores bounded arrays of nominal records and uses exact generation/occupancy checks, whole-cell updates and a checked scalar native observation.

For bounded owned records containing other named records, see the [nested storage metadata state](nested-record-storage.md), including exact by-value snapshots and a checked scalar C entry. The [mutable state extension](owned-record-field-state.md) adds direct typed nested field/subrecord assignment on mutable initialized locals and a bounded exact-frame update loop. The [owned circular queue](owned-queue-artifact.md) uses bounded scalar-array fields and verified dynamic indexed updates for real FIFO transitions.

Define concrete record types with named, typed scalar fields. Records have nominal identity: two distinct struct names cannot be interchanged just because their fields have the same types.

```rust
struct Point { x: i16, y: i16, active: bool }

#[verified]
#[total]
fn sum(p: Point) -> i16
    requires { -100 <= p.x && p.x <= 100 }
    requires { -100 <= p.y && p.y <= 100 }
    ensures { result == old(p).x + old(p).y }
{
    return p.x + p.y;
}

#[verified]
fn main() -> i16 ensures { result == 12 } {
    let x: i16 = 5;
    let y: i16 = 7;
    let point: Point = new Point { active: true, y, x };
    return sum(point);
}
```

Record construction supplies every field exactly once, in any literal order. When a field and its value have the same identifier, `new Point { x, y, active: true }` is short for `new Point { x: x, y: y, active: true }`. Shorthand uses ordinary name lookup and never supplies a default. Field names reserved in expressions (such as `payload`) still require an explicit initializer.

Each initializer is evaluated in source order, then materialized into the declared layout. A mutable owned record local permits exact statically typed field-path or whole-value replacement; immutable locals, parameters and indirect references cannot be mutated this way. Calls receive immutable copies, flattened to canonical scalar ABI words in declaration order. Records contain 1–16 declared fields, with scalar leaves, bounded scalar-array fields, bounded arrays of owned records or nested owned records; total flattened width is at most 32 words and record depth at most eight. References or sums in record fields and arrays of arrays within the owned aggregate ABI are not supported. Whole record-array cells can be replaced; partial assignment through a dynamic element path is not yet admitted. Explicit generic record templates are described below. Verified total helpers may also return these records by value.

```sh
target/debug/rable validate examples/records/point.rb
target/debug/rable validate examples/records/heterogeneous.rb
target/debug/rable certify-linear examples/records/linear_record.rb
target/debug/rable verify --json examples/records/negative/bad_field_contract.rb
```

The [record examples](../examples/records) exercise whole-value replacement, heterogeneous arguments crossing the register/stack boundary, contracts on entry snapshots and linear certification of compatible field arithmetic. In the failing contract, replay yields `p.x=2, p.y=3, p.active=true`.

### Aggregate returns

A verified total helper can return a bounded nominal owned record or a fixed scalar array of 0–16 elements by value. Its postconditions can inspect the complete result and compare it with entry snapshots. The same rules for nominal identity and exact array shape apply to returned values.

```rust
#[verified]
#[total]
fn reverse_pair(a: [i64; 2]) -> [i64; 2]
    ensures { result[0] == old(a)[1] }
    ensures { result[1] == old(a)[0] }
{
    return [a[1], a[0]];
}
```

A caller can assign or copy the returned value, index/project it directly, or pass it to another verified helper. Independent returned copies do not alias. The process entry remains scalar or unit; array and record results from `main` are rejected.

```sh
target/debug/rable validate examples/aggregate-results/returned_arrays.rb
target/debug/rable validate examples/aggregate-results/returned_records.rb
target/debug/rable validate examples/aggregate-results/full_abi.rb
target/debug/rable build-linear examples/aggregate-results/returned_records.rb -o out/points
```

Under the private native ABI, a compiler-generated caller-owned result slot is passed as the first 64-bit argument word, followed by the flattened ordinary arguments. The helper populates every field/element before returning; a zero-length array requires no element writes. This hidden word counts toward the 32-word signature bound, so 31 ordinary words fit and 32 do not when returning an aggregate. No pointer is source-visible. These semantics are exercised by the [aggregate-return examples](../examples/aggregate-results), including independent result copies, empty and 16-element arrays, and the 32-word ABI boundary; no external C aggregate ABI compatibility is claimed.

### Unit enums and exhaustive matching

A non-generic unit-only enum defines 1–16 distinct unit variants. Enum values are nominal: variants of two different enum definitions are not interchangeable. The permitted operations are typed construction (`State::Ready`), equality/inequality, copying, reassignment of a mutable local, pure total function arguments/results, and exhaustive statement matching.

```rust
enum State { Idle, Ready, Done }

#[verified]
#[total]
fn advance(state: State) -> State
    ensures { old(state) != State::Idle || result == State::Ready }
    ensures { old(state) != State::Ready || result == State::Done }
    ensures { old(state) != State::Done || result == State::Idle }
{
    match state {
        State::Idle => { return State::Ready; },
        State::Ready => { return State::Done; },
        State::Done => { return State::Idle; },
    }
}
```

A `match` evaluates its scrutinee once, and must have exactly one arm for every variant of the scrutinee's nominal type. Each arm has its own scope; non-returning paths join as ordinary control flow. Enum arguments and results use one canonical tag word internally, in declaration order. There is no source-visible tag, integer conversion, arithmetic, wildcard match, nested enum in an array/record/reference, or enum process entry result. The separate payload-bearing form is described below.

```sh
target/debug/rable validate examples/enums/transition.rb
target/debug/rable validate examples/enums/copied_state.rb
target/debug/rable build-linear examples/enums/transition.rb -o out/transition
target/debug/rable verify --json examples/enums/negative/false_enum_contract.rb
```

The [enum examples](../examples/enums) exercise calls returning enum values, exhaustive state transitions, independent copies, branches with a common return, and single-variant types. Failing contracts report symbolic counterexamples using named variants (for example `state=Ready`), not raw internal tags.

### Payload-bearing sum types

A nominal enum can carry bounded owned payloads, including scalar payloads such as `enum Maybe { None, Some(i64) }`. Use a qualified constructor for a payload variant, `Maybe::Some(value)`, and a bare constructor for its unit variant, `Maybe::None`. Each exhaustive match arm has exactly the declared number of unique, immutable payload bindings; no wildcard or partial pattern is accepted.

```rust
enum Maybe { None, Some(i64) }

#[verified]
#[total]
fn value(m: Maybe) -> i64
    ensures { !is_variant(m, Maybe::Some) || result == payload(m, Maybe::Some, 0) }
    ensures { !is_variant(m, Maybe::None) || result == 0 }
{
    match m {
        Maybe::None => { return 0; },
        Maybe::Some(v) => { return v; },
    }
}
```

Outside matching, `is_variant(value, E::V)` tests the selected variant and `payload(value, E::V, INDEX_LITERAL)` reads a typed field. The latter is partial: the current variant must match, even in a contract. The logic and interpreter enforce this definedness, and native code retains a tag trap on payload reads. A correct short-circuit guard makes the access safe without exposing raw tags.

Payload sums have at most 16 variants and at most 15 declared logical payload fields across all variants. Concrete fields may be scalar integer/bool, bounded owned records or bounded owned scalar/record arrays. The representation stores one canonical tag followed by flattened variant fields in declaration order: at most 32 words including the tag, with each inactive scalar leaf canonicalized to zero/false. Scalar-only sums retain their prior 16-word limit and same-nominal equality/inequality; equality for an aggregate-payload sum is not admitted. Arguments and results are value copies. A sum result uses the hidden-result-slot ABI, counting its extra pointer toward the 32-word argument limit. Recursive sum payloads, references, arrays of arrays and process entry sum results remain unsupported.


```sh
target/debug/rable validate examples/sums/maybe.rb
target/debug/rable validate examples/sums/reply.rb
target/debug/rable validate examples/sums/full_abi.rb
target/debug/rable build-linear examples/sums/linear_sum.rb -o out/sum
target/debug/rable verify --json examples/sums/negative/false_payload_contract.rb
```

The [sum examples](../examples/sums) exercise guarded payload reads, heterogeneous variants, returned values, independent copies, whole-value equality and the maximum private ABI size. Compatible programs can additionally receive independent linear certificates; guards whose queries are outside that checker’s fragment remain supported only by ordinary verification. A false payload contract can report a named input variant and active field, e.g. `m=Some, m.Some.0=7`.

### Explicit generic records

A scalar record template can declare 1–4 distinct type parameters, used as field types. Every instantiation supplies all concrete scalar arguments explicitly. For example:

```rust
struct Box<T> { value: T }
struct Pair<A, B> { left: A, right: B }

#[verified]
#[total]
fn extract(box: Box<i8>) -> i8
    ensures { result == old(box).value }
{
    return box.value;
}

#[verified]
fn main() -> i8 {
    let box: Box<i8> = new Box<i8> { value: -7 };
    return extract(box);
}
```

Before ordinary MIR lowering, the compiler validates each template, including unused declarations, collects explicit uses, and instantiates bounded concrete nominal record layouts. Used instances then go through the same checking, proof, calling and native-layout pipeline as ordinary records. No dynamic type information, boxing or allocator is required by this representation.

Type arguments are fixed-width integers, bool, bounded owned records (including closed nested generic instances), or one-dimensional arrays of scalars or records within the existing record layout limits. A direct parameter field `value:T` can therefore store a whole aggregate. References, slices, arrays of arrays, enums and sums are not permitted record type arguments. Phantom arguments obey the same limits; recursive record layouts remain rejected. The simple non-const template declaration syntax still restricts fields to builtin scalars or exact bound parameters. There is no record-constructor type-argument inference. Explicit generic functions and scalar generic sums are described below. Every explicit instance retains its full nominal identity: `Box<i8>` and `Box<u8>` are distinct even when their storage occupies the same number of words; even unused type parameters contribute to identity. Generic templates are bounded to 256 concrete instances per program. Compiler-internal nominal names use a reserved prefix that source identifiers may not use.

```sh
target/debug/rable validate examples/generics/boxes.rb
target/debug/rable validate examples/generics/pair_copy.rb
target/debug/rable validate examples/generics/mixed_instances.rb
target/debug/rable build-linear examples/generics/linear_generic.rb -o out/generic
```

The [generic record examples](../examples/generics) exercise different signed/unsigned Box instances, heterogeneous Pair instances, record returns, independent copies, direct projection and compatible linear certification. A refuted contract still reports the concrete source field path (e.g. `b.value=7`) rather than a mangled internal identifier.

### Copy-value record methods

A concrete record defined in the same module can declare nongeneric,
effect-free `#[total]` methods. The first parameter must be
explicitly typed `self: Record` and immutable. Select a method on a local
with an explicit record type (including a parameter), not on an untyped
literal or temporary. The method is lowered to an ordinary call with the
copied receiver as the first argument; it keeps the same contract and ABI
checks as a free function.

```rust
struct Point { x:i16, y:i16 }

impl Point {
    #[total]
    fn get_x(self:Point) -> i16 {
        return self.x;
    }
}

fn main() -> i16 {
    let p:Point = new Point { x:12, y:0 };
    return p.get_x();
}
```

The ordinary project compiler resolves methods by the nominal record
identity, including across module imports and aliases. Use `pub fn` for a
public method on a public record; other methods are private to the record's
defining module. An impl cannot extend an imported record, and method names
cannot themselves be imported as free functions. Standalone AST parsing
and specialized source profiles retain the closed file-local method rules.

An impl on a generic record repeats its binders in order, for example
`impl<T,const N:u64> Buffer<T,const N>`. A method starts with
`self:Buffer<T,const N>`; the first argument is copied exactly as for
an ordinary function. A caller can write `b.at(i)` when `b` explicitly
has type `Buffer<u16,const 4>` or, in a generic function, a type such as
`Buffer<Element,const Length>` forwarding its own binders. Generic methods
may call another method on an explicitly typed receiver in their body.
An unknown type parameter alone cannot select a method: the receiver must
name the declared record template. The compiler specializes the method as
an ordinary generic function with those receiver arguments;
it verifies the instantiated body and the preconditions of each call.
An unused generic declaration is not a proof for all possible instances.
Only fixed-width integer, bool and bounded const receiver arguments are
admitted, including after substitution in a generic caller. The ordinary
non-method generic function argument domain is unchanged.
See the [generic method example](../examples/modules/generic_methods/main.rb).

A method may declare its own explicit type parameters, independently of
the record's parameters. For example, `fn pick<U>(self:Buffer<T,const N>, value:U)->U`
inside `impl<T,const N:u64> Buffer<T,const N>` is called as
`b.pick::<u16>(7)`. The caller supplies only the method-local parameters,
not the already-known receiver parameters. The owner and method parameters
must be distinct; their combined count is at most four. The compiler
requires each type argument to be a scalar (or a forwarded type parameter
which becomes a scalar). In an ordinary non-generic caller, omit the entire
method-local type argument list when each parameter has exact scalar evidence
in a direct argument: an explicitly typed local or parameter, bool literal,
or explicit scalar cast. Receiver parameters remain fixed by the receiver's
type; repeated witnesses must agree. A bare integer, constant name, result
type, field projection, or unsupported shape does not independently supply
method-local evidence. Partial lists, generic-caller inference, local const
parameters, method-local trait bounds, and method-local generics in a
bounded impl are not supported.
See the [method-local generic example](../examples/modules/method_local_generics/main.rb).

Scalar extensions, untyped or temporary receivers, method calls inside
contracts and reference receivers are not supported.
See the separate static trait interface profile below. See the [local example with contracts](../examples/records/methods.rb)
and the [multi-module native example](../examples/modules/value_methods/main.rb).

### Copy-value enum methods

In ordinary source projects an inherent method can also take a local enum
by value. For example, `impl<T> Option<T>` can define
`#[total] pub fn value_or(self: Option<T>, fallback: T) -> T`. Call
`item.value_or(17)` on an explicitly typed `item: Option<u64>`. The
receiver's defining module owns the method even if the caller imports the
type under another name. A concrete call uses the ordinary tagged-sum ABI;
matching and inspecting variants in bodies and contracts obey the same
payload guards as free functions.

Pure, unbounded enum impls can declare explicit method-local types.
For example, `item.ok_or::<bool>(false)` or `item.ok_or(false)` in a non-generic caller converts an `Option<u64>` to
`Result<u64, bool>`: `Some(x)` preserves `x` and `None` preserves the
supplied error. A conversion can return a different declared enum; its type
arguments, like the receiver and method type arguments, must specialize to
fixed-width integers or bools. This does not add methods to heap-backed
or borrowed resources, nor widen the static trait-call profile. See
[the outcome API](../library/outcome.rb) and its
[copy-value client](../library/outcome_methods_example.rb).

### Explicit static trait interfaces

```rust
trait Magnitude { fn magnitude(self:Self) -> u64; }
impl Magnitude for u64 {
    #[total]
    fn magnitude(self:u64) -> u64
        ensures { result == old(self) }
    {
        return self;
    }
}
fn main() -> u64 { return <u64 as Magnitude>::magnitude(42); }
```

A trait is a signature-only interface, not a proof or a runtime object.
The compiler resolves explicit qualification to a concrete ordinary call.
Each implementation states its own contracts; every selected call checks
those concrete preconditions and uses the verified concrete postconditions.
No abstract contracts, dynamic dispatch or inference.
Only scalar and nongeneric copied records are supported as implementers.
Implementations belong in the trait's defining module, and a public trait
can be imported by name. See the [static trait example](../examples/modules/static_traits/main.rb)
and [profile details](static-copy-traits-design.md).

### Explicit static trait bounds

An ordinary total generic function can declare a named trait bound on each
type parameter and qualify its calls explicitly:

```rust
#[total]
fn measure<T:Magnitude>(x:T) -> u64 {
    return <T as Magnitude>::magnitude(x);
}
```

The concrete argument must implement the exact named trait. A generic caller
may forward its own type parameter only with the same declared bound.
The compiler checks unknown members and wrong forwarding even in unused
generic templates, but proves function contracts only on actual concrete
specializations, selecting each concrete implementation without dispatch at
runtime. This signature-only profile allows no abstract proof assumptions,
trait inference, generic implementers or const parameters in bounded
functions. See the [trait bounds example](../examples/modules/trait_bounds/main.rb)
and [profile details](explicit-static-trait-bounds-design.md).

In an ordinary project you may also constrain an inherent method's **receiver
parameters**, for example `impl<T:Rating> Sample<T>`. The bound applies to each
method in that block, not to the record itself. A `Sample<bool>` therefore
remains usable even if no `impl Rating for bool` exists; invoking a method
from the bounded block then fails. Each parameter requires one named trait,
and actual receiver arguments must still be scalars (including `bool`).
Method-local generics in a bounded impl, bounded const parameters and
overlapping method names are not supported. The [bounded methods example](../examples/modules/bounded_methods/main.rb)
uses an imported record and dispatches to two different concrete implementations.

### Explicit const-generic record capacities

```rust
pub struct Buffer<T,const N:u64> {
    data:[T;N], head:u64, count:u64
}
```

Record specializations can now include explicit bounded `u64` const
arguments, such as `Buffer<u16,const 4>` and
`Buffer<u16,const CAPACITY>`. Equal evaluated constants have the same
nominal identity, while different capacities remain distinct even if unused
in the physical layout. Type and const argument kinds are not inferred.
Values range from 0 through 32 and every concrete record still obeys the
32-word flattened layout limit and the existing shared specialization budget.
There are at most four combined type/const parameters per template. A runtime
binding cannot supply a const argument; local shadowing does not capture an
imported constant. Const-bearing record templates may contain a direct
owned child such as `state:SortedValues<T,const N>`, or a one-dimensional
array of those children. Child type arguments follow the existing
scalar/bound type parameter rules. Child const arguments are explicit
bounded literals, the enclosing record's const parameters, or named
constants in its declaration namespace. Direct or mutual recursive
record templates, including zero-length children, remain rejected.
Bounded const-generic functions are described below; const-generic sums
and nonliteral/non-named const argument expressions remain unsupported.

For example, the following declares an outer array of independently
specialized children, rather than flattening every const into one extent.

```rust
const WIDTH:u64 = 2;
struct Inner<const N:u64> { data:[u8;N], flag:bool }
struct Outer<const N:u64> { child:[Inner<const 1>;N], marker:u64 }
```

The [nested const fixture](../formal/lean/fixtures/const-generic-records/nested_const_template.rb)
constructs `Outer<const WIDTH>` using `Outer<const 2>`, initializes its two
children with distinct data and flags, and returns 42 through a typed helper.
The children each have their own extent of one; this is not support for
arbitrary arrays of arrays or recursive aggregate layouts.

```sh
target/debug/rable verify formal/lean/fixtures/const-generic-records/nested_const_template.rb
target/debug/rable validate formal/lean/fixtures/const-generic-records/nested_const_template.rb
```

The [const-generic buffer library](../examples/const-generic-buffer) demonstrates
one actual definition instantiated at 2, 4 and 8 cells, including signed
staging, a circular queue with proved frame/FIFO contracts and both head
and tail wrap, and bounded eight-cell initialization/readback. It covers
zero-length storage, named/literal type equivalence and exact counterexamples
for bounds and a broken frame. The independently linked C wrapper transports
only a scalar input and result, not a public record ABI.

```sh
target/debug/rable validate examples/const-generic-buffer/main.rb
target/debug/rable validate examples/const-generic-buffer/shadow.rb
bash tests/integration/check-const-generic-buffer.sh target/debug/rable
```

### Generic functions

Generic function templates use 1–4 distinct type parameters and are called with explicit type arguments:

```rust
#[verified]
#[total]
fn identity<T>(x: T) -> T
    ensures { result == old(x) }
{
    return x;
}

#[verified]
fn main() -> i16 {
    return identity::<i16>(42);
}
```

Templates can refer to their own bound type parameters in local declarations, record instances and further explicit generic calls. For example, a function can construct a `Box<T>` or return a `Pair<B,A>` from a `Pair<A,B>`. Function type arguments can be fixed-width integers, bool, or a bounded owned value admitted by the private call ABI: a nominal record, enum/sum, a scalar array of length at most 16, or a one-dimensional array of records within the existing layout limits. Even a phantom argument must fit this domain. References, slices, nested arrays and heap handles are not type arguments. For example, `pass::<[u8; 2]>([3, 5])` and `pass::<Box<u8>>(box_value)` are distinct specializations. A record template like `Box<T>` admits bounded owned types but excludes enum and sum fields. Explicit specialization is always available. In an ordinary non-generic caller of a pure generic function, a type argument can also be omitted when a direct parameter of type `T` has unambiguous exact type evidence: a scalar, record, or bounded one-dimensional scalar/record array variable with exact type evidence, named scalar constant, boolean literal or explicit scalar cast. A variable may have an explicit declaration type or derive its evidence from an unannotated let with a boolean, scalar cast or constant, a direct alias of another known variable, or an explicitly instantiated record constructor. For example, `let p = new Pair<bool,i16>{left:true,right:42}; swap(p)` uses the ordinary inferred local type. This evidence does not insert a type annotation or change the typed lowerer's checking of that initializer. A direct call to a non-generic pure function can also supply local evidence from its declared Copy result: if `reading` returns `Sample<i16>`, then `let x = reading(42); value(x)` selects the same instance as `value::<i16>(x)`. This does not infer a producer signature from its consumer. A direct field projection from a known lexical variable of non-generic record type also supplies the field's exact declared Copy type (for example `count(span.bytes)` when `TokenSpan.bytes` is `[u8;6]`), including through nested non-generic records. The same field may initialize an unannotated local that is then used for inference. Indexing a known fixed-size Copy array supplies its exact element type (for example `identity(batch.readings[i])`); index types and bounds are still checked normally. This also covers a local initialized by such an access. Projections through generic record parents, references, slices, arbitrary expression bases, unknown binders, and sum payloads are not inferred. An integer literal, untyped array literal, arithmetic expression or generic-call result does not independently supply local evidence. Method receiver resolution still needs its separate explicit receiver type. The array capacity and nominal identities must match exactly, even when two record layouts have identical size or a capacity is named in one annotation and numeric in another. Structural patterns also supply evidence from a variable with exact type evidence: type-only records such as `Box<Box<T>>` or `Pair<Box<T>,Marker>` match their exact nominal instances, and literal-length arrays such as `[Box<T>;2]` match arrays of the same length and element shape. Nested shapes must remain within the existing finite preprocessing and owned-layout budgets. A mismatch in any part of an argument discards that argument's inferred evidence; no partial match establishes a specialization. Each occurrence of a type binder must agree exactly with other occurrences. A top-level formal array `[T;N]` (where `N` is a declared const binder) can also infer the const value from an actual array's exact canonical length, including direct aliases; its entire element pattern must match. This works for `[Box<T>;N]` too. Const-generic nominal record patterns such as `SensorBank<const N>` or `Buffer<T,const N>` also match exactly typed variables and aliases, including nested record patterns, and supply their declared const arguments as capacity witnesses. This works even if a capacity does not appear in the record's fields; the nominal type identity, not its storage size, identifies the capacity. For example, `let bank = new SensorBank<const 3>{active:1}; free(bank)` selects `free::<const 3>` when its parameter is `SensorBank<const N>`. Named and literal capacities normalize to the same specialization; fixed capacities in patterns and repeated capacity witnesses must agree. Every type and const parameter needs such evidence, and conflicts are rejected. No capacity is inferred from an untyped array literal, a generic-call result, an unsupported projection, or return context. Bare integer literals do not independently select a width, and expected return types, untagged aggregate literals and generic template callers do not infer ordinary function arguments. Method-local inference follows the separate copy-value method profile above. Sums, borrowed types and slices are not part of this inference profile; explicit calls retain their existing type and ABI restrictions. Other arguments are checked with the selected concrete signature, exactly as with explicit specialization. Trait bounds (when declared) remain checked; no overload resolution or implicit numeric conversion is added. Recursion remains unsupported.

The compiler first validates template names and structural type references, including unused declarations. It then expands each reachable concrete instance and checks that concrete function's types, ownership, contracts and termination through ordinary MIR verification. All concrete uses, including dead source branches, are processed. A generic declaration is **not** a universal proof: an otherwise structurally valid but unused body is not checked for every possible type, and one admitted specialization does not establish a different specialization. For example, an arithmetic function may be legal for `i64` but ill-typed for `bool`, while a bounded arithmetic operation can overflow at `i8` and succeed at `i64`.

```sh
target/debug/rable validate examples/generic-functions/identity.rb
target/debug/rable validate examples/generic-functions/inferred_scalars.rb
target/debug/rable validate examples/generic-functions/inferred_copy_values.rb
target/debug/rable validate examples/generic-functions/inferred_structures.rb
target/debug/rable validate examples/generic-functions/inferred_nested_patterns.rb
target/debug/rable validate examples/generic-functions/inferred_const_capacity.rb
target/debug/rable validate examples/generic-functions/inferred_nominal_const_capacity.rb
target/debug/rable validate examples/generic-functions/inferred_local_initializers.rb
target/debug/rable validate examples/generic-functions/inferred_call_result.rb
target/debug/rable validate examples/generic-functions/inferred_record_fields.rb
target/debug/rable validate examples/generic-functions/generic_records.rb
target/debug/rable validate examples/generic-functions/nested_calls.rb
target/debug/rable build-linear examples/generic-functions/linear_generic.rb -o out/generic-fn
target/debug/rable build-object examples/generic-functions/freestanding/entry.rb --entry boot_value -o out/generic-entry.o
```

The [generic function examples](../examples/generic-functions) cover multiple scalar instances, explicit nested calls, generic record and aggregate results, independent linear certification, and a concrete freestanding wrapper. Up to 256 concrete generic function instances are supported separately from the generic record instance cap. Generic templates themselves cannot be native process or freestanding entries; a concrete closed wrapper must choose any needed specializations. Diagnostics and solver traces may include generated function identifiers. The source namespace reserved for generated names is not available to the user.

#### Bounded const-generic functions

A const parameter has the explicit declaration syntax `const N:u64` and
accepts a literal or an exact-u64 compile-time constant in 0..=32.
Type parameters precede const parameters, and a const-only function is
allowed. Calls use the same explicit `const` marker as record instances:

~~~rust
#[verified]
#[total]
fn capacity<const N:u64>() -> u64
    ensures { result == N }
{ return N; }

#[verified]
fn main() -> u64 { return capacity::<const 4>(); }
~~~

Bound const names are immutable typed u64 values in expressions/contract
bounds, array lengths and forwarded explicit const arguments. They may
shadow declared constants, but ordinary local/parameter/pattern/quantifier
binders cannot shadow them inside their function. No dynamic capacity,
inference beyond the explicitly typed array profile above, arbitrary const argument expressions,
const-generic enums or effectful generic functions are admitted. A
generic main remains unsupported. Equivalent literal and named
capacities normalize to the same instance, while distinct capacities
(including unused phantom capacities) retain distinct concrete MIR
identities. Type-only specialization names are unchanged. Existing
layout/ABI limits, source/reference restrictions, specialization budgets
and independent verification of each concrete body still apply.

The [bounded vector](../examples/bounded-vec/README.md) module demonstrates
one reusable `BoundedVec<T,const N:u64>` implementation specialized to
all eight fixed-width integer types and bool at several capacities. Its checked operations use
fully initialized inline storage and by-value snapshot semantics, not an
allocator or heap-owning Vec. Full and zero-sized vectors reject push
without changing contents; peek requires an active index, not just
physical storage bounds.

~~~sh
target/debug/rable validate examples/bounded-vec/main.rb
target/debug/rable validate examples/bounded-vec/widths.rb
target/debug/rable validate examples/bounded-vec/zero.rb
target/debug/rable validate examples/bounded-vec/scope.rb
target/debug/rable validate examples/bounded-vec/integer_extremes.rb
target/debug/rable validate examples/bounded-vec/abi_boundary.rb
target/debug/rable validate examples/bounded-vec/slice_read.rb
~~~

### Bounded lexical slices

Borrow a range of an owned fixed scalar array using Rust-like half-open slice syntax. Unlike the earlier logical slice examples, these are zero-copy views into the original backing local, with lexical shared/exclusive permissions.

```rust
#[verified]
fn main() -> i64 ensures { result == 42 } {
    let mut data: [i64; 3] = [1, 2, 3];
    if true {
        let s: &mut [i64] = &mut data[1..2];
        s[0] = 42;
    }
    return data[1];
}
```

A slice stores the checked offset and length in compiler-generated local temporaries; both endpoints are evaluated once, left to right, using `u64`. It must prove `start <= end <= array_length`. Empty slices at valid endpoints are allowed. Each index must be `u64` and independently satisfy `index < captured_len`; the computed backing index is then checked as well. A valid backing index alone is not enough. `.len()` returns the captured `u64` length, even if the original endpoint variables are subsequently changed.

Shared slices permit other shared borrows and owner reads, but no writes to the borrowed owner. Exclusive slices permit writes through the view, while conservatively blocking direct owner access and all other borrows of that owner until lexical scope exit. This is a whole-owner conflict policy even for disjoint ranges. Whole-slice dereference, reborrowing, escaping/returning/passing a slice, permanent storage and reassignment of a slice binding are unsupported. No heap or raw-pointer arithmetic is introduced by lexical slice construction. Slice accesses in invariants are guarded by the same view-bound definedness rules.

```sh
target/debug/rable validate examples/slices/shared_views.rb
target/debug/rable validate examples/slices/exclusive_write.rb
target/debug/rable validate examples/slices/slice_loop.rb
target/debug/rable build-object examples/slices/freestanding/entry.rb --entry boot_value -o out/slice.o
target/debug/rable verify --json examples/slices/negative/out_of_slice.rb
```

The [slice examples](../examples/slices) include multiple shared views, exclusive writes reflected in the owner, captured endpoints, empty end slices, an inductive loop invariant, and a concrete freestanding wrapper. The negative index example fails for `i=2` in the slice `data[1..3]`, even though the corresponding backing-array index would be valid. This is a narrow verified lexical borrow feature rather than a full Rust slice or general lifetime system.

### Shared fixed-array helper parameters

An internal verified total helper may receive a shared reference to an owned fixed scalar array. This is a limited zero-copy call boundary, distinct from local lexical slices and from passing an array by value.

```rust
#[verified]
#[total]
fn read(r: &[i64; 4], i: u64) -> i64
    requires { i < (*r).len() }
    ensures { result == old(*r)[i] }
{
    return (*r)[i];
}

#[verified]
fn main() -> i64 {
    let data: [i64; 4] = [10, 20, 30, 40];
    let r = &data;
    return read(r, 2);
}
```

A caller can pass a valid existing shared lexical whole-array loan, use `read(&data, i)` directly, or forward a matching shared parameter. Multiple shared arguments may refer to the same owner because the helper can only read; existing exclusive/shared lexical restrictions ensure the owner remains valid and is not mutated through the call. A parameter dereference can also be explicitly copied by value within the ordinary aggregate shape limits.

References denote fixed one-dimensional integer/bool arrays of length 0–256 (subject to verifier resource bounds). The native internal ABI uses one pointer word to compiler-owned storage, including arrays too large for the 16-word by-value ABI. There is no source-visible address, heap, pointer arithmetic/equality, reference return, general pointer storage, or external reference argument ABI. Exclusive reference parameters are supported separately as described below. A caller-owned array remains live across the verified internal call; the verifier uses its immutable value snapshot, while the actual compiled code reads the shared storage directly.

```sh
target/debug/rable validate examples/shared-refs/read.rb
target/debug/rable validate examples/shared-refs/forward_alias.rb
target/debug/rable validate examples/shared-refs/large_array.rb
target/debug/rable validate examples/shared-refs/copy_result.rb
target/debug/rable build-object examples/shared-refs/freestanding/entry.rb --entry boot_value -o out/shared.o
```

The [shared-reference examples](../examples/shared-refs) test direct and lexical shared borrows, forwarding, same-owner aliasing, a 20-element referenced array, an empty array, and an independent aggregate copy returned by a helper. Bounds and false contracts can report exact referent inputs such as `r[0]=7, i=4`. This remains a restricted internal borrowing model rather than a full lifetime system or proof of arbitrary external memory.

### Nonescaping shared owned references

In the pure source profile, explicitly total helpers can accept shared
`&Record` or `&[Record; N]` parameters, including concrete generic record
instances. Borrow a whole owned local, use a matching immutable lexical
loan or forward a matching reference parameter. Read through `*p`;
`old(*p)` describes the referenced value on entry. The shared reference
itself is not a value: only the dereferenced, copied owned aggregate can
be returned, stored or passed by value. Mutable access to the borrowed
owner is forbidden until the lexical loan's scope ends, even if an inner
binding shadows the loan. A call-time borrow reserves the original place
through the remainder of argument evaluation.

The pure language cannot observe an address or mutate a shared referent
through another path. The compiler therefore implements these parameters
with immutable owned value snapshots in the private call ABI, rather than
native reference pointers. The source checker preserves the distinction
between a reference binding and an owned value. The existing aggregate
layout rule and total 32-word call limit apply to these snapshots. This
normalization does not introduce new MIR types or establish a general
lifetime theorem about compiler lowering. The usual MIR proof checks and
independent model validate each lowered instance.

Exclusive aggregate references, field or element borrows, reborrowing,
reference escape, arbitrary address identity, heap references and external
pointer parameters are not supported. See [the executable examples](../examples/shared-owned-refs).

### Nonescaping scalar reference parameters

An explicitly total helper may accept `&T` or `&mut T` for a fixed-width
integer or bool. Use `*p` to read, `*p = value;` to write through an exclusive
reference, and `old(*p)` in a postcondition for the pointee's entry value.
A caller can borrow a whole scalar local, use its matching lexical loan, or
forward a reference parameter with the exact same element type and mutability.
No reference can escape as a return value, field or exported C parameter.

Arguments evaluate left-to-right. A borrow reserves its original place while
later arguments are evaluated. Shared borrows may coexist; an exclusive borrow
conflicts with reading or borrowing that place again. By-value arguments evaluated
before a later mutation keep their earlier values. Exclusive effects are visible
when the call returns, before the next expression is evaluated. A scalar
reference and a reference to a one-element array are *different* source types.

Internally a scalar reference uses the checked one-element array reference ABI.
Only the frontend knows the source distinction. Forwarding passes the same cell;
for a local, the caller snapshots a cell and writes an exclusive result back on
normal return. There is no observable address, pointer arithmetic, heap reference,
unwinding or external pointer interface here. This reuses the bounded array
MIR, verification and execution machinery; it is not a proof of correctness
for the frontend translation. [Executable examples](../examples/scalar-reference-calls).

### Exclusive fixed-array helper references and write effects

Verified internal total helpers may also take an exclusive `&mut [T; N]` parameter and update the underlying owned array. The reference binding itself cannot be reassigned or returned. Its referent may be written using `(*r)[i] = value` when the index is proved safe.

```rust
#[verified]
#[total]
fn set(r: &mut [i64; 2], v: i64) -> i64
    ensures { (*r)[0] == v }
    ensures { (*r)[1] == old(*r)[1] }
    ensures { result == old(*r)[0] }
{
    let before: i64 = (*r)[0];
    (*r)[0] = v;
    return before;
}

#[verified]
fn main() -> i64 ensures { result == 42 } {
    let mut data: [i64; 2] = [7, 9];
    let before: i64 = set(&mut data, 42);
    return data[0];
}
```

An explicitly total helper may also omit its return type or write `-> ()`, and be invoked as a statement such as `set(&mut data, 42);`. Its effects are verified in the same way using postconditions over the updated referent; no dummy scalar result is necessary. Normal unit completion and bare `return;` are supported. Unit is not an ABI parameter type.

The precondition and `old(*r)` denote the entry referent; `(*r)` in a postcondition denotes the new contents. When checking callers, exclusive effects invalidate old current-value facts about the backing owner. The verifier may assume only independently proved postconditions about new contents. A helper without enough postconditions does not establish a caller assertion merely because its implementation happens to make it true. Modified loop owners are similarly treated as changing values at invariant cutpoints.

Exclusive reference arguments may not alias another shared/exclusive argument in the same or nested active call. Each reference reserves its owner when its argument is resolved, before evaluation of later arguments. A by-value argument is materialized immediately, so `first(data, mutate(&mut data))` observes the pre-mutation value of its first argument; `f(&mut data, data[0])` is rejected. Two distinct exclusive owners and an unrelated shared owner are allowed. The actual compiled body writes caller-owned storage through the private internal pointer ABI. A caller may observe the new owner contents when the exclusive borrow ends.

```sh
target/debug/rable validate examples/exclusive-refs/set_value.rb
target/debug/rable validate examples/exclusive-refs/unit_procedure.rb
target/debug/rable validate examples/exclusive-refs/forward_distinct.rb
target/debug/rable validate examples/exclusive-refs/value_snapshot.rb
target/debug/rable validate examples/exclusive-refs/loop_effect.rb
target/debug/rable build-object examples/exclusive-refs/freestanding/entry.rb --entry boot_value -o out/exclusive.o
target/debug/rable verify --json examples/exclusive-refs/negative/unproved_caller_assumption.rb
```

The [exclusive reference examples](../examples/exclusive-refs) test mutation, old/new contracts, distinct owner forwarding, preserved argument-order snapshots, invariant progress, and independently checked pointer stores in the native model. These fixed-array references remain internal and bounded; no raw pointers, concurrency, general effect inference or external reference ABI are claimed.

### Dynamically sized shared slice helper parameters

For the mutable counterpart and a concrete multi-module storage-page fragment, see the [exclusive slice artifact](exclusive-slice-artifact.md).

An internal verified total helper can receive a read-only slice `&[T]` with a dynamic length. A caller supplies an explicit range borrow of an owned fixed scalar array, or forwards an existing shared slice. This is a separate internal ABI from a fixed-array reference: two canonical words carry the backing pointer and captured logical length. The backing array is not copied by native code.

```rust
#[verified]
#[total]
fn read(r: &[i64], i: u64) -> i64
    requires { i < (*r).len() }
    ensures { result == old(*r)[i] }
{
    return (*r)[i];
}

#[verified]
fn main() -> i64 {
    let data: [i64; 4] = [10, 20, 30, 40];
    let s = &data[1..3];
    return read(s, 1);
}
```

Use a shared lexical range view or an explicit direct range argument, e.g. `read(&data[1..3], 1)`. Whole-array-to-slice coercion is not implicit; use `&data[0..data.len()]`. The verifier checks the source extent, captured logical length, and relative index independently of the physical backing bound. The proof-resource profile currently permits backing arrays of length 0–256 and logical slice lengths 0–64, even if the backing is larger. Empty slices at valid endpoints remain allowed.

A helper can forward a matching shared slice but cannot write through it, copy the unsized slice by value, expose its address, escape or return it. A direct call may derive a checked shared child from a shared dynamic slice parameter, or exactly one exclusive child from an exclusive parameter (reserving the entire parent for the call). Both profiles preserve the original parent extent. See [shared windows](../examples/shared-subslices/) and [exclusive windows](../examples/exclusive-subslices/). Multiple shared arguments may alias, while existing reservations prevent a later argument from mutating the active shared owner. The shared mode is strictly read-only; the separate exclusive dynamic slice mode admits checked writes. Neither constitutes a general lifetime system. The native pointer/length representation is independently exercised by the machine model; the verifier uses a bounded logical view of the selected contents.

```sh
target/debug/rable validate examples/shared-slices/read.rb
target/debug/rable validate examples/shared-slices/dynamic_loop.rb
target/debug/rable validate examples/shared-slices/large_backing.rb
target/debug/rable validate examples/shared-slices/exact_cap.rb
target/debug/rable build-object examples/shared-slices/freestanding/entry.rb --entry boot_value -o out/shared-slice.o
```

The [shared-slice examples](../examples/shared-slices) include forwarded same-owner aliases, captured endpoints, an invariant over dynamic length, independent fixed aggregate results, zero-length slices, and the 64-element cap. Counterexamples include exact slice length and active cell values, for example `r.len=2, r[0]=7, i=2` for a relative bounds violation. No independent linear certificate claim is made for unsupported dynamic-slice queries.

### Generic Option and Result as ordinary library types

Explicit generic sums make typed success/failure possible
without a special compiler-provided `Option` or `Result`:

```rust
pub enum Option<T> { None, Some(T) }
pub enum Result<T, E> { Ok(T), Err(E) }
```

Constructors, exhaustive patterns and contract projections explicitly identify
the concrete specialization. For example, `Option::<i64>::Some(42)`,
`Result::<i8, bool>::Err(false)`, and
`payload(value, Option::<i64>::Some, 0)`. Distinct type arguments remain
nominally distinct even when their storage layouts happen to coincide. Payload
projection must be defined under the matching variant.

The [result library example](../examples/result-library) keeps its declarations
and APIs in separate source modules. Its checked arithmetic returns typed
success at the signed/unsigned endpoints and explicit errors for overflow;
its lookup returns `None` at or beyond the logical slice bound instead of
requiring an in-range index. A consumer handles every variant, and the wide
example instantiates the same generic library with `u64` and `bool`. These are
ordinary bounded value APIs, not a heap allocator or a general standard library.

```sh
target/debug/rable validate examples/result-library/main.rb
target/debug/rable validate examples/result-library/wide.rb
target/debug/rable verify --json examples/result-library/negative/wrong_contract.rb
target/debug/rable build-object examples/result-library/main.rb --entry main -o out/result-library.o
```

Generic sums also admit bounded owned record and one-dimensional array payloads,
including arrays of owned records. For example, `Option<Slot>`,
`Result<Handle,bool>` and `Option<[Slot;CAP]>` preserve the concrete nominal
type and immutable copy across private calls. Total flattened words including
the tag are bounded to 32. Recursive sums, nested sums and references as
payloads remain unsupported; generic **functions** and records still specialize
only over scalar parameters. Verification checks concrete executable
specializations, not a universal theorem over every possible generic type.

The [owned result library](../examples/owned-result-library) uses these ordinary
sum declarations for a first-fit slot table. A pure allocation selection
returns a typed handle or exhaustion error; a separate verified commit checks
the current generation and preserves every other slot and the table tag.
Lookup returns a typed slot snapshot or `None` for stale/invalid handles.
A returned array snapshot is independent of later commits and releases. This
is a bounded value model, not an allocator or raw memory interface.

```sh
target/debug/rable validate examples/owned-result-library/main.rb
target/debug/rable validate examples/owned-result-library/wide.rb
bash tests/integration/check-owned-result-library.sh target/debug/rable
```



### Explicit owned initializedness arena

The [owned arena](../examples/owned-arena) builds a two-slot resource API from
ordinary const-generic owned records, typed sums and functions with exact
frame contracts. A handle stores explicit arena identity, slot index and
nonwrapping generation. Allocation chooses an available generation as
`Result<Handle,bool>`; a separate reserve operation checks that choice
against the supplied current state and resets initializedness. Write accepts
only a live identity/index/generation match and sets initializedness. Read
returns `Option<u16>`, never an initialized value from a dead, uninitialized,
stale or foreign handle. Release clears live/initialized/value, retaining the
generation. All failed operations preserve the entire state; successful
mutations preserve the identity and every unrelated cell.

The verified consumer exercises duplicate reserve/release, full and exhausted
storage, release/reuse, a nonwrapping transition from generation 65534 to
65535, invalid indices, stale reads/writes/releases, explicit distinct arena
identities with equal index/generation, and independent owned snapshots.
A separate checked scalar C entry exposes only the primitive input/result.

This is an **explicit bounded value API**, not an allocator or general memory
lifetime guarantee. Arena identities are caller-provided, not globally
unique; independent copies retain identity and may diverge. Handles are
ordinary values and record fields are not an opaque language capability.
Validity is checked against the particular supplied state; no raw pointers,
heap allocation, external aggregate ABI or verified platform memory
management is claimed.

```sh
target/debug/rable validate examples/owned-arena/main.rb
target/debug/rable validate examples/owned-arena/generation_limit.rb
bash tests/integration/check-owned-arena.sh target/debug/rable
```

### Checked half-open range loops and bounded record codec

```rust
for i:u64 in 0..n
    invariant { forall k:u64 in 0..i { out[k] == value } }
{
    out[i] = value;
}
```

Range endpoints are evaluated once, left to right, and snapped before the
immutable explicitly typed induction binder enters scope. The half-open
range uses
compiler-generated bounds invariants and decreasing measure; equal endpoints
enter the proof cutpoint but execute no body, and reversed endpoints skip
the cutpoint/body entirely. Explicit user invariants remain ordinary proof
obligations. There is no implicit user mutation of the induction binder,
nor a silent assumption that arbitrary index expressions are safe.

Ordinary pure range loops admit all eight fixed-width integer types
(`i8/i16/i32/i64/u8/u16/u32/u64`), with both endpoints of the declared
induction type. Signed iteration crosses zero in signed order; neither
an endpoint nor the binder is implicitly cast to u64. The automatic
decreasing measure is mathematical, so a signed range can span more
than the type's positive maximum without evaluating an overflowing
machine subtraction. Every executed increment is checked and justified
by the strict upper bound. This extends only ordinary pure ranges;
specialized I/O and resource profiles retain their own restrictions.

The [typed-range example](../examples/typed_ranges.rb) checks all widths,
ordered, empty and reversed ranges, and continue/break at the extrema
of i64. Its [native acceptance script](../tests/integration/check-typed-ranges.sh)
also compares all 65,536 signed i8 endpoint pairs with a separate
integer-count oracle and rejects a false invariant. The independent Lean
range-loop model still describes its original u64 profile; it is not a
new theorem about native code for all integer types.

The [bounded storage codec](../examples/range-buffer-codec) uses these loops
to checksum and copy a fixed seven-byte record. Its layout is version 1,
payload length 3, a big-endian u16 reading, flags 0..7, and a little-endian
additive checksum of the first five octets. The checksum is a simple
format consistency field, not cryptographic integrity/authentication.
The decoder checks the logical slice length before reading any field, and
its exact contract characterizes every accepted input. Valid records return
`Result<Reading,bool>::Ok`; malformed lengths, tags, flags and checksums
return a typed error. The encoder's exact byte contracts and the enclosing
copy frame imply a roundtrip theorem for all admitted Reading values.
An independent linked C harness checks the full packed scalar observation
against separately calculated record bytes, including boundary values and
noncanonical transport parameters.

```sh
target/debug/rable validate examples/range-buffer-codec/main.rb
target/debug/rable validate examples/range-buffer-codec/roundtrip_exact.rb
bash tests/integration/check-range-buffer-codec.sh target/debug/rable

```


### Bounded in-memory record journal

The [journal example](../examples/range-buffer-codec/journal_main.rb) builds on
the actual storage codec modules rather than reimplementing serialization.
Its two-slot private state contains decoded readings, caller-provided journal
identity, live/initialized flags and nonwrapping generations. Append accepts
exactly valid encoded logical slices when an eligible slot exists. Its
structured outcome separately proves format validity, capacity availability,
and their conjunction as acceptance. A first-fit checked range loop uses
real `continue;` for live or exhausted slots and `break;` at the first
eligible one: the invariant proves every skipped slot unavailable, and
the break preserves the selected index. Unlabeled loop controls target the
nearest active loop; continuing a range takes its checked increment path,
while breaking exits without another increment.

Read requires a live, initialized matching handle and a well-formed decoded
record. Invalidate clears both flags and the stored record while preserving
identity, generation and every unrelated cell. Invalid data, full/exhausted
storage, stale or foreign handles, invalid index, duplicate invalidation and
uninitialized records cannot be confused with accepted results. The concrete
consumer preserves an old owned snapshot, fills both slots, invalidates and
reuses one, and verifies the other slot and selected generation. A separate
program reaches the maximum generation then rejects further allocation.

This is a fixed-size **in-memory record collection with slot reuse**, not
an append-only disk journal, crash recovery, synchronization or platform
memory safety guarantee. Caller-provided identities are not globally unique,
owned copies can diverge, and handles and records are ordinary values.
Only a verified scalar observation is exposed to the independent C harness.

```sh
target/debug/rable validate examples/range-buffer-codec/journal_main.rb
target/debug/rable validate examples/range-buffer-codec/journal_generation_limit.rb
bash tests/integration/check-bounded-record-journal.sh target/debug/rable
```

## Measurement report: a composed executable

The [measurement report](../library/measurement_report.rb) is an ordinary
Rable program, not a proof-only fixture. It imports the reusable
[sorted collection](../library/sorted_values.rb); its typed insert/remove
results contain a nested const-specialized collection state. The program
checks full/empty conditions, removes a faulty measurement, and uses
verified sorted-range and count functions to summarize three batches.

| Batch | Retained values | Query | Minimum / lower median / maximum | Matches |
| --- | --- | --- | --- | --- |
| 1 | -5, 10, 10 | 10 | -5 / 10 / 10 | 2 |
| 2 | -32768, 0, 100, 32767 | 7 | -32768 / 0 / 32767 | 0 |
| Empty | none | 10 | unavailable (default -99) | 0 |

The report packs seven retained samples, two matches, two biased lower
medians and the global width 65535 into one `u64` result:
`0xffff8000800a0207`. Lower median means the lower central observation
when the batch contains an even number of values; it does not average them.
The Linux process exposes only the low byte, 7, as its exit status.

From the workspace, using the toolchain above and a fresh output filename:

```sh
target/debug/rable verify library/measurement_report.rb
mkdir -p out
target/debug/rable build library/measurement_report.rb -o out/measurement-report
./out/measurement-report; echo "$?"                         # 7
target/debug/rable run library/measurement_report.rb; echo "$?"  # 7
target/debug/rable validate library/measurement_report.rb    # 0 on agreement
bash tests/integration/check-measurement-report.sh target/debug/rable
```

The integration check compares the full modeled word and native exit with a
separate list-based oracle and rejects incorrect full-insertion, median and
empty-batch claims. The report uses fixed, initialized batches and bounded
inline storage; it does not read a user dataset or print text, and it
does not establish general heap allocation or a backend correctness theorem.

## Separate abstract collection verification

The explicit commands below (given after `target/debug/rable`) check
separate proof-only resource profiles. They do not grant ordinary executable
admission.

| Command | Scope |
| --- | --- |
| `verify-resource FILE.rb` | Compositional bounded byte-owner contracts. |
| `verify-sequence FILE.rb` | Closed, acyclic single-frame initialized sequence; finite ordinary reserve outcomes. |
| `verify-sequence-module FILE.rb` | Closed main and actual reached helpers, including explicit owner transfer/return and call-scoped whole-owner loans; all reachable modeled outcomes, not a universal proof of arbitrary helper inputs. |

The sequence profiles support bounded concrete scalar, record and array
elements, exact initialized prefixes, immediate conditional copy results
and direct initialized field projection. Successful proof-only JSON has
`proof_verified:true`, but `admitted:false` and
`execution_supported:false`. Unsupported operations or exhausted proof
budgets do not establish success. See the [complete profile restrictions
and report formats](cli.md#experimental-initialized-value-sequence-checker)
and [release scope](research-release.md).

## Compiler boundaries

| Crate | Responsibility |
| --- | --- |
| [rable-syntax](../compiler/rable-syntax) | Parse declarations, checked expressions, contracts, finite-range quantifiers and loop annotations with source spans. |
| [rable-mir](../compiler/rable-mir) | Typecheck and lower the supported subset to basic blocks with typed locals, branches and explicit safety checks. MIR is an explicit-local CFG, not a claim that the input is SSA. |
| [rable-logic](../compiler/rable-logic) | Produce solver obligations and keep the exact admitted MIR with its checks. |
| [rable-codegen](../compiler/rable-codegen) | Lower the admitted entry and its reachable callees via Cranelift; assemble the fixed Linux process entry stub and link a static ELF. Ordinary pure programs have no allocator, C startup or GC; restricted effect profiles use private runtimes. |
| [rable-semantics](../compiler/rable-semantics) | Execute checked MIR and compare its return value with an independent x86-model observation. |
| [rable-cli](../compiler/rable-cli) | Connect the stages, preserve failure diagnostics and compare observable results. |
| [Tessera](../../tessera/) | Elaborate and check explicit dependent proof terms and named modules, independently of MIR admission. |
| [x86-model](../../x86-model/) | Decode and interpret the supported subset of x86-64 instructions from Linux ELF bytes. |

The intended prototype subset is finite-width scalar arithmetic, fixed arrays, bounded nominal owned records, nominal unit enums and payload sums, structured control flow and acyclic calls with scalar, fixed-array, record or sum arguments. Contracts concern mathematical values; executable arithmetic must respect machine bounds. An inductive loop invariant must hold on entry and after a body step, not just for a few sampled iterations. In the ordinary pure MIR profile, every lowered function is verified, whether or not its declaration bears the `#[verified]` marker; omitting the marker cannot bypass verification. `#[total]` adds a well-founded ranking obligation for loops. If a check cannot be discharged, compilation stops.

See [examples](../examples) for the programs, [negative examples](../examples/negative) for deliberately false claims, and [the architectural contract](architecture.md) for the boundaries between crates. Parsing a construct does **not** make it part of the verified executable language. In particular, general heap-owning `Vec<T>`, arbitrary interprocedural calls, general-purpose generic monomorphization (beyond explicit bounded owned record, sum and function templates) and a complete Rust borrow checker are not promises of this MVP. Local, nonescaping shared/exclusive borrows, bounded lexical slices and internal shared/exclusive fixed-array and shared/exclusive dynamic-slice reference parameters are narrower supported features. Calls in executable expressions are restricted to explicitly `#[total]` nonrecursive functions with immutable scalar integer/bool/unit-enum, one-dimensional fixed-array, shared/exclusive fixed-array reference, shared/exclusive dynamic slice, bounded owned record or payload-sum arguments and a scalar integer/bool/unit-enum, unit, or supported bounded aggregate result. Scalar-array arguments contain at most 16 elements; owned record-array arguments use the checked 32-word aggregate layout. Both are copied by value; the internal System V ABI flattens them into scalar words (at most 32 argument words per function including the hidden result slot pointer for aggregate results; zero-length argument arrays contribute none). Calls in specifications, calls to `main`, recursive graphs, nested-array arguments or results, unsupported aggregate shapes and reference arguments outside the supported internal fixed-array and dynamic-slice ABI are rejected. Process entry still returns only an integer, bool or unit. Verification checks callees first and discharges their preconditions at every call site before using their proved postconditions. Fixed arrays, lexical slices, and these internal reference parameters do not stand in for an implemented allocator, general external pointer ABI or full Rust lifetime system.

## What is trusted?

The claim “verified” is relative to the written contract, its translation to logic, the solver, and the implemented semantics. A wrong or incomplete specification can pass. The verifier's private admission type prevents accidental unchecked entry to codegen; it is not an independently checkable proof certificate. Lowering, the verifier, Z3, Cranelift, the linker, the models and the host each have their own possible bugs.

Comparing native Linux, the MIR interpreter and the decoder-driven x86 model for a particular input is an executable **translation check**, not a universal proof that every compiled instruction sequence preserves behavior. The model can compare the full exit argument; a parent observing a real Linux child sees only the low eight bits. The model is not a full Linux kernel or x86 specification; this prototype is not a sandbox or production safety certification.

## Contributing

See [contribution and code style guidelines](CONTRIBUTING.md) and the [code of conduct](CODE_OF_CONDUCT.md). Changes are reviewed as small, tested milestones.

## Inspiration / Acknowledgments

The architectural concept of contracts, verifiable MIR and a formal model of x86-64 is inspired by [**anthropics/rattle**](https://github.com/anthropics/rattle) and its AnTT verification approach. Rable's language, semantics and implementation were developed independently in a clean room. Rable does not claim to implement AnTT, reproduce Rattle, or inherit any of its proofs.
