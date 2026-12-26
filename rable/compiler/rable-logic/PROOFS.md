# Admission of checked MIR

`verify` issues an opaque token containing an owned, exact copy of the input
MIR; neither the token nor its check set has a public constructor. Codegen can
ask whether a particular check ID in a particular function was proved. The
theorem is conditional on valid typed arguments satisfying that function's
preconditions. It is not a theorem about arbitrary machine entry states.

## Verification conditions

For an acyclic path we symbolically substitute current local terms into the
next predicate. For assumption Γ and required predicate P, the validity query
is satisfiability of **Γ ∧ ¬P**. Only UNSAT proves it. This is path-based VC
generation, equivalent to applying assignment substitution in weakest
preconditions; the crate does not implement a general dependent type checker.
Unsatisfiable entry requirements are rejected rather than advertised as a
successful proof. A failed initialization, undefined expression, failed
invariant, inconclusive query, unsupported construct or unmodeled cycle never
grants an admission token.

- Integer inputs range over exactly the declared i8/i16/i32/i64 or u8/u16/u32/u64 representation. Contracts interpret arithmetic in
  the mathematical integers; executable arithmetic separately proves bounds at
  every operation, even if a malformed MIR omitted an explicit check.
  Signed division truncates toward zero. Both machine division and remainder
  exclude division by zero and the signed MIN/-1 pair at the declared width.
- Fixed-size arrays are finite tuples, with symbolic select/store implemented
  by conditional expressions. Element access first proves the index is in
  range, including inside contracts. Boolean operators short circuit. Bounded
  quantifiers range over the half-open interval of *mathematical* integer
  bounds; empty intervals and short-circuit evaluation have their usual values.
- At annotated CFG headers, first prove initialization. Replace precisely a
  **conservative superset** of the initialized locals mutable along a cycle by
  fresh, type-bounded variables. Assume the header invariant for these fresh
  values, then prove preservation at recurrent edges. Exit paths are verified
  for arbitrary states satisfying the invariant. An unannotated residual cycle
  is unsupported. In total functions each recurrent header needs a natural
  ranking measure with nonnegative endpoints and a strict decrease on every
  traversal back to the header; this is termination, not a wall-clock bound.
- `old(parameter)` uses the entry-state value, never the loop header value.
  Locals not yet initialized cannot be read. SSA names in solver constraints
  are generated internally; user names never become SMT-LIB code.
- Unknown is distinct from refuted. A satisfiable negated condition after invariant
  havoc alone means “invariant insufficient,” not “the program actually
  reaches this state.” SAT input candidates are decoded to typed arguments and
  independently replayed by the MIR interpreter. A candidate from an abstract
  path is promoted only for an unambiguous check ID or unique postcondition
  at a unique return site that actually fails during replay. A mismatch
  or exhausted replay budget yields Unknown; successful execution on samples
  is **never** used to admit code.

## Trust boundary and limits

A Linux host with `libz3.so.4` (or `libz3.so`, e.g. a distribution's Z3
runtime package) is required to admit programs. Each SMT question uses a fresh
Z3 context, time/resource limits, a deliberately small SMT-LIB emitter, and
generated scalar identifiers. Error, timeout, malformed model and missing
library all fail closed. There is no solver network service or subprocess.
This release **trusts Z3**; it does not certify Z3 proofs independently. This
is not an implementation of AnTT or a proof that Cranelift preserves every
source program. Emitted-code comparison is a separate layer.

This prototype admits a scalar/fixed-array fragment. No aliasing, general heap,
mutable reference parameters, recursive calls or arbitrary unannotated
cyclic reasoning in the modeled MIR. Shared fixed-array reference parameters
are a restricted read-only exception described below. Source-level nonescaping lexical loans are erased to precise
places by the lowering pass before this verification stage. Tuple
expansion, nesting, explored paths, query sizes, and solver work are limited;
hitting a limit is an inconclusive result, never a proof. Nonlinear or
quantified formulas may be inconclusive. The goal is soundness for this
fragment, not completeness. The trusted base includes the MIR interpretation,
VC generation, solver/runtime library, Rust implementation and host. Source
typing/lowering and native code emission/validation have their own obligations.

## Audit trace

`verify_with_trace` opts into recording real solver interactions in execution
order. It exports the exact SMT-LIB used for each SAT question, including the
model-value request when issued. Each record has a stable traversal-order ID,
function, obligation, and classified solver outcome. The `prove:` prefix
indicates a negated proof goal (UNSAT discharges it); `feasible:` indicates a
precondition/path satisfiability query, for which SAT is expected. Trivial
syntactic discharges do not produce solver queries. SAT models are still
candidates subject to replay; the trace is not a proof certificate, nor a
second admission path. The collector has a separate 64 MiB/8192-record
budget. On exhaustion the affected verification reports Unknown with an
explicit partial-trace reason rather than silently dropping a solver call.

## Nonrecursive calls

Call graph validation includes syntactic edges in dead blocks and checks name
uniqueness, known callees, immutable scalar or fixed scalar-array parameters, exact arity/type,
supported Unit, scalar or fixed scalar aggregate result, explicit totality, no use of main as callee, and absence of
cycles. Call destinations and exclusive-reference effect origins are assignments for loop havoc. Callable parameter bindings cannot be written even by manually constructed MIR; only the separately validated exclusive referent store/effect may update referent contents. The proof
order is deterministic and callee-first.

At each reachable call all argument expressions must be defined with their
machine types. A callee's parameter slots are replaced by actual argument
terms, then the caller must establish each precondition's definedness and
truth. Returned values are abstracted by a fresh type-bounded result. Only a
callee already admitted (including its termination proof) may contribute
its postconditions and their definedness as assumptions. No proof arises
from declarations alone; a weak or missing ensures may make callers
inconclusive. For by-value or shared-reference parameters the entry and final terms are identical. Exclusive reference referents instead have separate old and current terms (see below). Calls are not allowed
in specification expressions.

A modular post-state is an overapproximation: concrete replay now executes
the original whole Program, and SAT models after abstract calls only become
Refuted if the reference model reproduces an unambiguous failing observable
obligation. For direct call-precondition failures, replay matches the callee
and exact caller block/statement location. Every dependency must be admitted
before a caller; a failed helper blocks its dependents. Native implementation
still requires its own separate backend correctness checks.

### Immutable fixed-array call arguments

Helpers also accept one-dimensional fixed arrays of bool or any supported fixed-width integer, each
length from zero through 16 inclusive, provided the signature consumes at
most 32 flattened ABI words (each scalar counts one, each array counts its
length). No nested arrays or mutable parameters
cross this boundary. The proof substitutes the complete finite tuple, not
an opaque array symbol or pointer; every element retains its type range.
A caller's later updates to its own array cannot change the substituted
entry snapshot or the callee's independent value copy. A callee can mutate
its own local copies, but its original parameter slots remain immutable.
Postconditions using old(array)[index] substitute that same entry tuple.
Quantified contracts retain their original bounds and definedness
obligations. Zero-length arrays carry no elements and any executed indexing
must still prove bounds, which is impossible on a reachable path.
Modeled counterexamples expand array input names into individual typed
elements, reconstruct the complete argument shapes and replay the whole
call graph in the reference interpreter.

### Fixed-width arithmetic

All eight integer widths share a single source of representation bounds,
`Ty::integer_bounds()`. Entry variables, loop havoc, modular result variables
and array elements use that exact inclusive interval. Runtime operations
must remain in range; there is no wrap or hidden narrowing. The explicit
MIR signed minimum/-1 division and remainder guards use the operand's actual
width, and executable expression definedness independently checks that pair
if a handwritten MIR omitted a guard. Specification arithmetic operates in
the mathematical integers, including bounded quantifier domains, while
literal nodes must represent a value in their annotated type. Negation
requires a signed integer type. Array indexes remain i64/u64; len remains u64.
Concrete witness replay decodes each scalar and array element at its actual
machine width instead of coercing everything to i64/u64.

### Explicit checked integer casts

A cast preserves the operand's mathematical integer, changing only its type.
It is defined exactly when that value lies in the target representation
interval, regardless of evaluation mode. The operand itself retains its
original mode: runtime arithmetic is checked before conversion; mathematical
contract arithmetic is not silently narrowed to its annotated machine width.
Thus widening a runtime expression cannot rescue an earlier overflow, while
a contract can explicitly cast an unbounded mathematical intermediate when
the new target contains it. Conditional and quantified spec casts obey the
usual guarded definedness rules.

MIR's `Fits(target, value)` now accepts any two integer widths (Math mode
only). It evaluates its operand mathematically and tests the target range;
its definedness obligations must still hold. Executable Cast also independently
constrains the value to the target range, so deleting an explicit check from
manually constructed MIR cannot admit an unsafe conversion. Noninteger
operands or destinations are unsupported. Refuted cast witnesses are
interpreted using the original value's width and replayed against the
reference cast operation. No truncation, saturation, reinterpretation or
implicit conversion is modeled.

### Bounded compositional nominal records

A symbolic record is a heterogeneous finite value tree carrying its exact nominal
name and ordered field layout. The shared MIR layout helper independently bounds
depth (8), immediate field count (1..16), and flattened scalar word count (32).
Scalar integer/Boolean leaves, recursively owned nominal records, and bounded
one-dimensional scalar arrays are admitted as fields. References, slices,
arrays of records, nested arrays and sums are not record fields. The verifier reconstructs a consistent nominal type table recursively
from all MIR type annotations, including those in dead blocks; conflicting
layouts under one name (also across nested children), recursive nominal
trees, empty/oversized records, duplicate field names, unsupported aggregate
return types, and malformed construction or projection indices/types are
rejected. Each input record leaf becomes a separate typed SMT variable,
constrained by its own width or Boolean sort. Construction checks each field in the current evaluation
mode. Projection reads the corresponding exact immediate value (which can itself be
a complete checked subrecord); records have no
pointer identity or field-mutation operation in the modeled MIR.

Assignments and loop havoc preserve record value semantics. An old snapshot
or local copy keeps its previous field tuple when the original local is
reassigned. Immutable record parameters can cross the verified call boundary
by value, charged one ABI word per flattened scalar leaf against the existing 32-word cap;
postconditions use the copied typed field terms. Nominally different records
cannot be substituted merely because their layouts coincide. As before,
callee-before-caller admission and replay remain required. Counterexamples
name complete record paths such as `parameter.inner.field`, reconstructing
the exact nested nominal type and typed scalar leaves in the reference interpreter. Linear arithmetic
on scalar fields can use the existing independent linear certificate path;
no new solver theory or unsupported whole-record equality is assumed.

### Checked aggregate results

A verified, explicitly total helper may also return a one-dimensional fixed
scalar array (0..16 elements) or bounded compositional nominal record
(1..32 flattened scalar words, at most 8 record levels).
Process entry remains non-aggregate. All aggregate-return signatures require
immutable ABI-admitted parameters, including for standalone functions; the
existing 32-word cap includes one hidden caller-owned result-slot argument
for an aggregate return. There is no source-visible pointer or alias.

The helper must prove every postcondition `result[index]` or `result.field`
against the complete exact returned tuple. At a verified call boundary, the
caller receives a fresh type-bounded tuple and assumes only independently
admitted postconditions and their definedness, just as for scalar results.
Each call has independent fresh fields/elements. Copies and old snapshots
preserve previous tuples, and a weak contract does not magically imply
identity. A SAT model of this overapproximation becomes Refuted only when
whole-program replay reproduces the failure at an unambiguous obligation.
Malformed constructor shapes, mismatched nominal/array returns, aggregate
main results, unsupported nested shapes, and wrong arity/flattened ABI signatures cannot
produce an admission token. Linear formulas involving the scalar fields
of an aggregate result remain eligible for independent contradiction
certificate replay.

### Nominal unit enums

A unit enum is modeled using its declaration-order tag encoded as SMT Int,
but the symbolic type remains the exact nominal enum name and ordered
variant list. Every fresh enum variable (function inputs, loop havoc, and
modular call results) receives a mandatory domain constraint
`0 <= tag < variant_count`. Typed constructors admit only declaration
indices in that domain. No implicit conversion, arithmetic, ordering,
indexing, or quantification over enum tags is available; only Eq/Ne on the
same nominal type. Enums use one scalar ABI word without expanding the
allowed scalar element/field types of arrays or records. A main result
cannot be enum. All type occurrences, including dead blocks, pass nominal
layout consistency checks jointly with records.

An exhaustive source match lowers to checked branch control flow; every arm
has an exact nominal equality branch, including the final one. The unmatched
fallback is an explicit Unreachable terminator. Its infeasibility is justified
by the exact enum domain and negation of the earlier variant tests; no check
ID is fabricated for an unreachable arm. Since the domain and equality formulas are linear, eligible
queries may also be certified by the independent linear certificate layer.
For a SAT witness, replay first decodes the canonical numeric tag against
the exact variant list into the reference enum value. Only after a concrete
failure is confirmed do diagnostics display the corresponding user-facing
variant name, never an unlabeled or invented tag.

### Payload sums

A nominal payload sum uses one mathematical tag and a declaration-order tuple
of logical payload fields (all variants' fields, not just the active variant).
Each field is a scalar or an exact bounded owned record/array term, including
zero-sized arrays. A valid layout has 1..16 distinct variants, 1..15 declared
payload fields, at most 32 flattened words including the tag, with the original
16-word cap retained for scalar-only sums. The symbolic slot index counts
logical fields, not ABI word offsets. Every fresh symbolic sum has tag in
0..variant_count, range constraints on every scalar leaf, and for each leaf of
a variant's owned field a disjunction (tag == variant || leaf == default).
Defaults are zero or false; even zero-length element nominal identities are
checked separately. Constructor terms independently fill non-active slots with
these recursive defaults. Inactive slots remain canonical under loop havoc and
abstract returned values. Equality/inequality compare tag and all slots only
on identical scalar-only nominal sum types. Aggregate sum equality is not a
language operation; the internal default predicates do not introduce general
aggregate equality. Sums are not integers and cannot be cast, indexed,
nested in other sums or existing aggregates, or used in arithmetic.

The typed internal tag projection has type u64. Payload projection is
partial in both executable and mathematical contexts: it creates a
definedness obligation requiring the correct tag, and remains subject to
ordinary short-circuit guards. Runtime constructor fields obey their
machine types; spec-field expressions retain mathematical arithmetic.
Helpers may take sums by value and return canonical sums by value, using
the same closed DAG admission and hidden result-word cap as other fixed
aggregates. Source-owned parameters remain immutable; calls and whole
local replacements do not alias earlier copies. Shape/type/index checks
are enforced even on MIR in dead blocks.

Raw SAT input witnesses contain a numeric tag and all slots. Replay verifies
the complete typed model including zero/false inactive fields, reconstructs
only the active nominal payload in the reference interpreter, and after a
confirmed failure renders the variant name and active labels such as
arg.Some.0 or arg.Some.0[1].field. Inactive slots do not appear in reports. Simple scalar tag and
payload formulas can be independently linearly certified; guarded/quantified
obligations outside that fragment remain unsupported by the certificate path
but may be proved by ordinary verification.

### Scalar generic records

Generic record templates are not a separate solver theory or an admission
mechanism. The frontend monomorphizes each explicit type argument list to a
distinct concrete nominal record with fully substituted scalar field types.
The verifier receives those ordinary concrete MIR records and applies all
the same nominal layout consistency, per-field type/width, constructor,
projection, call ABI, result-contract, and snapshot checks. It does not
assume a template theorem, trust the spelling of a mangled name as evidence
of a field type, or reuse a proof from a different instantiation. The
verification token still binds the exact concrete MIR; distinct instances
remain nominally distinct, even if a template's unused parameter happens
to yield identical structural layouts. Malformed occurrences that reuse a
nominal identity with a different layout are rejected.

### Closed freestanding entry boundary

Ordinary MIR admission and independent linear certification concern the
entire concrete program; neither requires a function named main. They may
admit functions with typed parameters, explicit entry preconditions,
supported aggregate results, or a proof that establishes safety without a
source-level totality promise. A native freestanding object's external
entry is intentionally narrower. After whole-module admission, a separate
entry-policy check requires the selected source function to be explicitly
verified and total, parameterless, scalar-result (or unit), and free of
conditional preconditions (literal true alone is permitted). This is
necessary because an arbitrary external caller cannot be assumed to supply
values satisfying an internal contract. Internal helper calls retain their
usual verified typed ABI and precondition proofs.

A successful ordinary or independent linear proof token by itself is not
authorization to export an arbitrary function: the target must validate the
exact selected entry against that closed boundary. A false contract in any
function still blocks the entire module, even if the native target would
emit only the chosen entry's reachable helper graph. The relocatable object
does not by itself establish stack setup, interrupt safety, OS integration,
or bootability.

### Explicit generic function instances

As with scalar generic records, a generic function template is not a
universally quantified proof term or a theorem available for other
instantiations. The frontend emits concrete functions with deterministic
distinct names, fully substituted parameters, return types, contracts
and callee names. Ordinary MIR verification checks each instantiated
function independently, with its own exact scalar widths and nominal
aggregate types, and admits callers only after their actual concrete
callee contracts have been established. A good integer instantiation
cannot confer admission on a failing different width or Boolean
instantiation. The whole program is rejected if any emitted instance
cannot be admitted; traces and concrete counterexamples may identify
the generated instance name. Uninstantiated templates have no executable
MIR and provide no theorem or proof capability. They are subject to
frontend structural validation, not universal operation correctness.
Independent linear certification likewise checks actual queries generated
for concrete admitted instances, not a generic proof claim.

### Lexical fixed-array slices

Runtime slice operations lower to a captured offset/length, separate
relative slice-bound checks, checked backing-index arithmetic, and the
ordinary fixed-array accesses. No new runtime reference representation is
admitted by the verifier. A specification-only logical SliceIndex has
one-dimensional scalar-array backing, u64-annotated offset, length and
relative index, and the exact element result type. Its definedness requires
nonnegative mathematical coordinates, an entire interval within the
backing array, a relative index smaller than the captured length, and the
physical sum of offset and relative index within the backing array.
Mathematical coordinates may have intermediate values outside their
annotations, so these conditions are explicit rather than implied by
unsigned typing. A physically valid backing index alone cannot discharge
an out-of-slice access.

After discharging those guards, logical selection is the ordinary finite
tuple selection at the mathematical physical index. Guards retain their
short-circuit and quantified context; no runtime SliceIndex is accepted,
including within syntactically dead runtime expressions. Negative witnesses
are replayed against the same conceptual slice bounds, and malformed logical
annotations fail closed. Linear interval/length obligations remain eligible
for independent certification; queries involving general array selection can
fall outside the current certificate fragment.

### Internal shared array reference arguments

A shared reference parameter is modeled by an immutable typed snapshot of
the complete one-dimensional scalar array, not by an address or arithmetic
pointer variable. Fresh such parameters introduce one bounded symbolic
scalar per referent element. A direct immutable Borrow at a call wraps the
current initialized owned array value; dereference unwraps the corresponding
value, and an old dereference reads the parameter's entry snapshot. Call
substitution passes the exact referent tuple, so aliasing the same owner
twice correctly substitutes equal values, while independent parameters
are verified over all typed input tuples. Shared references cannot mutate
their referent and do not havoc the caller's owner. Native zero-copy
reference forwarding is a distinct implementation obligation, not a
claim that the logical snapshot carries physical addresses.

Only immutable, non-main, explicitly total functions with an admitted
internal signature can have shared reference parameters. They contribute
one word each to that signature, including the existing aggregate-result
word rule. Reference values cannot inhabit ordinary locals, results,
records or arrays; no assignment or store targets a shared reference.
The structural scanner validates reference operand use even in dead MIR:
a direct call argument is a correctly typed immutable Borrow of an owned
local array or a forwarded reference parameter, and dereference reads a
reference parameter (or its old value in a postcondition). Arithmetic,
equality, conversion, and escape of reference values are rejected. Element
indexing still requires the ordinary independent bounds proof; the
reference abstraction does not imply any index is valid. Replay reconstructs
a typed SharedArray input value using source field labels such as r[0],
never a host pointer. The native calling convention must guarantee a live,
initialized backing array; source lexical loan checking enforces that
boundary. This model does not prove arbitrary hardware memory behavior.


### Internal exclusive array reference effects

An exclusive parameter has the same typed, address-free referent
representation as a shared parameter, but its binding remains immutable
while an explicit dereferenced indexed assignment updates its current
referent tuple. This independently proves exact element type and index
bounds. Entry terms are never overwritten, so a postcondition may relate
the updated referent to `old(*r)`. Both reference modes are restricted to
internal explicitly total helpers, no escaping reference values, no
reinterpretation of scalar or machine addresses. Even dead MIR is
checked for mode, declaration, exact type, valid argument origin and
alias conflicts. The owner of a direct exclusive borrow must be a mutable
initialized owned array. Forwarding a reference parameter cannot create a
different mutability/type. Distinct slots at the caller denote disjoint
owned arrays or already validated reference origins; repeated shared
origins are allowed, but every duplicate involving an exclusive origin is
rejected.

At a modular call, the preconditions use original actual argument
snapshots. The postcondition substitution binds all exclusive parameters
to fresh exact-typed referent tuples, retains the original tuples as old
values, and binds the returned value to a fresh result. Only the already
admitted callee's postconditions (including expression definedness) may
constrain those fresh terms. The caller's affected owned array or
forwarded parameter receives the corresponding updated referent; all
other slots and old snapshots remain unchanged. No stale equality is
assumed for changed memory. A weak postcondition cannot justify any
unstated frame property even if a particular implementation happens to
preserve it. Loop abstraction havocs both direct dereferenced stores and
all exclusive call origins, including calls inside nested loops. The
source frontend must enforce lexical and transient argument-evaluation
loans; native code must implement the live/disjoint ABI. Counterexamples
for exclusive parameters reconstruct typed ExclusiveArray values, not
addresses, and require independent trace replay. The model establishes no
claim about externally aliased, concurrent, or arbitrary hardware memory.


A Unit-returning total procedure follows the same call proof and effects
rules: there is exactly one Unit logical value (no SMT input/result
variable, return word or hidden result buffer). Preconditions and
postconditions, including exclusive writeback, are still mandatory proof
obligations. Unit is not an allowed internal parameter type.


### Internal shared dynamic slice parameters

A `&[T]` parameter is a read-only finite view, with the exact scalar
element type, a fixed array backing tuple, mathematical start offset,
and logical length. A fresh symbolic parameter has 64 typed cells,
start zero and length constrained to the inclusive interval 0..64.
Cells beyond the actual length are unobservable. A call may borrow a
subrange of an initialized fixed scalar array of up to 256 elements:
the actual argument uses the backing tuple and captured u64 start and
length, proving the complete nonnegative interval, length cap, and
backing extent before substituting the view for the parameter. Forwarding
passes the same view. No new mutation footprint, and the same owner
cannot be simultaneously borrowed through an exclusive argument. This
restriction also applies independently to malformed dead MIR.

Only a direct parameter dereference (including its entry snapshot in a
postcondition) can supply an unsized slice operand to Index or Len; no
storable slice, direct equality, escape, raw address or mutation.
Length observes the precise logical length, not capacity or physical
backing size. Index requires independent exact nonnegative relative and
physical bounds and complete view extent even in mathematical contracts.
Selection computes `start + index` in mathematical integers, not modulo
u64; a valid guard makes every selected physical cell exact. Constant
in-range selection is simplified without skipping the guard. On a
counterexample the independent interpreter receives a SharedSlice with
exactly its active length and cells; inactive symbolic cells are omitted
from the reported witness. The internal native ABI counts two words
(pointer and length) per shared slice. This logical verification does
not assert hardware pointer provenance or guarantee unrestricted slice
size. The 64-cell limit is a current proof profile; dynamic selections
often fall outside the independent linear certificate grammar, while
length-only contracts and some constant selections remain certifiable.


### Exclusive dynamic slice effects

An exclusive `&mut [T]` shares the finite view representation of a
shared slice but is a distinct immutable parameter capability. Only
this mode can target a dereferenced relative indexed assignment. The
verifier proves the full view extent, relative index bound and resulting
physical index independently, and updates exactly that backing cell.
The view's start and length remain unchanged; an old view continues
to denote its original backing values. No whole-reference assignment,
mutable slice coercion or escape is admitted.

At a modular call the caller's exact old view passes to the verified
callee's preconditions. For each exclusive actual, the post-state view
retains its immutable start and length. Every physical cell j becomes
a fresh typed scalar if start <= j < start + length, otherwise exactly
the previous cell. This mathematical piecewise update represents all
possible within-view contents while preserving the outside interval
even if the callee has no postcondition; an empty view admits no changes
at all. No unproved frame condition is assumed for active cells. The
admitted callee's postconditions constrain the fresh current view and
return value with the original old view. A direct borrow writes the
whole logical backing update to the original owner, a forwarded parameter
receives exactly the new view, and unrelated owners are unchanged. The
whole-owner alias restriction still forbids any repeated origin involving
exclusive mode, even apparently disjoint intervals.

Loop abstraction tracks both direct relative stores and every exclusive
mutation origin. Havoc of a mutable view preserves its extent and outside
frame by the same piecewise update, while conservatively forgetting active
cells. An owned backing-array origin may be wholly havoced in a loop and
thus can require an explicit frame invariant. Formulas use mathematical
offsets and retain the independent bounds obligations; no arithmetic
wrap or reliance on a physical bound in place of a relative bound.
If the resulting formulas exceed the proof engine's finite resource
limits, admission remains inconclusive. The independent linear
certificate fragment can cover literal geometry and length-only cases;
variable interval selection/ite formulas can remain unsupported.
ExclusiveSlice replay reconstructs actual active typed cells and length,
never exposes the inactive symbolic capacity, and requires concrete
interpreter reproduction of a claimed failure. This model does not itself
prove the compiler's native pointer or borrow-checking implementation.

### Exact finite quantifier translation for modular slice contracts

A dynamic slice length is an integer in the inclusive interval 0..64 by
the current admitted ABI/proof profile. In straight-line function proofs,
including their modular callee pre/postcondition substitutions, a
mathematical quantifier with an exact nonnegative literal lower endpoint
L and a direct typed slice length upper endpoint H represented by a fresh
scalar symbol can be translated to a finite guarded formula over candidate
integers L through 63. We emit a separate obligation 0 <= H <= 64. Under
that established invariant,

* universal truth is the conjunction of `k < H => body(k)`;
* existential truth is the disjunction of `k < H && body(k)`.

Fully literal mathematical intervals of at most 64 elements also admit
exact enumeration (including negative bounds, or values beyond the
machine representation in mathematical specifications), with every
enumerated member unconditionally active. An empty candidate list gives
true for universal and false for existential. Exact non-overflowing host
i128 addition/subtraction of SMT numeral atoms is folded mathematically;
if host arithmetic cannot represent the result the original SMT term is
retained. In executable expressions the existing representation guards
are still mandatory, independently of folding. This makes captured
literal slice endpoints and len-1 literal values without assuming any
machine wrap. The enumeration is exact, not sampling or a test bound. Body-definedness is separately translated
as a finite suffix chain: when k is inactive, every later candidate is
inactive; otherwise establish the body's definedness and require the next
suffix only when the universal body remains true or the existential body
remains false. Thus both predicates preserve ascending short circuit,
including a reached invalid index and an unreachable invalid index after
the decisive element. Nested guarded terms and resource limits remain
fail-closed.

In functions with loop annotations we uniformly retain the original
SMT quantified translation (including callee contracts) so inductive
invariants and consequences retain the same quantified form. The two
formula strategies are logically equivalent on the bounded slice domain;
the choice affects solver usability, not proof semantics. All other quantifier bounds (including composite substituted extent
expressions that cannot be folded) retain the general mathematical
translation. Finite expansion is transactional: provisional guards and
bound-variable environments are isolated, and a local formula-size or
translation-work failure falls back to the exact original quantified
formula. Other translation/type failures propagate. Attempted work is
charged against the existing deterministic expression budget, with a
bounded allocation for the attempt and budget left for fallback. No
solver timeout or proof size limit was raised; an exhausted overall
budget is still inconclusive. The finite translation enables modular composition of the
actual page-buffer fill and header frame contracts, while independently
checked false frames still refute with concrete typed replay witnesses.
### Typed owned record field updates

A field assignment uses a nonempty bounded path of declaration field
indices, not flattened memory offsets. The independently validated root
must be an initialized mutable owned record local (never a parameter or
reference). The shared structural layout helper determines the exact
terminal type, including nominal identity for a whole subrecord. The
verifier checks mutability, exact path/type and nonparameter status even
in syntactically present dead blocks, and checks initialization before an
actual reachable update. Constructor/field shapes and all nominal
identities remain independently validated.

The RHS is evaluated first, with its normal safety/definedness
obligations, then the update recursively rebuilds the exact record value
tree along one path. At each ancestor only the selected immediate child
is replaced; every sibling term is preserved, and all prior copies or
entry snapshots retain their earlier values. A source RHS call can
mutate a disjoint owner before the final field assignment without changing
that evaluation order. Record parameters and references are not mutable
record roots; field updates create no new alias or pointer semantics.
Loop abstraction conservatively havocs the whole changed record root,
so any preserved sibling properties needed across a loop must be made
explicit in its invariant. Whole-record equality remains unsupported.
False field-frame contracts are refuted only by typed independent replay
of their actual nested input leaves, not by an abstract SAT model alone.


### Bounded owned scalar-array fields and indexed places

The same bounded recursive record layout permits scalar-array fields of
length 0..32 (all element words count toward the complete 32-word record
budget). An empty array field is a legitimate zero-width owned value when
the complete record has positive storage. All record identities include
the exact array element type and extent. The symbolic tree retains an
exact typed tuple for each array field, so projection, length, indexing,
whole-field replacement and nested snapshots compose without aliases or
pointer identities. Replay labels each active scalar as a full path such
as `p.inner.data[1]`, rebuilding both nested record and array values in
the independent interpreter.

A FieldIndex place must identify a nonempty statically valid record
field path whose exact terminal type is a scalar array. The root must be
an initialized mutable owned nonparameter record. Static validation
rejects malformed or wrong-mode paths and element/index annotations
even in dead statements, while reachable writes also prove independent
relative bounds 0 <= i < terminal length, including the impossible
empty-array store. A larger flattened parent layout is not evidence that
an out-of-range relative index is valid. The RHS is evaluated first and
captured before the index; the current root is read after the index.
Only the selected array cell is updated, the array tuple is recursively
written back into the original path, and every other field/cell and old
snapshot is unchanged. Loop abstraction conservatively havocs the whole
owned root so an explicit invariant must retain any required frame
property. No partially initialized record, heap allocation, raw pointer,
or dynamic path beyond one scalar array index is admitted. Literal cell
updates can use independent exact linear certificates; general symbolic
indices and quantified frame properties depend on the ordinary solver
when outside that fragment.

### Exact finite-word bitwise operators and checked shift counts

A finite bitwise expression is distinct from unbounded mathematical
specification arithmetic. For each admitted integer width 8/16/32/64,
the exact mathematical operand must satisfy its declared signed/unsigned
representation bounds in both Math and Exec modes before conversion to
the declared finite bitvector (`int2bv(width)`) when a nontrivial
bitvector operation is needed. Same-type bitwise binary operations use
SMT `bvand`, `bvor`, `bvxor`. Complement has the exact arithmetic
identity -1-x for a signed representable word and (2^width-1)-x for an
unsigned representable word. Shifts require an exactly typed u64 count and independently prove
0 <= count < width before conversion and `bvshl`, `bvashr` or `bvlshr`.
Converting that proven count to the left word cannot lose bits, and no
proof relies on a processor masking an excessive shift count.

The bitvector result is interpreted back into the mathematical integer
domain: unsigned uses `bv2int`; signed tests the high bit and subtracts
2^width exactly when it is set. Consequently left shift truncates the
word, signed right shift extends its sign, unsigned right shift fills
with zero, and no ordinary checked arithmetic overflow rule is relaxed.
The translator also uses exact same-word identities for literal zero,
literal all-ones, syntactically identical operands, and a literal zero
shift; these identities are applied only after emitting every operand
and count guard, including those for logically eliminated operands.
There is no speculative equivalence, ordinary overflow relaxation or
nontrivial shift rewrite. These domain/shift guards participate in lazy
Boolean and quantified definedness exactly like existing partial
mathematical operations. A
failed count or representation obligation is refuted only by genuine
typed independent reference replay. Mixed width/signedness, noninteger
operands and mismatched result/count annotations reject even in dead MIR.

Mixed Int/bitvector formulas can be substantially harder than linear
integer arithmetic. Exact formulas remain subject to the existing solver
resource/timeout limits; a valid property that returns Unknown is not
admitted. The independent linear certificate profile explicitly excludes
all syntactically present finite-word operations (including dead or
unobserved values), even where the actual safety guards alone are linear.
The scanner records that presence in the private verified-program token
bound to the exact MIR, and linear certification refuses it. This avoids
advertising a linear proof of the unsupported operation semantics.

For composition of finite operations, the symbolic value retains both its
exact mathematical integer interpretation and its canonical declared-width
bitvector term. A subsequent same-width word operation reuses those bits,
rather than repeatedly converting `int2bv(bv2int(...))`. The two terms
denote the same finite value under the independently established operand
and count guards. Equal-width, equal-signedness finite values compare
their bits exactly: the corresponding mathematical interpretation is
injective. Comparison against a plain mathematical integer expression is
equivalent to that plain value being within the declared representation
and having equal finite bits. An out-of-range plain expression is
therefore unequal, not implicitly reduced modulo the declared width and
not newly undefined. If both representations already have pure
mathematical integer terms (e.g. arithmetic complement), ordinary integer
equality is retained instead; either encoding is exact.

Copying symbolic values retains both terms; scalar arithmetic and
symbolic conditional stores may discard the word metadata and retain
only the exact integer term, never associate stale bits with a changed
value. All operand/count definedness guards remain mandatory. This exact
representation avoids unnecessary mixed-theory solver work in chained
mask updates and nibble inversion; it does not increase solver budgets,
guess bit identities, or guarantee every mixed integer/bitvector theorem.

### Portable independent linear proof replay

The portable proof API produces data, not an admission capability. It
binds the complete source-derived typed Program by the canonical
versioned MIR byte encoding, including spans and ordered semantic
components. Each query record has a consecutive global zero-based ID,
exact function/obligation label, the exact base SMT-LIB query (no
follow-up model command), and one piece of independently checkable
evidence. Generation runs the ordinary bounded VC traversal with a
candidate-producing Z3 oracle. For every UNSAT response the existing
independent linear contradiction checker validates the actual script and
all branch certificates; for every SAT response an independent linear
formula/model checker validates a complete assignment to every declared
integer/Boolean symbol, including auxiliary modular results and havoced
locals, and not only observable input parameters. Assignments are
strictly ordered by variable name and retain canonical integer/Boolean
values. Generation fails if any query, evidence, profile or the original
program verification fails; an ordinary solver SAT answer alone is not
a satisfying-assignment certificate.

Checking takes a freshly lowered Program and the untrusted proof data.
It checks canonical bytes, regenerates every actual obligation through
the same ordinary VC traversal, and requires one-to-one exact ordered
query identity. The replay oracle validates each supplied contradiction
or satisfying assignment against the actual regenerated query and never
calls Z3. SAT path feasibility and nonvacuous entry preconditions are
therefore independently checked, not assumed; a verified satisfying
assignment for a negated proof obligation still means the proof fails.
Only after the traversal has fully admitted the program, with no missing,
extra, reordered or invalid evidence, can the newly constructed private
VerifiedProgram be returned. No serialized VerifiedProgram is accepted.
A unit test forbids every solver call (panic on attempted call) during
successful and unsuccessful replay.

Both generation and checking bound query count, aggregate byte storage,
the number of multipliers, individual branches/rows and complete model
width; checking preflights these limits before replay. The actual solver
query and normalizer budgets are unchanged. Any unsupported query form,
invalid evidence, or exhausted resource fails closed; the portable
profile also excludes finite-word operations syntactically, even when
their safety guards alone are linear. This does not claim independent
proof of unrestricted bitvector or nonlinear semantics. The canonical
identity is exact raw bytes and deterministic query recomputation, not
a digital signature, cryptographic trust claim, or substitute for the
trusted VC generator. The ordinary verify/certify-linear paths remain
separate. Replaying a portable proof also does not prove that the claimed
source contract itself expresses the user's intended requirements.

### Bounded owned record arrays

Arrays of exact nominal records (including zero-length arrays) use recursive
extensional symbolic terms. Array selection and replacement recurse through each
record field, and through nested owned arrays/records, using the same index
predicate for every leaf of the selected cell. The independent index obligation
is relative to the array length, never the number of flattened words in its
parent. All other cells and sibling fields retain their precise old terms;
loop cutpoints conservatively havoc the entire modified owned root. Record-array
entry and return terms use exact flattened ABI bounds; the element declaration
is validated even at length zero. No whole-record or whole-record-array equality
is supported. A false postcondition is reported as a concrete counterexample
only after the independent MIR interpreter replays the full typed value tree
(named fields and indexed cells). Linear certificates are available when the
actual generated formulas fit the existing linear profile; dynamic selections
may introduce formulas outside that fragment, which are refused there.

### Unreachable blocks and check identities

The private `VerifiedProgram` separately records block identities excluded by
the complete successful verification traversal. The set is the complement of
visited CFG blocks; the traversal prunes a branch only on an exact UNSAT answer
and covers arbitrary admissible loop states through invariant-based induction.
A failed/unknown verification never returns this token. In particular a check
located in an excluded block is not marked proved. Consumers may replace that
whole unreachable block with a fail-closed trap, while requiring exact proof
identities for any check in a visited block. This set is regenerated from the
same verification traversal on independent portable replay; no serialized
reachability claim is trusted. The token binds to the exact input MIR.

### Diagnostic image of a total byte function

`check_finite_byte_image(&verified, name)` returns ordinary bytes indexed by every
`u8` input, or an error. It takes neither a table nor an observation predicate.
The interpreter proposes one output for each of the 256 inputs to the exact
verified function graph. A fresh ordinary caller on a clone of that graph must
then prove, for an unrestricted input, that the pair of input and actual call
result belongs to exactly those 256 pairs. The private candidate table cannot
stand in for a missing contract: incomplete evaluation, a refuted obligation
or an unknown proof produces no image. Evaluation is bounded by 100,000 fuel
units per input; existing solver and verifier limits remain unchanged.

This is a diagnostic about pure ordinary MIR, not a certificate consumable by
the backend, proof of an effect, or permission to compile a dynamic I/O call.

### Diagnostic comparison with bounded byte I/O

`check_finite_byte_stdio(&pure, helper, &effect)` reuses separately
verified ordinary and closed byte-buffer tokens. It computes the exact
proved pure image internally, rejects owner/file/other operations, checks
structural read-before-write ordering, and independently explores the
exact effect CFG. For each of 256 inputs, success and failure must both
attempt the exact image byte and return 0 and 3, respectively. EOF and
read error must not write and must return 1 and 2. Equality of all 514
correlated normal observations and their path count is required, not just
matching marginal projections.

An inconclusive ordinary proof or incomplete reference exploration grants
no diagnostic success. The reference fuel limit is 65,536 node visits;
the ordinary image and existing effect proof budgets are unchanged.
This compares two separately admitted models. It is not a native call,
a compiler/source/runtime admission rule, or a machine-code theorem.
See [finite-byte stdio](../../docs/finite-byte-stdio.md).

### Proof-only typed pure byte calls in scalar stdio

`verify_pure_byte_io` checks the distinct source-lowered typed plan with
one ordinary pure byte call. The exact ordinary verified graph supplies
an internally proved full-domain image. Finite path traversal checks the
actual successful read argument, mapped write, ordering, normal result,
and original source return contract. An independent reference executes
the actual typed graph, invoking ordinary MIR on the concrete byte
rather than consuming the image. All 516 supplied response schedules
must agree (514 distinct observations). No caller image, raw historical
admission, or executable token is accepted or returned. See
[typed pure byte stdio](../../docs/typed-pure-byte-stdio.md).
