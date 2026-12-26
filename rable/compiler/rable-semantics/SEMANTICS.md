# Executable semantics and translation validation

This crate supplies independent, concrete observations. It neither certifies a
proof nor accepts code for native generation. In particular, running an example
to completion cannot establish that a loop terminates for every input.

## MIR transition system

An invocation state is `(function, block, statement, locals, old, result, fuel)`.
A local contains a typed value or is uninitialized. Frames form a call stack with a shared fuel
  budget. Argument binding checks
arity, types, and duplicate parameter IDs; the immutable entry environment is
captured immediately. There are no host pointers in this state.

* Entry: each precondition must evaluate to true in the entry environment.
  Failed preconditions trap rather than supplying a vacuous successful test.
* Block entry: evaluate invariants. Assignments evaluate the RHS and update one
  typed local or one in-range array slot. Changing an array never changes
  `old(parameter)`. A check whose predicate is false traps with its kind and ID.
* `Call`: check the graph of all internal calls for cycles, duplicate or
  missing function names, unsupported signatures and assignment to callee
  parameters. The callee must be total, not `main`; arguments are immutable
  i8/i16/i32/i64/u8/u16/u32/u64/bool values or one-dimensional arrays of those scalars (at most
  16 elements each), nominal owned records (1–16 fields, at most 32 flattened scalar words), or nominal unit
  enums (1–16 distinct variants), or flat nominal payload sums (1–16
  variants and a total of 1–15 scalar payload cells). Results may
  be scalar, unit, unit enum or one of these fixed aggregates; the process entry cannot
  return an aggregate or enum. Every aggregate-return helper is total and
  obeys the internal ABI, even in a standalone replay. The combined argument
  width is limited to 32 machine words and 512 logical parameters. An empty
  array argument contributes zero words, but an aggregate result contributes
  one hidden output pointer word (including an empty array result). Unit has
  a single canonical zero native result word, no hidden result buffer, and
  is not an allowed parameter type. Unit procedures execute contracts and
  exclusive writeback just like other helpers. Evaluate arguments
  in caller order, copy their values into a fresh frame, and execute its
  preconditions, body and postconditions. A callee's mutable local array
  copy never aliases its parameter, caller storage or immutable entry
  snapshot. A successful return copies its complete scalar or aggregate
  value to the destination in the resumed caller. Each returned field or
  element is typed and initialized; subsequent invocations, mutation of a
  caller copy, or passage to another helper cannot modify an older result. Traps retain the zero-based caller block and statement
  index, including nested traces. All frames consume the same fuel; maximum
  active invocation depth is 128 (exceeding it is inconclusive).
* `Goto` and `Branch` choose a successor in the same function. A return evaluates
  its expression in the pre-return store, binds `result`, checks each
  postcondition, and returns the value. Reaching `Unreachable` traps.
* `decreases` and `total` are proof obligations in the logic crate, not permission
  to assume that this particular execution returns. Fuel is consumed at every
  block/statement/expression and quantified iteration. Exhaustion produces
  `StepLimit`, distinct from a language trap; fuel is not a time bound.
* Checked runtime operations preserve the exact fixed-width signed/unsigned
  integer type (8, 16, 32, or 64 bits). Argument values and scalar array
  element types must match exactly; no silent widening/truncation. Division
  and remainder truncate toward zero; zero divisors and the corresponding
  signed width's MIN/-1 trap (both division and remainder). Bounds are
  checked independently of native codegen, with i64/u64 indexes and u64
  length values only.
  Pure specification integers, including intermediate expressions inside
  `Fits`, are arbitrary-precision mathematical integers; no host overflow can
  turn a true range obligation into a false one. All numeric operators retain
  their MIR sort, contextual literals must be representable, and division by
  zero remains undefined.
* Explicit integer `cast::<T>(operand)` is a checked value-preserving
  conversion, not reinterpretation. Machine operand evaluation checks its
  original type's arithmetic before converting; specification operands can
  be mathematical intermediate values. In either mode the resulting value
  must fit the target's inclusive mathematical representation interval,
  otherwise evaluation traps with `cast target out of range`. The Math-only
  `Fits` predicate tests these same bounds across integer widths; it does not
  turn invalid executable intermediate arithmetic into a valid source value.
  There are no casts to or from bool, arrays, references or unit.
* Boolean operators short-circuit. Bounded quantifiers iterate `[lo,hi)` in
  increasing order; an empty universal is true and an empty existential is
  false. Bindings are local to the quantifier. Arrays are fixed-length values.
  Nonescaping lexical loans are resolved statically by MIR lowering to
  direct accesses to their owner locations, so the interpreter needs no host
  pointers or reference values for them.
* Fixed-array helper parameters `&[T;N]` and `&mut [T;N]` (scalar T,
  N at most 256) and shared/exclusive dynamic slices (below) are the
  supported materialized reference types. An immediate
  call-argument borrow reads a live initialized owned array local of the
  exact shape; exclusive borrowing also requires a mutable owner. A
  forwarded parameter preserves its mode and exact declared type. The
  interpreter stores typed abstract reference snapshots (`SharedArray` or
  `ExclusiveArray` at the public input boundary), never host addresses.
  `Deref(Local(param))` reads the current array value (possibly copying it);
  `Deref(Old(param))` in a contract reads the immutable entry snapshot.
  An exclusive parameter's `DerefIndex` place performs a typed, checked
  cell store in its current referent, without assigning the reference
  binding or changing its original snapshot. Shared parameters cannot be
  written. Reference helpers must be total, non-main, and obey internal
  ABI limits. The annotation and call-graph scans reject references outside
  direct call borrows/forwarding and dereference, including dead syntax.
  Reference values cannot be assigned, returned, compared, cast, or nested
  inside aggregates.
* Each call identifies a whole owned local or forwarded parameter as the
  reference's origin, and rejects duplicate origins involving any exclusive
  argument. Shared-only aliases remain valid. Executing a well-formed call
  evaluates typed argument values at the call point, creates a fresh frame,
  and checks callee preconditions on its entry state. On successful return
  it evaluates the return value, checks postconditions over current and
  entry state, then gives the caller its result and a separate list of
  exclusive referent effects. Each effect is written exactly once to its
  original owned-local slot or forwarded exclusive parameter slot. Shared
  snapshots and unaffected owners are preserved. This copy-in/writeback
  denotation matches sequential unique borrowing because there is no
  concurrent access, pointer escape, or reference identity observation.
  Source lowering, not the interpreter, checks lexical reservations during
  earlier argument evaluation; by-value arguments are already materialized
  into MIR temporaries at the correct time. A trap or fuel limit gives no
  successful observed result, not a rollback guarantee for native memory.
  A direct replay invocation uses independent input snapshots and reports
  the scalar/aggregate result only, not a host-side mutation API.
* Dynamic slice parameters `&[T]` and `&mut [T]` accept the exact active
  sequence of scalar values, at most 64 cells under the current proof
  resource profile. A call-only `BorrowSlice(owner,start,len)` requires an
  initialized, exact typed, one-dimensional owned backing array (at most
  256 elements), with u64 start/length. The abstract interpreter checks
  `0 <= start,len && start+len <= N && len <= 64` over mathematical integers
  before selecting the contiguous subrange, and represents its content and
  length with mode-tagged `SharedSlice(Vec<Value>)` or
  `ExclusiveSlice(Vec<Value>)` at the replay boundary. An exclusive borrow
  requires a mutable owner. There is no padding, host pointer, or inactive-cell
  visibility. Empty views at the backing endpoint are valid. A shared-only
  alias may select different ranges of the same owner; any overlapping
  exclusive argument origin is rejected, conservatively covering the whole
  backing even for disjoint intervals. Forwarding preserves the exact mode
  and view. Its unsized `Deref(param)` result is transient: only an Index
  or Len base, never a storable value. The index must be u64 and satisfy
  `0 <= index < len` in both modes; a valid physical backing address outside
  the logical view is insufficient. `Deref(Old(param))` follows the same rules
  in contracts and reads the immutable entry snapshot.
* An exclusive slice `DerefIndex` place performs a relative typed cell
  store only within the active length, which cannot change. Successful
  exclusive slice effects are distinct from full-array effects: the caller
  captures the exact start and length while evaluating the original
  `BorrowSlice` argument, retains those coordinates during the call, and
  writes back exactly that same interval, leaving every outside cell
  untouched. Coordinates are never reevaluated after mutation. Forwarded
  views preserve their length and replace only their own active cells;
  entry snapshots remain unchanged. Unit results carry these effects too.
  Reference annotations are checked even on dead control-flow paths. No
  slice reborrow, nested slice shape, slice-valued ordinary local or return
  is admitted. No claim is made about concurrent memory, external pointers,
  native rollback on trap, or arbitrary aliasing.
* Lexical slice borrows similarly have no reference value in runtime MIR.
  Their backing-array accesses are ordinary fixed-array indexes following
  explicit borrow-interval, relative-index, offset-addition and backing-array
  checks. Mathematical contracts and loop invariants may instead contain
  the dedicated `SliceIndex` expression. Its backing must be a one-dimensional
  scalar array, its start/length/index annotations exactly u64, and the
  projected result has the backing element's type. In Spec mode the actual
  values `s, l, i` are mathematical integers, requiring
  `0 <= s,l,i && s+l <= N && i < l && s+i < N` for backing length N.
  Only after all these guards hold is the backing element at s+i read.
  An absolute index that is legal in the backing array but outside the
  borrowed slice still traps, as does a read from an empty slice. The
  mathematical sums cannot wrap at machine integer width. Lazy Boolean
  guards can prevent invalid reads (including at the terminal loop head).
  Runtime or malformed typed `SliceIndex` nodes are rejected by the
  pre-execution annotation scan, even in unreachable/dead syntax.
* Records contain 1–16 named fields in declaration order. A field may be
  a scalar integer/bool, fixed scalar array of length 0..32, or owned
  nested record. The shared layout descriptor admits acyclic, consistent
  nominal trees with at most eight record levels and 1..32 flattened
  scalar words. A zero-length array field occupies no words; it is still
  an exact typed empty value, including at a trailing offset equal to the
  whole record's word count. Each immediate field's
  index is relative to that record's declaration, not a flattened leaf
  offset. Independently validate every constructed, imported, projected
  and returned field by exact type and nominal identity, recursively.
  Register every nested nominal name in a bounded program-global catalog,
  reject conflicting shapes even beneath unrelated parent records or dead
  typed syntax, and cap record declarations at 1024. The interpreter retains
  a recursively typed value tree, never native words or host padding.
  Explicit generic records/functions have already been concretely
  instantiated by MIR lowering when they reach this interpreter; their
  generated names retain the full nominal type identity, even when a
  template parameter is unused and all fields otherwise coincide. Calls
  resolve the concrete function name, execute its exact argument/result
  types with a fresh frame, and report a failed instantiated contract
  at that call site; there is no runtime generic dispatch or proof over
  all possible type instantiations. Field reads and function
  argument/result copies recursively clone owned values, so
  replacing a mutable local or modifying a distinct owner cannot affect
  an earlier child or entry snapshot. Logical projections from old/current
  and result follow the same immediate-field typing and deep-copy model.
  Whole-record and record-array equality, arrays of arrays,
  owned references/slices, and sum fields inside records remain unsupported. Scalar
  array fields retain exact element types and extents; deep snapshots,
  projection, Len and relative Index use the ordinary typed array semantics. Independent
  nested-record tests compare against a hand-flattened equivalent across
  width extrema, with a concrete generic child through module aliases and
  constructor-order mutation effects.
* An owned initialized mutable non-parameter record local admits a
  `Place::Field` write with a nonempty static declaration-index path.
  The shared layout helper independently checks the exact terminal
  scalar/subrecord type and path validity; the interpreter does not use
  the resulting flattened offset to access a value. It fully evaluates
  the RHS before changing any part of the destination, recursively
  traverses exact nominal typed nodes and replaces only the selected
  child or leaf. Every disjoint field and previously copied value,
  including entry snapshots, retains its original content. A malformed
  path, immutable or borrowed/parameter root, or incompatible terminal
  type is rejected by the annotation scan even in dead MIR. An
  uninitialized root traps on an attempted write: field assignment
  never initializes a partially constructed record. Record dereference
  assignment and reference identity are not modeled. Independent tests compare against a hand-flattened state
  update, exercise deep sibling replacement, effects in RHS
  constructor order and structured-state loops, and reject false
  frame claims on actual execution.
* `Place::FieldIndex` uses a nonempty static field path ending at a scalar
  array field, followed by exactly one checked relative i64/u64 index.
  The RHS is completed first, the index is evaluated next, then the
  current initialized owned root and exact array child are accessed.
  The index must be mathematically nonnegative and strictly less than
  the field's own extent, even if an adjacent sibling occupies the
  otherwise physically reachable word. Empty arrays have no writable
  elements, but whole empty-array assignment is a valid owned copy.
  A valid element store changes exactly one cell, preserving all other
  cells, nested fields and old snapshots; there is no pointer offset in
  the interpreter. Dead malformed indexed places, array constructors
  and projections reject before execution. The independent bounded queue
  fixture checks all head/count states for full/empty/wrap, exact frame
  properties and order against a hand-written flat array update, plus
  real module source and effectful index order. This finite cross-check
  does not claim arbitrary allocation, unbounded capacity or concurrency.
* Unit enums store their exact nominal type (name and declaration-ordered
  variant names) plus one valid tag. Public reference values use names and
  named variants, never a raw untyped integer. The pre-execution annotation
  scan rejects conflicting nominal shapes and out-of-range tags even in
  unreachable expressions. Enum values may be copied, compared with same
  nominal type using equality/disequality, or passed as one scalar word in
  internal calls/results. Exhaustive match is lowered to ordinary typed
  equality branches. They cannot participate in numeric arithmetic,
  conversion or indexing, nor occur in nested aggregate fields/arrays or
  references. They are not a native process result type.
* Payload sums hold only the active variant's typed fields together with
  their exact nominal declaration and tag. Import validates the variant
  name and the exact active payload count and types; supplying even
  well-typed inactive payload data is an error. The constructor and
  projection annotations are validated before execution, and a payload read
  is intrinsically partial: it must match the value's actual variant.
  An inactive projection traps with `sum payload variant mismatch`, both in
  executable code and in a mathematical contract. A lazy Boolean guard can
  therefore protect a valid read. Scalar-only equality compares the nominal
  type, current tag and active field values only; sums with owned aggregate
  payloads do not admit equality. Sums are copied by value, may
  pass and return through internal helpers with the same aggregate ABI,
  and cannot be nested, cast, used as integers or returned from `main`.
* Generic scalar-payload enums arrive in MIR as ordinary concrete nominal
  enum/sum types. The interpreter retains the full specialized nominal
  name and exact declared layout, including type arguments which do not
  change any physical field (phantom parameters). Distinct specializations
  therefore cannot share a public `Value::Enum` or `Value::Sum`, even when
  their tags and payload types coincide. There is no runtime type
  instantiation, implicit conversion, inactive payload value, or generic
  wildcard. The independent `generic_sum_semantics` fixture compares active
  tags, width-extreme scalar payloads, old/result contracts and exhaustive
  matches against hand-specialized equivalent source; it also checks
  module aliases and nominal/shape rejection. This is a finite reference
  cross-check, not a proof of all generic specialization or compiler ABI.

## Linux observable and x86 subset

Internal helpers pass fixed array elements and recursively flattened owned
record scalar leaves and recursively flattened owned array-field cells as ABI words, in source parameter order and recursive
declared field order, together
with scalar parameters. Each admitted fixed-array reference parameter takes
exactly one internal pointer word, independent of its backing length; a
shared or exclusive slice takes two words (pointer to the first element, active length).
Both count toward the fixed 32-word call bound including empty views and
a hidden aggregate result pointer. Native code
passes a compiler-owned initialized stack slot's address (or forwards the
same pointer) and performs guarded loads. For a slice, native pointer
formation uses its checked backing offset, and the relative bound is
checked independently of the physical backing extent. Exclusive references additionally
allow checked stores; shared references remain read-only. Explicit by-value
copies are separate storage. No reference is exposed to the external process
entry. The decoded model follows actual initialized stack memory through
nested calls; it does not establish a general pointer lifetime/provenance
or hardware memory theorem. A nominal unit enum travels as one canonical 64-bit
declaration-order tag, without exposing tags to source arithmetic. A payload
sum travels as the tag followed by all variants' owned flattened slots in
declaration order; inactive words are canonical zero/false. For admitted
scalar-only equality, equality of those ABI words is equivalent to equality of
tag and active scalar payload fields. All slots
count toward the fixed 32-word call bound, even for an active unit variant.
Unlike this native representation, the interpreter retains no inactive
payload values and never fabricates a default for a wrong-variant read. Native
lowering reconstructs local aggregate slots
from these copied words. Aggregate results have a distinct compiler-private
caller-owned out-slot; its address is the first ordinary 64-bit ABI argument.
The helper writes every declared element/field in layout order after evaluating
the result and returns a zero sentinel in RAX. The caller copies the complete
result after the call. For an empty array, the allocated slot has no observable
element writes. This is not a source-level pointer or general reference ABI.

The model follows actual stack stores, loads and call/return instructions to
check the observed scalar process result, including across caller-owned out-slots.
A missing store into otherwise uninitialized modeled memory is rejected by
the model. It does not generally prove every aggregate slot was written in
all invocations, or certify the ABI conversion universally.

The emitted closed, parameterless scalar entry returns its value bits in RAX;
the startup stub passes them unchanged in RDI to Linux `exit` (syscall 60).
Unit is 0; bool is 0 or 1. The canonical ABI gives signed values a
64-bit sign extension and unsigned values a zero extension, including narrow
integers in arrays and internal calls. A successful checked cast leaves its
mathematical value and therefore its canonical 64-bit bits unchanged. This preserves the mathematical value
and allows full-bit validation. For example, i8(-1) must use all 64 bits set,
not 0xff. The native process exit status reveals **only eight bits**. For example, 298 and 42 both exit 42; comparing native status cannot
detect that change.

The standalone `rable-x86-model` library owns the machine model; this crate
re-exports `model_linux_elf` and `ElfObservation` to preserve the validation
API. The conversion from a typed MIR return to expected ABI bits, the
comparison to Linux wait status, and scalar transport remain in this crate.

`model_linux_elf` reads the program headers of an actual ELF64 x86-64 ET_EXEC
and uses iced-x86 to decode instructions reached from its entry. It steps a
separate Rable-authored interpreter with registers, condition flags, initialized
stack bytes, read-only file-backed constants, and an instruction budget. It
observes the complete syscall argument before truncation, making the 298/42
distinction testable. It never executes the input on the host. Supported
operations are a deliberately restricted scalar subset: `MOV/MOVZX/MOVSX/MOVSXD`,
`LEA`, `PUSH/POP` of 64-bit general registers, direct `CALL/JMP`, plain
64-bit `RET`, `NOP`, `ADD/SUB/CMP`, `AND/OR/XOR/TEST`, `NEG/NOT`,
32- and 64-bit `SHL/SHR/SAR` (immediate or CL counts),
two- and three-operand `IMUL`, `CQO`, 64-bit `DIV/IDIV`, signed/unsigned
and overflow condition codes for `Jcc/SETcc/CMOVcc`, and `SYSCALL`
with syscall number 60. Other operand forms, high-byte registers, vector
operations, parity conditions and unmodeled instructions are rejected.
32-bit register writes zero-extend. Bitwise operations track defined bits
separately, so undefined high bits after a byte write can be masked away
without inventing a value for them.

**Trust and limits.** This is a restricted concrete ISA/ABI model for files from
our backend, not a Linux loader, emulator of arbitrary binaries, or proof that
Cranelift preserves every MIR program. It uses one initial stack placement,
representative zero values for callee-saved registers, limited stack storage
(256 KiB), and rejects unspecified reads except when shown irrelevant by
bitwise masking. It does not model initial argv/envp, TLS, dynamic loading,
or general writable ELF data segments. It cannot certify all address layouts, CPU exceptions, kernel
behavior, hostile input resource consumption, observable elapsed time, memory
traces, or behavior outside the supported instruction subset. Unknown opcodes,
unmodeled system calls, unmapped reads/writes, malformed/incompatible images,
and budget exhaustion return errors. Strict validation compares the modeled
full result **and** the actual native status on one run. A rejected or unsupported
case is not reported as a successful validation.

## Reproduce

From the workspace root on Linux x86-64 (with the linker/toolchain requirements
in the top-level README), run:

```sh
cargo test -p rable-semantics
cargo run -p rable-cli -- validate examples/binary_search.rb
```

Unit and integration tests cover old array snapshots, contract failures,
mathematical overflows beyond i128, signed remainders, quantifier scope and
fuel, and distinguishing equal low bytes. The independent model's own suite
checks signed versus unsigned x86 branches and rejection of truncated ELF
images. The CLI exercises freshly linked artifacts.

## Finite-word operations

The arithmetic specification context still computes ordinary integer
intermediates in Z. A bitwise operation instead requires a representable
integer operand at its declared width; both operands have the same exact
integer type except shifts, whose count is u64 and whose mathematical value
must be in [0,width). The independently computed finite word is interpreted
as signed two's-complement or unsigned at the original width. A left shift
drops upper bits; a signed right shift replicates the sign bit while an
unsigned right shift fills with zeros. There is no implicit promotion,
wrapping addition, or reduction of an invalid source count. Explicit
runtime Shift checks precede ordinary MIR lowering, and the reference
operation itself also validates the count and word representation.
Specification short-circuit evaluation skips undefined operands only on
genuinely unexecuted branches; malformed typed nodes are rejected by the
annotation scan before execution. Tests cover every eight-bit input and
valid shift count, wider extrema, false postcondition replay, mathematical
overflow versus explicit bitwise truncation, and native shift masking as
distinct from checked source semantics.

## Source module integration

The interpreter has no separate module namespace or filesystem loader. Module
resolution produces ordinary flat syntax declarations, which lowering turns
into typed MIR with uniquely named internal functions and nominal layouts.
Visibility and name resolution are compile-time responsibilities, before any
reference execution. The `source_modules` integration tests compare an
explicit multi-file module tree with an independently written, manually
flattened source program across its admitted finite input domain, preserving
old/result contracts, bounded loops, generic specialization, private
same-named helpers, nominal data, and exclusive-reference effects. They also
check deterministic input-order independence, lexical binders, private
visibility, distinct nominal identities, and child file span offsets. This
is a finite semantic cross-check, not a proof of all namespace rewrites or
of the native compiler.

## Checked external scalar transport

The independent `execute_scalar_entry(program, entry, words, fuel)` model
selects a closed source-level verified/total scalar entry according to the
shared ABI policy, then decodes the exact supplied 64-bit words. Its result
`ScalarObservation { status, value }` represents both full return words,
not the eight-bit Linux process status. Narrow signed inputs must round-trip
as sign-extended words; narrow unsigned inputs as zero-extended words.
A Boolean input is exactly zero or one; all full-width signed and unsigned
words are canonical in their selected type. Invalid transport returns
`{status:1,value:0}` without invoking the interpreter or spending body
fuel, including invalid later arguments. On valid input the model executes
the selected ordinary MIR function, encoding its exact scalar result or
zero for unit as `{status:0,value:canonical}`. A trap, resource limit,
incorrect model word count, or policy rejection is an error, not status
one; actual native functions have a fixed entry signature, no arity word.
Object emission separately requires verified-program admission; this
reference model is not a proof of admission, foreign calling conventions,
external memory, hardware execution, or native rollback. Hosted C/assembly
differential checks of the actual two-word return are separate from this
model. No source or native pointer values enter this scalar transport.

## Canonical typed MIR cross-check

The `canonical_semantics` tests exercise ordinary source-lowered and direct
typed MIR, require encode/decode equality of the complete Program, and
compare exact typed values and diagnostic traps with the original reference
execution. They cover nested owned record arrays and untouched fields,
all signed eight-bit inputs with selected masks and counts, lexical slice
mutation and shared aliases, direct mutable dynamic slice writeback,
nested calls and old snapshots, module resolution with generic nominal
records and payload sums, and fuel-limited loops. Source-span changes can
alter canonical identity even when observed values are unchanged. Finite
one-byte perturbations of ordinary canonical inputs either fail decoding
or reconstruct a distinct Program whose encoding is exactly the new bytes;
truncation and trailing bytes are rejected. A structurally decoded but
ill-typed bitwise operand or owned field path must still trap under this
independent reference semantics. Serialization is not semantic admission:
neither decoding nor a matching reference result creates a proof token.
These are finite cross-checks, not an exhaustive theorem of the format or
of program behavior under all inputs.

## Owned record tables

A one-dimensional owned array can contain exact bounded nominal records.
The independent reference value remains a recursive tree: every
`Value::Array` cell is imported/exported as its precise declared
`Value::Record` (including nested record and array fields). No stride is
used for interpreter addressing. The shared type layout validates
nonzero element word width, total word product <=32, depth <=8, and
nominal identity through every field and array, including zero-length
arrays. Internal calls count flattened words including a hidden
aggregate-result word, but pass owned values by exact copy. Indexed
assignment accepts a complete record only, with the RHS evaluated before
the relative index; all other elements and sibling fields remain
unchanged. A static field path may identify a record array, but cannot
descend through a dynamic array index to assign a subfield. References
and slices of record elements, nested arrays, equality on record arrays,
and implicit layout conversions remain unsupported. Independent tests
compare a nested slot table with a hand-flattened scalar table and check
exact old snapshots, empty/relative bounds, same-shape nominal mismatch,
typed dead MIR, and actual argument-evaluation order.


## Owned aggregate sum payloads

A sum's active variant can now carry exact owned records, one-dimensional
scalar arrays, arrays of owned records and direct nested Copy sums in addition
to scalar fields. Direct sum depth is at most eight nominal sum nodes.
The checked shared layout bounds the tag plus all declared flattened
payload slots to 32 ABI words (at most 15 logical payload fields in
1..16 variants; zero-sized fields count toward the logical bound).
The reference value remains an active-only recursive tree: even a
zero-length array is one typed payload field, distinct from a unit
variant. Every variant's declared layout and nested nominal identities
are validated throughout the program, irrespective of active tag or
whether a payload array is empty. Input/export checks exact nominal
name, current tag, payload arity and recursive element types.
A projection first demands the active tag, then returns an independent
owned copy. Inactive aggregate fields cannot be observed in machine or
specification evaluation; lazy guards remain the supported way to
test a tag before projection. Native canonical inactive slots are an
ABI convention, not a way to expose defaults to source code or this
reference model. Equality remains limited to scalar-only sums: even
a zero-word aggregate field or direct nested sum excludes sum equality.
Nested values are recursive active-only trees, not a reconstruction of native
inactive slots. All direct child nominal layouts are registered across the
program, including inactive variants; complete metadata trees of nested sum
annotations are charged once against the global annotation budget. Existing
nonnested annotation accounting is unchanged. Unit enum payloads, sums inside
records/arrays, reference payloads and whole-process aggregate return remain
unsupported. Tests cover exact recursive nominal imports,
zero-sized payloads, inactive layout conflicts, all active variants
and hidden-result limits, active payload copy and independent old
snapshots, tag guards, malformed dead nodes and canonical MIR identity.

## Generic owned sum cross-check

Generic sum templates specialize to ordinary concrete nominal sum MIR.
The independent interpreter does not infer a type argument or erase
nominal identity to use a matching-width layout. The
`generic_owned_sum_semantics` tests compare explicit `Option<Record>`,
`Result<[u8;N],bool>` and `Result<[Record;N],bool>` specializations against
manually written concrete sums and their exact canonical MIR roundtrips.
They exercise active payload projections and copy updates, fixed-width
values, old/result contracts and false-contract replay, multiple import
aliases resolving one concrete identity, and distinct same-shape nominal
arguments including zero-width record arrays. A bounded direct MIR audit
also distinguishes the wrong-variant trap from an active empty-array
relative bounds trap; neither can observe an adjacent inactive slot.
No new runtime representation or equality for owned aggregate sums is
introduced by specialization.

## Const generic record capacity cross-check

Const generic record templates specialize to ordinary concrete owned
layouts before reference execution. The interpreter neither evaluates
a const parameter at run time nor widens a storage shape. The independent
`const_generic_records` tests compare explicit bounded capacity instances
and exact canonical MIR roundtrips to manually specialized record values,
including ordinary complete cell updates and old snapshots. Equal named,
aliased and literal capacities resolve to the same concrete nominal type;
different capacity or scalar type arguments remain distinct even at
zero storage extent or in phantom templates. Tests include nested nominal
record arrays, a 32-word exact capacity boundary, cross-module import
aliases, malformed/oversized capacity arguments, and composition with
generic owned sums and active payload contracts. A false source contract
is still rejected by reference execution at its concrete instance.

## Checked half-open range loop cross-check

Range loops lower to existing typed CFG blocks and proof cutpoints.
The interpreter does not introduce a separate counter or collection
runtime. Independent `range_loop_semantics` tests compare actual
source-lowered ranges with manually written checked while loops:
left-to-right once-only endpoint evaluation (including nested effects),
ordered/equal invariant entry and reversed bypass, half-open iteration,
immutable source binders and lexical shadowing, captured mutable endpoints,
nested loops and early return. A range whose upper endpoint is
`u64::MAX` increments its last valid iteration from `MAX-1` to `MAX`,
never past it. Relative endpoint and invariant behavior is checked against
typed return values and traps, with canonical MIR roundtrips and module
order independent identity. Tiny reference fuel remaining on a large
range is inconclusive, not a proof of nontermination. These finite
comparisons are not a substitute for proving the generated loop invariant,
measure or native compilation.

## Structured loop-control cross-check

Unlabeled break and continue lower to ordinary CFG edges targeting the
nearest surrounding loop. The interpreter sees no extra source control
operator. Independent `structured_loop_control_semantics` tests compare
actual source-lowered while and for controls with finite mathematical
references, including nested loops and match branches. Break preserves
the body's current state and bypasses the normal latch; it does not
assert an invariant that would only have held at the next header.
Continue in a for loop takes the shared checked increment path; continue
in a while loop takes the header, so any required invariant is checked
again. Tests distinguish a break that may change the invariant-visible
state from a continue that must satisfy it even after the last iteration.
They cover u64 upper boundaries, abrupt body exits after exactly-once
effectful range endpoints, lexical loan release for loop-body scopes
and preservation of outer loans, plus rejected out-of-loop syntax
lowering. These are bounded reference observations, not proof admission
or a guarantee of generated native correctness.

## Bounded one-line read-reply reference

`bounded_line_reference::observe(&[ReadOutcome])` executes the finite
one-record framing relation over supplied completed replies, independently
of compiler plans, proof search, and machine execution. It allocates no
input-dependent storage; the observed prefix is a zero-initialized array
of 16 bytes. Its borrowed `unused` slice contains every reply after the
first terminal response. Up to 17 completed responses are inspected.

| Terminal | Kind code | Attempt consumed byte? | Parser transport |
| --- | ---: | --- | --- |
| LF | 0 | Yes, not stored | Exact prefix length |
| EOF after data | 1 | No | Exact prefix length |
| EOF before data | 2 | No | None |
| 17th non-LF byte | 3 | Yes, not stored | Rejected length 17 |
| Read error | 4 | No | None |

`attempts` counts supplied replies, including terminal EOF/error;
`consumed` counts only successful data responses, including a terminal
LF or the rejected seventeenth octet. The stored count is at most 16,
and a seventeenth response cannot continue: a delimiter at that boundary
is still a valid line, any other successful data octet is overflow,
and EOF/error are terminal. An exhausted schedule with no terminal is
`Err(Incomplete)`, retaining its observed prefix and counts rather than
pretending that the host returned EOF.

The `lo` and `hi` words are the low-to-high octets of the padded physical
prefix and remain observable even after overflow or read error. The
separate `parser_transport()` projection adds the rejected length sentinel
17 only for overflow and retains those physical words; that sentinel is
not the original unbounded input length. Empty EOF and read error produce
no parser input, unlike an empty LF. This observation deliberately differs
from the pure Rable `pack_line_prefix` error encoding, which clears both
output words on overflow; both pass the same rejected extent to the parser.

The tests independently locate the first terminal response and reconstruct
the weighted base-256 digits, rather than replay the implementation's
incremental byte-array transition. They include shared literal vectors
from the independent Python line-framing oracle, every possible next octet
after every prefix length, every EOF/error boundary, exhaustive short
reply schedules, and seeded longer schedules with untouched suffixes.
The abstract properties correspond to the independently checked 30 theorems
in [BoundedLineBytePacking](../../formal/lean/BOUNDED-LINE-BYTE-PACKING.md):
prefix preservation, zero padding, little-endian word bounds and inverse,
terminal/no-append distinction, rejected seventeenth byte, and the bound
on continuing responses. The Rust executable model is not a mechanically
checked extraction or refinement of those Lean definitions.

Run `cargo test --locked -p rable-semantics --test bounded_line_reference`.
This model performs no host read, parsing, or output; it grants no proof
token or executable admission, and says nothing about asynchronous host
events, liveness, or arbitrary machine behavior.

## Bounded multi-line stream reference

`bounded_multi_line_reference::observe` composes the independent completed
line reader and bounded report writer for at most 32 started line
observations. The supplied schedules contain abstract completed replies,
not host file descriptors. Each line stores at most 16 bytes, attempts at
most 17 completed reads and proposes at most 16 output bytes. Across the
finite stream there are at most 544 completed input responses and 512
completed output responses or accepted output bytes. Unused reply suffixes
are retained exactly; exhausting a required schedule is inconclusive, not
an implicit EOF or failed write.

A trusted deterministic pure transition receives a copy of the current
application state and only the completed input kind and packed/stored
prefix. It cannot inspect subsequent input or write replies through this
argument. The transition proposes a next Copy state, ordinary status,
stop flag and two packed output words with an active extent. This is a
mathematical callback assumption; Rust `Fn` and `Copy` do not independently
prove purity or callback termination. The model contains no application
classifier or process-exit mapping.

`try_observe` uses that same reference loop with a fallible transition. A
callback evaluation error is returned unchanged and aborts the observation;
there is no successful partial stream result and no further transition or
write observation. This is distinct from an observed transport failure,
which retains its original stop reason and accepted prefix. `observe` is
the infallible wrapper using `Infallible`, with identical observations.

A completed LF, including an empty LF, invokes the transition. A partial
EOF is processed once. Empty EOF stops without transition or report.
Overlong or read-error observations may produce one final diagnostic,
but the model stops regardless of the application flag and never treats
the unconsumed suffix as a new record. Output failure takes precedence
when a terminal diagnostic cannot be completed, while the trace still
records the input's terminal kind. Invalid output extent is rejected
before consuming any write reply. On valid output, state commits only
when the complete active prefix was accepted, including an empty report.
Zero progress, error, incomplete or malformed write leaves the previous
state unchanged; already accepted bytes remain observed and are never
rolled back. No retry or following line is started after a failed report.

The result records every started line, pure proposal, exact requested and
accepted write slices, committed-state flag, source status, total counts,
concatenated accepted output, and exact unused schedule suffixes. The
focused `bounded_multi_line_reference` tests compare explicit expected
values for empty/partial LF and EOF, terminal diagnostics, transactional
partial-output failure, malformed/incomplete schedules and all 32 maximal
lines. This is source-only finite reference infrastructure: it introduces
no compiler admission, executable, runtime/syscall, host liveness claim,
or machine-code refinement theorem.
