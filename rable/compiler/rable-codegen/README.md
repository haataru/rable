# Native images
`emit_elf(&VerifiedProgram, path)` accepts a verification result, not a bare
MIR graph. It compiles the reachable program from a parameterless `main`
through Cranelift into an x86-64 System V object. GNU `as` assembles a fixed
entry stub and GNU `ld` links a static, libc-free ELF64 image. No LLVM or
external code downloaded at runtime. Link failure does not replace the target.

## Freestanding computation objects

`emit_freestanding_object(&VerifiedProgram, entry, path)` emits a little-endian
x86-64 ELF64 ET_REL object for the explicit `x86_64-unknown-none-elf` target.
It selects a source function through the shared MIR entry policy: explicitly
verified and total, parameterless, scalar integer/bool/unit return, and
empty or literal-true preconditions. There need not be a source `main`.
The only exported function is the fixed symbol `rable_entry`; reachable
verified total helpers are local symbols, with the same checked lowering
and stack resource gates as Linux images. Before installing bytes, the
backend independently inspects object metadata and rejects unresolved
symbols or relocations, unexpected exports, weak symbols and dynamic
runtime sections. Output is atomically installed without clobbering an
existing file.

The host must arrange a valid System V stack and appropriate execution
environment before calling `rable_entry`: no inputs, result in RAX, canonical
64-bit representation. All calls use the private Rable ABI internally.
The emitted object has no process `_start`, syscall or libc wrapper, and
emission invokes no assembler or linker. It is an embeddable sequential
computation object, not a bootable kernel. Stack availability, interrupt
safety, a red-zone-free target, initialization/boot, runtime I/O, memory
mapping and concurrency guarantees are outside this milestone.

The Linux-only test suite independently inspects the actual object using
`readelf` and `nm`. A separately assembled and linked **hosted test harness**
calls `rable_entry` and sends its result to the ordinary Linux exit syscall;
the independent decoded ELF model compares the full result word, while
native exit observes its low byte. That harness is not part of freestanding
object emission and does not establish bare-metal execution.

## Linux execution and private helper ABI

The process calls `main` and exits with Linux syscall 60. The observable
normal termination is the low eight bits of the result, empty stdout and
empty stderr. Booleans are 0/1 and unit is 0. A signal is *not* an ordinary
exit. Full-word equality cannot be inferred from equal exit codes. Standalone
entry contracts must be empty or literally true; otherwise a vacuous proof
could be applied outside its preconditions.

Verified helpers may receive scalar parameters, one-dimensional arrays of
i8/i16/i32/i64, u8/u16/u32/u64 or bool (length 0–16), or nominal bounded nested records
of 1–16 scalar fields by value. Arrays contribute their elements in order
(zero words for an empty array); records contribute fields in declaration
order to the internal System V ABI, with a maximum of 32 machine words total
per helper. Callees reconstruct independent local slots.

Unit enumerations are nominal scalar values, represented by a canonical
64-bit tag in declaration order. Validated constructors supply tags 0..n-1,
and only equality/inequality between the exact same nominal type is allowed.
Enum helpers pass and return one scalar word; the process entry result,
integer casts/arithmetic, arrays and record fields do not accept enums.
The backend validates consistent nominal declarations in all MIR occurrences,
including constructors and contracts in unreachable blocks.

Concrete scalar generic record instances are monomorphized before reaching
MIR. Their mangled canonical nominal names participate in the same exact type
identity checks as ordinary concrete records; the native backend neither
infers source type parameters nor shares incompatible nominal instances.
After elaboration they use the existing record local storage, flattened
parameter words and private aggregate result ABI without special machine code.

Concrete generic function instantiations likewise arrive as separately
named, fully checked ordinary MIR functions. No universal generic theorem is
assumed: each used scalar specialization has its own typed contracts and proof
identities. The existing private helper ABI and selected reachability graph
compile these functions without template-specific codegen. Compiler-generated
instance names cannot be chosen as a freestanding export; a closed explicitly
verified/total concrete source wrapper may call them.

Payload-bearing nominal sums use a fixed aggregate layout: one canonical
tag word and all variants' scalar payload slots in declaration order. Inactive
slots are explicitly initialized to zero, including on whole sum replacement.
There are 1–16 distinct variants and at most 15 total payload cells. Matching
lowers to tag tests, and **every native payload projection emits an explicit
active-tag guard** before the payload access; there is no proof-elision claim
for this guard. Exact nominal sum equality compares all canonical words.
Sums pass by value and may return via the same hidden-pointer aggregate ABI.

Helpers may also return these fixed aggregates. The caller allocates separate
aligned scratch storage for each aggregate call site, passes its address as a
hidden first word (counting toward 32), then the flattened source arguments.
After evaluating the complete return expression, the callee writes every cell
to that caller-owned storage and returns a zero sentinel in RAX. The caller
copies the completed cells into its destination local. A zero-length array
uses a minimum eight-byte slot with zero stores or reads. Hidden pointers do
not enter the source local table and are never passed as source arguments.
This is a private internal convention, not a C/extern aggregate ABI; main
remains scalar.
The entire module must be admitted by the verifier, which establishes callee
termination and preconditions for each reachable call. The native backend
independently checks the closed acyclic graph, immutable bounded parameter types,
arity and types, and emits only helpers in the graph rooted at main. Calls
use ordinary machine argument registers and stack words and return a scalar
in RAX (canonical zero sentinel for Unit procedures, never a Unit parameter). Only main and the entry stub have global symbols; helper symbols use
compiler-generated numeric identities, not user names. Native stack-chain
budget (Cranelift reported frame bytes plus per-frame allowance) is limited to
2 MiB. This is a compilation resource limit, not a proof of the stack supplied
by Linux. Unused helpers are still verified, but are not emitted.

Scalars are canonical 64-bit SSA words: signed values sign-extended, unsigned
values zero-extended, and bool 0/1. This same representation is used in
array stores, calls and return values. For all integer widths, literals are
range-checked and fallback arithmetic guards check both machine-word
overflow and the declared target-width range. No implicit truncation.
Signed min/-1 division and remainder use the declared width. Explicit
integer casts preserve canonical bits without truncation. Identity/widening
where the target range contains the source range need no conversion guard.
Other casts require the exact dominating admitted Fits fact for the target
and operand, or retain range guards comparing in source signedness.
Local arrays and records use fixed-size slots with eight-byte cells and
by-value copy semantics. Named records can recursively contain other owned
records or integer/bool leaves and flat scalar arrays, bounded by 8 levels, 16 immediate fields and
32 flattened scalar words. The shared MIR layout descriptor supplies checked
declaration-order word offsets and child widths; native validation registers
nested nominal identities across the complete program and rejects conflicting
child definitions, malformed layout trees, contained references, nested arrays,
sums and unsupported whole-record operators. A nested field projection
follows exact declaration indices, loading only its requested flattened
subtree from a matching initialized stack slot. The whole value still
uses a deep snapshot; no C layout or source-visible pointer is introduced.
Typed field assignment is restricted to a previously initialized mutable
owned non-parameter record local. The path consists only of checked static
declaration indices, with exact terminal scalar or subrecord type. Native
lowering snapshots every RHS word before writing the selected slot interval;
no other flattened cell is written, including when source and destination
are fields of the same owner. The owner remains initialized and all prior
proof facts are discarded after the mutation. Field paths never create
references, and cannot expose host addresses.

A bounded scalar array may now be an owned record field (0–32 cells within
the same 32-word total record cap). A record still requires at least one
word of storage. Arrays of records, nested arrays, reference/slice fields
and contained sums remain outside this layout. A whole array-field value
copies all of its elements as an owned snapshot; an empty field contributes
zero words and performs no load or store when copied or replaced.
Indexed field access resolves the exact static declaration path to an
array offset and relative length and uses the existing wide-index guard;
the parent's total word count cannot authorize a relative cell access.
Only the requested cell is loaded or stored for a direct owned field place.
Indexed writes snapshot the RHS before the index's effectful computation
as lowered by MIR, preserve all other record slots, and clear native
check facts. A zero-length array always traps if indexed; it is never
treated as a cell at an adjacent field offset.

MIR materializes source initializer evaluations before arranging field cells
in declaration order. The backend rejects unsupported nested aggregates, executable
references and unlowered operators, and caps aggregate slots (including result scratch slots) at 256 KiB combined. Native checked
arithmetic and indexing retain a trap unless the immediately applicable,
numbered proof concerns exactly this expression and type/array length.
Facts never survive a local write or basic-block boundary. Signed negative
indices fail the same unsigned comparison as large positive indices.
Signed divide and remainder by zero or on MIN/-1 are explicitly guarded.
Reads must be definitely initialized along all CFG predecessors.

Lexical slice borrows do not create a native reference, pointer ABI or
separate allocation: their runtime reads and writes have already become
ordinary backing-array accesses with captured offsets and explicit MIR
proof obligations for the slice-relative index, checked offset addition and
backing-array bound. Only an exact admitted backing-array bound can remove
its guard; an unrelated relative bound cannot. The partial logical
`SliceIndex` expression is shape-checked but never executable natively.

Shared and exclusive whole-array parameters (fixed scalar arrays of 0–256
elements) and bounded shared and exclusive slices are the source-level reference shapes admitted across internal
helpers. A private argument occupies one canonical pointer word obtained only
from an initialized compiler-owned stack slot or a forwarded reference parameter of the same type and mode. An exclusive
borrow requires a mutable owner; any repeated call origin involving an exclusive
argument is rejected, including when nested helpers forward parameters.
The dedicated pointer location cannot be read as a scalar, reassigned or
returned. Only an explicit exclusive-reference indexed store may modify a
referent, using the same physical bounds guard as owned-array indexing.
Each call and indexed write kills all prior check facts; caller-owned array
bytes are updated in place. The hidden aggregate-result scratch slot cannot
alias source-owned slots. Direct indexing of a dereferenced
parameter computes a checked index offset and loads **one cell**, not the
whole array; explicit by-value copies load the cells, while length reads the
static shape without copying. The native graph validates reference types,
operand use and no escape even in dead MIR. External entries still have no
parameters. Reference liveness, source loan rules and proof admission are
independently required; this is not a universal hardware memory proof.

Dynamically sized shared and exclusive slices use two private ABI words in pointer/length
order. A borrow points only into an initialized compiler-owned fixed scalar
array (maximum 256 cells); a forwarded parameter preserves its already
checked pointer and extent. The backend independently checks unsigned
start <= backing length, length <= backing length - start, and length <= 64
before forming the address. Empty slices may start one-past the array.
Slice parameters have no independently storable value and may only be
dereferenced for a direct cell read, length query, or (for exclusive mode)
indexed store. An exclusive slice must name a mutable owner; forwarding
preserves the exact source access mode and immutable extent. A store writes
one caller-owned cell in place, never rebuilding or changing the view. A read loads one cell
or store retains the dynamic relative bound guard unless the exact numbered
predicate for the same index and slice length was admitted in the current
block. A physical backing bound cannot substitute for this predicate.
Shared views of one owner may alias each other but cannot coexist with an
exclusive argument of that owner during the same internal call. Even
disjoint extents of the same owner are conservatively exclusive. All proof
facts are discarded after a store or call; a runtime proof of a physical
backing bound cannot authorize a relative slice write. Both words
count toward the same 32-word private ABI cap (including result pointer).
External Linux and freestanding entries remain closed and parameterless.


Cranelift, the assembler, linker and the Linux process ABI are trusted.
Cranelift's IR verifier is a structural check, not a semantic equivalence
proof. A test running one executable only establishes its observed result.

Typed literal boolean branches are pruned consistently in dataflow and code
generation, because they cannot reach the untaken successor. The emitter does
not infer arbitrary dead paths: verifier-dependent dead blocks with no proof
for their checks may still be rejected. Proof IDs remain unique over the whole
function, including skipped blocks. Direct indexing of a scalar array literal
evaluates its elements before selecting the requested value.

See [freestanding ABI observations](../../docs/freestanding-abi-observations.md)
for measured hosted call-frame and register-preservation evidence, stack and
red-zone limitations, and a proposed checked scalar input boundary.

## Checked external scalar objects

The separate `build_scalar_object` API emits an ELF64 ET_REL object whose
sole global text symbol is `rable_entry_scalar`. Its selected root function
must pass the shared explicitly total/verified entry policy, with 0–8
immutable scalar integer/bool arguments, scalar/bool/Unit result, and empty
or literal-true preconditions. The selected body is emitted with its normal
private ABI; other admitted acyclic functions may refer to that body, never
the public wrapper. The original closed one-word `rable_entry` ABI is
unchanged.

Every transported argument is a full 64-bit System V word. The wrapper
checks narrow signed sign-extension, narrow unsigned zero-extension, and
bool 0/1 before invoking the private verified body. Both full-width integer
types accept every bit pattern. Invalid representations return status 1
and canonical value zero without entering the body; success returns status
0 and the canonical complete result (Unit zero). The two normal 64-bit
result registers are RAX and RDX respectively, as confirmed by independent
C and assembly calls with the pinned Cranelift configuration. No hidden
return pointer or caller memory argument is part of this interface.

The extra wrapper frame is included in the conservative native call-chain
resource budget. Serialized metadata validation requires exactly the expected
single export, no undefined symbols or dynamic runtime sections, and atomic
no-clobber publication. See
[scalar ABI feasibility](../../docs/scalar-external-abi-feasibility.md) for
independent backend evidence and limitations. This is a scalar computation
interface, not a general C memory interface or promise of interrupt safety,
bare-metal boot, or universal machine-code equivalence.

## Exact finite-word integer bit operations

The backend uses 64-bit machine-word carriers for declared integer bitwise
AND, OR, XOR, complement and shifts. Binary bitwise operands and results
must have identical declared integer types. Shift counts are explicit u64
words; the backend independently checks count < declared width before
executing the hardware shift that would otherwise mask its count. A numbered
`Shift` proof remains required when present in typed MIR, and the native
count guard is retained even for admitted proofs in this implementation.
Left shift intentionally discards bits above the declared width. Right shift
is arithmetic for signed operands and logical for unsigned. Narrow results
are re-canonicalized with sign extension or an unsigned width mask. These
are deliberate finite-word operations, not implicit wrapping ordinary
arithmetic or casts. Checked addition, subtraction, multiplication and
division retain their separate overflow rules.

## Separately admitted bounded stream loop

The first stream-loop pilot is a distinct typed cyclic plan, not an extension
of the acyclic byte-buffer admission token. Its Linux x86-64 native emitter
accepts only `VerifiedStreamLoop`, and independently rechecks the exact
canonical plan before machine code emission. The plan has one owner and
one scalar input request site, requests at most N bytes (0 <= N <= 64),
and returns the initialized length. The earlier finite effect profile
continues to require its own acyclic proof token.

Each canonical plan block is emitted once into Cranelift; the unique latch
jumps back to the already emitted header, with the attempts scalar carried
by SSA. The checked increment retains a native overflow trap. Although the
canonical source contains a false-push handler, the proof makes that edge
infeasible after positive pre-reservation; an unexpected runtime violation
traps before taking an ordinary return. Reservation denial drops the empty
owner and performs no read. EOF or host error stops the loop and returns
the current initialized length after cleanup; reaching N leaves additional
input unread. N=0 executes no read. The full scalar result uses the ordinary
native entry convention (the entire bound fits in the observed exit byte).

Only the existing private byte-buffer and scalar stdin objects are linked;
the optional bulk I/O, bulk append or UTF-8 exports are absent. Tests check
one static read relocation even at N=64, rejection of a changed latch,
controlled file input and exact file position after normal execution,
zero/one bounds, EOF, closed input and EAGAIN after data, and an actual
kernel reservation failure under a calibrated address-space limit.
A separate decoded machine-model observation is required before claiming
translation agreement; native outcomes and symbolic admission are
independent evidence, not a proof of the Cranelift backend.

```sh
cd rable
RUSTUP_TOOLCHAIN=1.100.1 cargo +1.100.1 test --locked -p rable-codegen --lib byte_buffer::stream_lower::tests
RUSTUP_TOOLCHAIN=1.100.1 cargo +1.100.1 test --locked -p rable-codegen --test stream_loop_native
```

## Separately admitted bounded bulk stream loop

The bulk stream pilot uses its own exact canonical plan and
`VerifiedBulkStreamLoop` token; neither the ordinary acyclic token nor a
scalar stream-loop token authorizes this backend. Native lowering
rechecks that plan, emits each of its fixed control-flow blocks once,
and retains the actual latch-to-header edge. The checked request
subtraction and actual-count addition retain overflow traps.

Only the entry reserve may allocate. While total is below the bound,
the request is the exact remaining capacity (1..4096). The private
bulk read helper publishes its actual positive initialized count
directly into the existing owner. The emitter validates the native
count and maps positive count to status zero/actual count, native zero
to EOF status one/actual zero, and native -10 to ordinary I/O error
status two/actual zero. Unexpected negative or oversized results trap.
Only the actual count advances the loop's cumulative total; EOF and
error take the terminal branch. The native length observed after the
loop is cross-checked against the cumulative count before releasing the
owner and returning its full unsigned word. Allocation denial releases
the empty owner without an input request.

The emitted executable has only the required private stream-enabled
byte-buffer object (the two stream symbols added to the existing eight).
No scalar I/O, bulk-append or UTF-8 object is introduced. There is one
static bulk read call relocation for both N=1 and N=4096, with comparable
object size; the bound is not a literal expansion factor. An independent
test-only startup writes the returned register as eight bytes and
checks the full native result 4096 rather than merely the Linux exit
code. Normal production startup remains unchanged, so normal process
exit observes the low eight bits. Native source tests additionally
check regular-file positioning, packetized short pipe reads, EAGAIN
after a nonempty prefix, closed stdin, the zero/one/full bounds, surplus
input, and ordinary reserve denial under a real calibrated address-space
limit. They are behavioral evidence, not proof of arbitrary machine-code
refinement; independent decoded validation is separate.

```sh
cd rable
RUSTUP_TOOLCHAIN=1.100.1 cargo +1.100.1 test --locked -p rable-codegen --lib byte_buffer::bulk_stream_lower::tests
RUSTUP_TOOLCHAIN=1.100.1 cargo +1.100.1 test --locked -p rable-codegen --test bulk_stream_loop_native
```

## Consuming UTF-8 Result

The checked acyclic profile also supports a consuming UTF-8 conversion
terminator. Its two successor edges use the same physical owner slot,
as a String on success or the original Vec<u8> on failure. Native lowering
does not allocate, copy or retag storage. A zero token selects success
without a call; a positive token invokes the existing private initialized
prefix checker once. Exactly 1 selects success, 0 selects failure and
other values trap rather than masquerading as a valid result. A reachable
conversion terminator enables the same optional UTF-8 runtime export as
an explicit validity check; unrelated profiles keep the old ABI.

The native test executes all 256 one-byte input cases, compares the owned
payload on each branch, checks real EOF and host I/O error, and checks both
allocated and allocation-denied empty owners. It also checks that a false
postcondition and use of a consumed source cannot produce an ELF artifact.
These are native behavioral tests of the separately admitted profile,
not an end-to-end machine-code proof.

## Private read-only file ABI preparation

The file helper remains forbidden to ordinary source code. A fixed,
test-only Cranelift caller links its no_std object with the ordinary static
startup. Its object accepts only the compiler-selected file import set;
the runtime contributes the exact base symbols plus the three file symbols,
alongside optional UTF-8/append symbols when requested. A file-enabled object
cannot pass the ordinary buffer export allowlist. Negative open probes import
only the subset they actually call.

The native probe uses an isolated temporary regular file, confirming the
high-bit file-token domain, positive partial counts, EOF, initialized-prefix
preservation, stale-token rejection, and path-owner preservation. A separate
probe verifies ordinary open failure with a missing file and a restricted
file-descriptor limit. This tests static linkage and native behavior but
provides no source-level admission, host confinement, or proof of arbitrary
Cranelift refinement. See the [runtime contract](../rable-runtime/native/READONLY-FILE.md).
## Separately admitted one-byte read-only file profile

`emit_file_buffer_elf` is distinct from ordinary acyclic byte-buffer and
stream-loop admission. It requires the private `VerifiedFileBuffer` proof
token and rechecks the closed file-specific MIR shape. The verified profile
permits one statically present open, at most one one-byte read, and one live
file capability; it never exposes native handle integers, descriptors, or
pointers at source. File and path-predicate runtime exports are selected only
when their corresponding operations occur on structurally reachable edges.

An empty source path sentinel produces error 3 directly. Otherwise open
calls the existing raw Linux path helper; the high-bit nonzero serial domain
selects the File payload and errors 1 and 3 select the scalar error payload.
Unexpected statuses, including the impossible fresh-slot exhaustion 4, trap.
An explicit application pathname predicate invokes its separate strict UTF-8
helper (empty sentinel is false); raw open itself remains byte-oriented.

Read requires the proof-authorized request of one, maps native counts 1/0 to
Data/EOF with initialized actual count 1/0, and maps ordinary -10 to host
error with actual zero. Other statuses trap. Close accepts exactly 0 or -10,
retires the physical file slot on both ordinary outcomes, and returns a
boolean. Source ownership, resource retirement, initialized bounds, and
terminal results are independently checked in the typed proof. No source
admission accepts generic file descriptors or other arbitrary host effects.

Native tests compare file contents unchanged, exact initialized payload and
count on data/EOF/EIO, missing file/directory and descriptor-denied open,
empty sentinel, actual destination allocation denial after open, and separate
raw non-UTF8 versus strict-path policy. Negative proof cases leave no artifact.
The host tests use only isolated local temporary files. This is explicitly
not a claim of host confinement, an immutable file snapshot, or arbitrary
machine-code refinement; independent decoded validation is separate.

## Dedicated typed pure byte stdio build

The `build-byte-stdio` command is separate from ordinary and byte-buffer
emission. It consumes the immutable `VerifiedPureByteIo` binding, compiles
the bound ordinary helper through the existing checked scalar ABI, and
lowers its typed call to a real runtime call in a scalar-only caller.
The helper and the stdio support objects are generated internally; no
foreign object or arbitrary linkage is accepted. Before publishing the
single ELF, the builder validates all 516 existing modeled stdio
policies including each actual decoded helper call, and executes the
same cases with controlled native fixtures on the unchanged candidate.
There is no general native refinement theorem. See the
[profile and validation notes](../../docs/typed-pure-byte-stdio.md).

## Bounded acquired-file fold admission (backend API)

`verify_fixed_file_fold` builds a fixed acquisition plan for a checked
standalone ordinary source projection; `build_file_fold_elf` consumes only
that verified composition, not arbitrary source, MIR, or a separately
selected entry point. The explicit CLI selects this backend via `rable build FILE.rb --profile file-fold -o OUTPUT` with a fixed maximum of 4096 bytes. Its supported
source roots are `fold_init()->State`, `fold_step(State,u64,u64,u64)->State`,
and `fold_finish(State)->u8`, with a nominal State of one to eight flat
integer/bool Copy fields. Each ordinary function must be verified, total,
effect-free and non-generic. Original preconditions are preserved; generated
wrappers establish/preserve the state invariant and prove an application
exit status of 0..127. Unknown proofs, unsupported calls/ABI/layout, and
incomplete model observations reject rather than fall back to another path.

The compiler owns the fixed relative `input.txt` read-only acquisition and
capacity (0..4096 bytes). The canonical acquisition proof covers EOF,
partial progress, transport failures, consuming close and resource cleanup
under its explicit abstract file/allocation semantics. On success the
machine caller copies only initialized bytes into a bounded private stack
slot after successful close, releases the buffers, then calls the proved
roots over exact sequential nonempty chunks of at most 16 bytes (little
endian lo/hi/used, zero inactive lanes). An empty file passes init directly
to finish. Binary data is accepted as data even if the acquisition's strict
UTF-8 predicate is false. Transport exits 130..135 are disjoint from
application statuses and trigger no application callbacks.

The static Linux x86-64 ELF is first retained with non-executable 0400 mode.
The checked builder binds exact object and linked function identities,
call relocations and private frame metadata, then compares a finite sampled
corpus against the independent acquisition/source MIR reference and decoded
machine observation, including actual callback arguments, returned state,
ordered snapshot, and exact exit. The threshold allocation policy samples
path denial and, where possible, main-buffer denial; it does not realize
all independent allocation-denial histories. The abstract acquisition proof
covers those histories separately. Sampled model cases do not prove native
behavior for every possible file byte sequence, read partition, resource
schedule, compiler/runtime implementation, or real Linux host. The separately
ignored physical regression is only for a fixed trusted development fixture,
not general public candidate execution or a physical resource trace.

Compilation starts no generated executable and never opens a caller's
runtime input.txt. A candidate is rejected on budget exhaustion or a
comparison mismatch. Only after the model gate does it become executable
and get atomically hard-linked without replacing an existing output. The
runtime opens its fixed file only when the program is launched in a trusted
working directory. The checked private temporary identity checks are not a
sandbox against concurrent same-UID mutation.


### Experimental own O0 scalar stream model

The non-default Linux x86-64 feature `own-o0-scalar-stream-model` exposes
`validate_experimental_own_scalar_stream`. It accepts a sealed
`VerifiedStreamLoop` for the canonical counted read/push graph (literal
bound 0�64), with an owned finite policy: Available or Denied reservation
and explicit stdin byte/EOF/error replies. There is no source-text fixture
matching. At most N+2 supplied replies are admitted, allowing the existing
unused trailing-reply behavior. A missing reply is typed incomplete
evidence with its live owner prefix, never a successful return.

The function privately links compiler-owned support objects with the
existing compiler tooling (`rustc`, `as`, `ld`) and compares the decoded
original image with the source model, including actual rank, local words,
mapped bytes and pending read position. It returns only a proof/policy-bound
model report, not object/ELF bytes or a file path. No generated process is
launched and no host stdin is read. This finite comparison is not a general
stream CFG or write chronology proof; it does not select or replace the
normal compiler backend, and it has no fallback.


### Experimental own O0 FileBuffer model

The non-default Linux x86-64 feature `own-o0-file-buffer-model` exposes
`validate_experimental_own_file_buffer`. It accepts a sealed
`VerifiedFileBuffer` proof (parameterless acyclic file CFG, one static open,
at most one positive one-byte read and normal cleanup) plus an owned finite
policy of allocation/open/read/close replies. A missing reply is a typed
incomplete boundary; extra unconsumed replies are rejected. The independent
source history envelope remains 64 bytes per owner, four allocation
replies, 256 steps, 1024 rows and the existing 4 MiB transcript cap. Every
source history must fit these bounds even if the selected policy would
stop early.

The abstract basename is derived exclusively from the live initialized
source owner at the proved open terminator, including exact missing-open
histories. Only nonempty 1�64-byte single-component names without NUL,
slash or backslash (excluding . and ..) enter the new model; if the source
never reaches open, there is no basename role. The old fixed File watcher
and large threshold model retain their original admission rules.

The compiler's existing fixed support objects are privately linked by
`rustc`, `as` and `ld`. The independent decoder compares the exact source
history, owner bytes, calls, descriptor phases, read-prefix effects and
pending response, and returns a proof/policy-bound report only. No host
file is opened, no generated process is launched, no linked bytes or
filesystem output path is exposed. This is separate from FilePrefix and
does not select the default backend or provide a fallback.
