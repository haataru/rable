# Verification report format, version 1

Use `rable verify --json source.rb` (or `rable verify source.rb --json`) to receive one JSON object on stdout. Source-read, parse, type-check and verification failures are represented structurally; the program returns 1 for any non-admitted module, 0 for an admitted module, and 2 for an invalid invocation. The latter is a CLI usage error, not a verification report.

The schema is:

- `schema_version`: currently integer 1.
- `file`: path as provided to the CLI, rendered as UTF-8 (non-UTF-8 path bytes are replaced).
- `status`: `verified`, `refuted`, `unknown`, or `error`. `error` indicates a failed front-end stage; `refuted` takes precedence over `unknown` when both kinds of proof findings exist.
- `admitted`: true only if the verifier returned a witness and all reported findings are proved.
- `diagnostics`: front-end errors, each containing `stage`, `message`, and `location`. A source-local diagnostic also includes an additive `file` field giving the actual file; byte locations are relative to that file rather than the root input. A location is null for errors without source coordinates; otherwise it contains half-open UTF-8 byte offsets `start_byte/end_byte` and 1-based `line/column` measured in Unicode scalar values.
- `findings`: proof findings in verifier report order, with 1-based integer `id`, `function`, `obligation`, `status` (`proved`, `refuted`, or `unknown`) and `counterexample`. A counterexample is an array of name/value string pairs, preserving exact integers rather than losing precision in JSON floating-point consumers.

A report ID identifies a finding within one invocation, not a permanent source ID or proof hash. A successful function-wide summary is not a count of the underlying verification conditions. Findings use the verifier's own location information (e.g. MIR block/check IDs); no invented source span is attached. An empty counterexample does not imply correctness. Unknown findings, including insufficient inductive invariants, are not proof that a concrete input violates a specification. See the logic crate's proof documentation for the distinction between solver countermodels and replayed inputs.

Human-readable `rable verify source.rb` reports the number of recorded proved,
refuted and unknown findings alongside the module's admission status. The
counts describe findings in this verification report, not all mathematical
obligations or solver queries; a failed check may prevent dependent checks.
The summary does not imply a runnable native entry point or that an executable
was emitted. Unknown means not proved, not necessarily false. A source-read,
parse or type-check error is reported without a proof summary. The JSON
format and exit codes are unchanged.

## Canonical typed MIR identity (not verification)

```sh
rable emit-mir examples/modules/demo/main.rb -o out/demo.rmir
rable check-mir examples/modules/demo/main.rb out/demo.rmir --json
```

Emission lowers source normally and publishes canonical binary MIR without
clobbering an existing output. Comparison bounds and structurally decodes
the artifact, re-encodes it, freshly lowers source, then compares exact
bytes and typed values. The separate JSON schema reports match/different/error
and always has `proof_checked:false` and `admitted:false`. No direct
artifact-to-native build or portable proof replay is provided. See
[canonical artifact identity](canonical-mir-cli.md) for precise exit codes,
framing and machine-readable fields.

## Portable independently replayed linear proofs

```sh
rable generate-portable examples/linear/affine.rb -o out/affine.rprf
rable check-portable examples/linear/affine.rb out/affine.rprf --json
rable build-portable examples/linear/affine.rb out/affine.rprf -o out/affine
```

Generation may use a solver for evidence discovery, then independently replays
the evidence before publishing. Imported checks and builds regenerate the
actual source-derived MIR and query sequence and independently check complete
SAT witnesses and UNSAT contradiction certificates. There is no ordinary
solver fallback. A successful replay issues a fresh private admission; a
stored token is never deserialized. The binary envelope is bounded and
canonical, outputs are no-clobber, and stale/altered/incomplete evidence fails
closed. Check JSON reports `solver_used:false` and admission only on
successful independent replay. See the [portable evidence envelope](portable-proof-envelope.md)
for exact framing, exit codes and supported linear fragment.

## Replaying solver queries

When investigating a verification decision, collect the *actual* SMT-LIB strings supplied to the solver:

```sh
rable verify examples/negative/off_by_one.rb --json --emit-vcs /tmp/off_by_one-vcs.json
```

This command exits 1 because the example is refuted, but it still writes the trace artifact. Pick a fresh output path; the CLI never overwrites an existing file. If writing the requested artifact fails, the command exits nonzero and explains the publication error on stderr even when verification itself succeeded.

The trace file is a versioned JSON object containing:

- `schema_version`: integer 1.
- `verification`: the same object as the ordinary JSON verification report.
- `trace_complete`: false if the trace collection budget was exhausted; in that case verification reports an unknown finding. True means all attempted solver interactions were captured, **not** that all possible obligations were explored. Front-end errors have zero interactions.
- `queries`: records in solver-call order, with zero-based IDs, function names, obligation labels (`prove:` for negated proof goals, `feasible:` for path/requires satisfiability), raw `solver_outcome` (`sat`, `unsat`, `unknown`), optional `detail`, and the exact `smtlib` string. The latter includes any model projection command actually sent.

Extract a query as ordinary SMT-LIB using an optional external utility (Python is not required by Rable):

```sh
python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["queries"][int(sys.argv[2])]["smtlib"], end="")' /tmp/off_by_one-vcs.json 0 > /tmp/query.smt2
z3 /tmp/query.smt2
```

The optional standalone `z3` executable is needed only for this replay; regular Rable verification uses the shared library. Inspect the query's label before interpreting its result: feasible SAT can be expected, and SAT for a negated goal is not necessarily a reachable counterexample. Goal simplifications may produce no solver calls at all. The trace is opt-in and limited to 64 MiB/8192 records. Timeouts, solver versions and model choice can change results or counterexamples; IDs refer to one run, not stable source locations. This is diagnostic evidence for reproducing the current verifier's queries, **not** a proof certificate, a complete dump of all mathematical obligations, or an alternate route into code generation.

## Calls and their proof reports

For a module with acyclic function calls, including supported fixed-array arguments, `verify` reports findings in proof order: a callee is checked before functions depending on its contract. Thus finding IDs need not follow declaration order. A precondition failure is attributed to the call site in the caller's MIR; a false callee postcondition prevents any caller from being admitted simply on that declaration's say-so. The JSON report format and the requirement for a private verifier admission witness are unchanged.

Array arguments are checked against the declared shape. The called function receives an independent value copy and its contract observes that value, including any entry snapshot. Array arguments must contain at most 16 scalar elements; no more than 32 flattened ABI words may be passed to a function. These constraints are internal and do not change the process exit observation.

## Compositional owned records

Named records may contain other named records with scalar integer/Bool
leaves, including concretely specialized scalar-generic children. A nested
field path such as `old(state).meta.stamp.generation` or
`result.meta.address.page` is an ordinary typed projection in a contract.
Nested record constructors and results are independent owned values; constructor
evaluation follows source order, not declaration/layout order.

The internal aggregate call ABI recursively flattens scalar slots and counts
hidden result pointers against the 32-word signature cap. The example
`examples/nested-records/word_cap.rb` exercises exactly 32 argument words
with a scalar result and 31 argument words plus a hidden result slot; the corresponding 32-word aggregate-return negative is rejected.
Cyclic definitions, oversized/deep trees, wrong nominal children, malformed
field paths and contained sums/references are outside this profile. Bounded scalar-array fields are described below. Direct nested field assignment is described below.

```sh
rable validate examples/nested-records/storage_state/main.rb
rable validate examples/nested-records/snapshot_order.rb
rable validate examples/nested-records/word_cap.rb
rable build-scalar-object examples/nested-records/storage_state/main.rb --entry inspect -o out/state.o
```

See the [nested storage-state example](nested-record-storage.md) for the actual
module APIs and independent full-width scalar C observation. The private
record layout is never exposed to C.

## Direct mutable owned record paths

An initialized mutable local record may assign a scalar leaf or an exact
owned subrecord via a direct declaration path, such as
`state.meta.cursor = 3;` or `state.meta.stamp = next_stamp(&mut counter);`.
The RHS runs before replacement of the selected typed field span, preserving
every other field and any prior owned copy. An immutable root, incompatible
nominal/type, missing path, borrowed root or escaped reference cannot acquire
write permission through a nested path. Dynamic indexed scalar-array fields are described in the next section.

```sh
rable validate examples/nested-records/storage_state/mutable_main.rb
rable validate examples/record-fields/subrecord_snapshot.rb
rable verify --json examples/record-fields/negative/stale_old.rb
```

The [mutable metadata state example](owned-record-field-state.md) includes
a bounded update loop with exact full-root frame invariants and an independent
scalar C observation. The runtime entry remains scalar-only.

## Bounded owned scalar-array fields

A named owned record may have fixed scalar array fields, including under
nested record paths. An initialized mutable root can replace an exact array
field or write `state.storage.data[i]` with a checked relative index. Its
RHS is evaluated and snapshotted before the indexed store, and all unrelated
cells/fields and prior copies remain independent. Projecting `state.data`
by value makes an owned array snapshot. Array field sizes are 0–32 inside
the existing bounded flattened record layout; an entirely zero-word record
is rejected.

```sh
rable validate examples/owned-queue/main.rb
rable validate examples/owned-queue/field_index_order.rb
rable validate examples/owned-queue/empty_field.rb
rable verify --json examples/owned-queue/negative/out_of_bounds.rb
```

The [owned queue artifact](owned-queue-artifact.md) implements a four-cell
FIFO with typed success flags, exact relative index/frame contracts,
wrap/full/empty behavior and an independent scalar native C observation.
Bounded arrays of records are described below. Arrays of arrays in the
owned aggregate ABI, reference/sum fields in records, arbitrary external
addresses and general dynamic allocation remain excluded.

## Finite-width bitwise operators

Integer `&`, `|`, `^`, and unary `~` act on the declared fixed-width
word. The binary operands must match widths and signedness exactly. Shifts
use a `u64` count strictly below width; finite-word left shift truncates,
while right shift is arithmetic for signed words and logical for unsigned
words. This is separate from ordinary checked arithmetic; contract bitwise
operands must themselves be representable.

```sh
rable validate examples/bitwise/page_flags/main.rb
rable validate examples/bitwise/signed64.rb
rable validate examples/bitwise/unsigned64.rb
rable verify --json examples/bitwise/negative/count_width.rb
rable build-scalar-object examples/bitwise/page_flags/main.rb --entry exercise -o out/flags.o
```

See the [page metadata codec](fixed-width-bitwise.md) for precise
encode/decode/frame contracts and the independent exhaustive 256-word C
transport fixture. Unsupported bitvector obligations cannot silently
fall back in independent linear certification.

## External scalar object entry

```sh
rable build-scalar-object examples/scalar-abi/transport.rb --entry increment -o out/increment.o
rable build-linear-scalar-object input.rb --entry entry -o out/linear.o
```

These commands use the same local project loader and proof admission, require
an explicit root entry and `.o` destination, and never overwrite an existing
file. The separate scalar export `rable_entry_scalar` accepts 0–8 canonical
64-bit words and returns two 64-bit words: status and full-width result. The
boundary rejects noncanonical Bool or narrow integer transport before entering
the verified body. Status 1 returns zero, and status 0 returns the exact
canonical result. The old parameterless `build-object` ABI is not changed.

Only explicitly total+verified root nongeneric scalar-only entries with
empty or literal-true preconditions may be exported. Linear mode additionally
requires independent linear source certificates and has no ordinary fallback.
See [the scalar ABI contract](scalar-external-abi.md) for C declarations,
transport encodings, tests and boundaries.

## Typed constants and named fixed capacities

Immutable scalar `const NAME: T = expression;` declarations are evaluated
with checked finite-width semantics before typed MIR. Public constants can
be explicitly imported and aliased. A named array capacity must resolve to
an exact u64 constant and stays subject to the existing storage limits.
Local bindings and parameters shadow constant expressions, but the array
length namespace remains constant-only.

```sh
rable validate examples/named-capacity/main.rb
rable validate examples/named-capacity/shadow_quantifier.rb
rable build-scalar-object examples/named-capacity/main.rb --entry exercise -o out/named-queue.o
```

The [named-capacity artifact](named-capacity-artifact.md) uses shared queue
bounds and compile-time mask constants across modules. Native tests compare
the named project against a literal-equivalent source copy and observe the
same scalar C interface. Invalid constant graphs, types, capacities and checked
arithmetic fail closed before native output.

## Bounded owned record arrays

A named owned record may appear as the exact element type of a bounded
one-dimensional owned array, including a record field. Indexing yields an
owned element snapshot; a direct mutable owned path may replace the whole
element under a proved relative index. Nested field projection from a copied
element is allowed; partial dynamic field assignment through an indexed
element is not. The recursively flattened element width and count contribute
to the existing 32-word private storage/signature limits even for nested
fields. A zero-length record array may share a record with another nonzero
field; cycles through zero-count arrays still fail.

```sh
rable validate examples/slot-table/main.rb
rable validate examples/slot-table/exhausted.rb
rable validate examples/slot-table/cell_order.rb
rable build-scalar-object examples/slot-table/main.rb --entry exercise -o out/slots.o
```

The [slot table](owned-slot-table.md) uses named capacity, bounded first-fit,
generation and occupancy fields to reject full/exhausted/stale/invalid
operations without any raw address. Independent C observes only the scalar
entry; the private whole-cell array layout is never exported.

## Checking explicit dependent proofs

`rable prove FILE.rproof` checks one closed theorem in a separate dependent calculus. It accepts a theorem only after checking both the declared type and the proof against that type under the empty context. Successful checking returns 0 and prints the theorem's label; 1 reports an invalid term (including malformed input), a resource-limited inconclusive result, or a file-read error. Invalid invocation syntax returns 2.

The proof syntax is a single S-expression with ASCII whitespace, no comments, and an ASCII name:

```lisp
(theorem identity_nat
  (pi nat nat)
  (lam nat (var 0)))
```

All variables are zero-based de Bruijn indices: `(var 0)` refers to the nearest enclosing binder, not a free variable. Binder domains are outside their scope; the codomain of `pi`/`sigma` or body of `lam` is inside it. The constructors are:

- `(var N)`, `(sort N)`
- `(pi A B)`, `(lam A body)`, `(app f x)`
- `(sigma A B)`, `(pair Sigma a b)`, `(fst p)`, `(snd p)`
- `nat`, `zero`, `(succ n)`, `(nat-elim motive base step scrutinee)`
- `(eq type lhs rhs)`, `(refl type value)`, `(transport type from to motive proof value)`

See [the dependent kernel design](dependent-kernel-design.md) for precise typing and equality rules. The name is diagnostic only; there are no global theorem declarations, recursive definitions, imported axioms, tactics or inference holes. Default limits include 8 MiB input, depth 128, 100000 structural nodes, a 200000-step budget per checking invocation and universe bound 16. The parser and checker enforce their own resource limits independently. These bounds are implementation constraints, not theoretical restrictions on the mathematics.

Proof documents are not compiler certificates: they carry no relationship to any specific `.rb` source, MIR, native ELF, or SMT-LIB query. The `prove` command neither calls Z3 nor grants an admission witness for codegen. See [the proof fixtures](../examples/proofs/) and [independent Lean models](../formal/lean/) for comparisons.

## Named proof modules

`rable prove-module FILE.rmodule` accepts a single named module with one or more definitions and theorems. All declarations are checked in sequence; any failure rejects the module without printing partial success. On success stdout is `proved module PATH: NAME (N declarations)` and the exit status is 0. Invalid terms, invalid names, unresolved or duplicate declarations, resource exhaustion or unreadable sources result in exit status 1 and a diagnostic on stderr. A resource-limited result is explicitly inconclusive. Invalid invocations return 2.

A module uses `(module NAME DECLARATION...)`, with declarations `(def NAME TYPE VALUE)` and `(theorem NAME TYPE PROOF)`. The distinction is a label, not a way to bypass type checking. Names resolve to the nearest lexical binder or a prior fully checked closed declaration; recursive and forward references are rejected. The term grammar is the same explicit calculus as `.rproof` except that binders have the form `(pi NAME DOMAIN BODY)`, `(lam NAME DOMAIN BODY)`, or `(sigma NAME DOMAIN BODY)` and references use scoped identifiers rather than numeric de Bruijn indices. A binder is not in scope in its own domain. Shadowing is legal, but using a shadowed name at the old binding's type can fail. The atoms are case-sensitive `nat` and `zero`.

```sh
rable prove-module examples/proof-modules/functions.rmodule
rable prove-module examples/proof-modules/naturals.rmodule
rable prove-module examples/proof-modules/dependent_pairs.rmodule
rable prove-module examples/proof-modules/negative/shadowed_function.rmodule
```

The named front end is bounded and fail-closed. It has no imports, I/O, arbitrary axioms, proof search or fallback to Z3; every successful named declaration is checked by the existing term kernel. It is not a compiler certificate mechanism. The proof source input cap is 8 MiB. See [the module grammar and elaboration rules](named-proof-modules.md).

## Fixed-width integer observations

The executable entry function may return any of the signed or unsigned 8-, 16-, 32- or 64-bit integer types (or bool/unit). Native representation is canonical: signed values are sign-extended and unsigned values are zero-extended to the process ABI's 64-bit return register. `validate` prints and compares the entire bit pattern via its decoded ELF model, in addition to comparing the low exit byte observed by the OS. Thus a contextual literal `-128` at type `i8` is modeled as `0xffffffffffffff80`; its actual process exit status is 128. A successful `validate` still exits 0.

Widths are distinct, and the CLI does not coerce mismatched integer arguments, results or array indexes. Overflow, underflow, zero divisors and signed minimum divided by -1 (also for remainder) are checked at each width. Proof counterexamples appear as exact decimal strings.


## Explicit integer conversions

`cast::<TARGET>(operand)` is an explicit, checked conversion between integer types. It never implicitly changes the operand's type or hides its prior arithmetic checks. For a runtime operand that would overflow its own width, verification reports the original overflow even if the destination width is larger. The mathematical value of a well-defined cast is unchanged, and the destination's inclusive representable interval is a proof obligation. In specification expressions, casts also have a definedness obligation; mathematical arithmetic remains exact for the supported terms.

The target does not contextually type unsuffixed integer operands. Declare a `u64` literal in a `u64` binding before converting if the literal is outside `i64`. A successful build doesn't truncate or reinterpret the numeric value; the internal representation remains a canonical 64-bit value. An unsafe cast's concrete input, if replayed, appears in counterexamples as an exact decimal string. Noninteger source or target, and implicit conversions, are MIR-stage errors.

```sh
rable validate examples/casts/signed_widen.rb
rable verify --json examples/casts/negative/negative_to_unsigned.rb
rable verify --json examples/casts/negative/u64_max_to_signed.rb
```

## Checking independent linear contradiction certificates

The linear-certification interface is independent of the dependent-term proof language. Its four commands return 0 on complete success, 1 on invalid/unsupported/inconclusive input or I/O failure, and 2 on invalid usage:

- `rable certify-linear FILE.rb [--emit-certificates OUTPUT.json]` performs ordinary verification and then independently certifies every completed UNSAT query in the verifier's actual trace. No output file is created unless certification succeeds in full. The optional JSON artifact uses no-clobber publication.
- `rable build-linear FILE.rb [-o OUTPUT]` admits native codegen only if certification succeeded; the ordinary build path is not a fallback. As with ordinary build, the ELF requires a valid process entry and existing output files are not replaced.
- `rable certify-query QUERY.smt2` accepts a single strict SMT-LIB query in the supported fragment and writes only the checked text certificate to stdout. This search/check path does not invoke Z3. It cannot certify satisfiable queries or unsupported operations.
- `rable check-linear-query QUERY.smt2 CERTIFICATE` reparses the exact query and checks supplied multipliers against its canonical branch rows. It performs no search and does not consult the solver. On success it reports a checked contradiction; failure never prints a success message.

The raw query cap is 2 MiB. The proof text is restricted to ASCII-decimal tokens separated by ASCII whitespace, except the literal version header and branch labels. The file cap is 16 MiB. The deterministic version-1 format is:

```text
rable-linear-v1
branches 1
branch 2
0 1
1 1
```

Each `branch N` header is followed by exactly N pairs of a zero-based canonical row index and a positive i128 multiplier, sorted by strictly increasing row index. The branches follow the canonical expansion order of the query. `branches 0` is possible only for a normal form with zero branches. At most 256 branch certificates and 1024 multiplier pairs per branch are allowed. The checker independently verifies row indices, coefficients, constant bound and branch count; changing a query or a multiplier can invalidate the result. See [linear-certificates.md](linear-certificates.md) for precise normalization rules.

The optional program artifact is JSON version 1, with `schema_version`, `file`, `total_queries`, `certified_unsat_queries`, and `certificates`. Each certificate record contains its zero-based `query_id`, `function`, `obligation`, exact solver `query` (SMT-LIB string), and the version-1 `certificate` text. This artifact contains only the completed UNSAT queries independently certified, not all solver calls. Extract a pair with an optional helper:

```sh
python3 -c 'import json,sys; c=json.load(open(sys.argv[1]))["certificates"][0];open(sys.argv[2],"w").write(c["query"]);open(sys.argv[3],"w").write(c["certificate"])' out/affine-certs.json /tmp/affine.smt2 /tmp/affine.rlinear
rable check-linear-query /tmp/affine.smt2 /tmp/affine.rlinear
```

A checked raw certificate establishes a contradiction of that query in the supported normalization model. It is not an authenticated source fingerprint, a general proof certificate for MIR, or a proof that a particular executable is correct. Program certification still trusts the VC generator, syntactic simplifications and ordinary SAT feasibility behavior, and rejects unsupported UNSAT scripts instead of treating solver answers as mathematical witnesses.

## Nominal record diagnostics and ABI

A concrete `struct` declares a nominal owned record with 1–16 fields, scalar leaves, bounded scalar arrays, bounded arrays of records or nested bounded records. Construct values with `new Name { field: expression, ... }`; use `value.field` for reads and `old(parameter).field` for entry snapshots in contracts. Every literal initializer is evaluated in source order, then stored in declaration order. Missing, duplicate, extra or wrongly typed fields, nominal mismatches, unsupported nested field shapes or generic instantiations, and field mutation through immutable or non-owned roots are MIR errors. Whole replacement and typed field-path writes to a mutable owned record are by value.

Record arguments must be immutable and no field may be passed as a shared record pointer in the native ABI. A record is flattened into one canonical 64-bit machine word per scalar field in declaration order, within the 32-word signature limit. Flat record results are supported for explicitly total non-entry helpers; aggregate results from the process entry are rejected.

Verification findings for a refuted record contract include replayed exact field values using name paths such as `p.x`, `p.y`, and `p.active`. They appear as decimal or boolean strings, preserving width-independent precision.

```sh
rable validate examples/records/heterogeneous.rb
rable verify --json examples/records/negative/bad_field_contract.rb
rable build-linear examples/records/linear_record.rb -o out/record
```

Linear certification can check record-based arithmetic when its actual UNSAT queries are in the supported fragment; it is not guaranteed for all record contracts.


## Returned aggregates

A helper declared `#[total]` can return an exact bounded nominal owned record or fixed scalar array of length 0–16. It may inspect all result fields or indices in `ensures` and compare against entry snapshots. Wrong nominal identity, incompatible array length, unsupported or oversized return shape and an aggregate process entry result are MIR errors. False field or index contracts produce replayed input witness paths in the same verification JSON format as other failures.

The native ABI passes an internal caller-owned result pointer as its first argument word, never a source-visible pointer or an aliased argument. Each returned field is initialized before use; independent returned values may be copied, reassigned or passed onward. The pointer counts toward the 32-word signature limit. A zero-length array occupies a minimum temporary stack slot but writes no elements. `validate` still compares the scalar process result after the program's aggregate helper calls.

```sh
rable validate examples/aggregate-results/full_abi.rb
rable validate examples/aggregate-results/empty_array.rb
rable verify --json examples/aggregate-results/negative/false_field_contract.rb
rable build-linear examples/aggregate-results/returned_records.rb -o out/points
```

A compatible aggregate-return module may also pass `certify-linear`; the ordinary conditions and supported-query restriction remain unchanged.

## Unit enum verification and diagnostics

Declare unit variants with `enum State { Idle, Ready, Done }`, construct with `State::Ready`, compare only with values of the same nominal type, and inspect via exhaustive `match expression { State::Idle => { ... }, State::Ready => { ... }, State::Done => { ... } }`. Every variant must have exactly one arm. Missing, duplicate, extra or wrong-enum arms, invalid declarations, unsupported payload shapes/generics and attempts to use enum values as integers are rejected before execution. Enum parameters and results are allowed for explicitly total nonrecursive helpers, but not as the native process entry result.

The verifier models enum tags within the declared finite set; concrete counterexamples reconstruct the original variant name rather than exposing the internal tag. The CLI's JSON format is unchanged.

```sh
rable validate examples/enums/copied_state.rb
rable verify --json examples/enums/negative/false_enum_contract.rb
rable build-linear examples/enums/transition.rb -o out/transition
```

The failing example reports a concrete `state=Ready` input. Linear certification is available for enum-based programs whose actual UNSAT scripts stay within the supported fragment.


## Payload-bearing sums

A nominal enum may contain unit and bounded owned payload variants, including integer/bool fields, owned records and bounded scalar/record arrays. Construct with `Maybe::Some(value)` or `Maybe::None`; match with an exhaustive list of variant arms and their exact payload binding counts. Bindings are immutable, and the scrutinee is evaluated once. Test a variant with `is_variant(value, Enum::Variant)`, or access one of its typed fields with `payload(value, Enum::Variant, INDEX_LITERAL)`. The accessor requires the named variant actually to be active, including in specifications. The verifier checks this obligation, its reference interpreter enforces it, and native lowering retains an explicit tag trap on each payload read.

An invalid or unproved access prevents native compilation. A replayed violation of a payload contract names both the active variant and its fields. For example, the negative fixture reports `m=Some` and `m.Some.0=7`. These names and exact values use ordinary JSON counterexample pairs; inactive slots are not reported as user inputs.

```sh
rable validate examples/sums/guarded_projection.rb
rable validate examples/sums/full_abi.rb
rable verify --json examples/sums/negative/wrong_spec_variant.rb
rable build-linear examples/sums/linear_sum.rb -o out/sum
```

A payload sum has up to 16 variants, 15 declared logical payload fields and 32 flattened words including the tag. Scalar-only sums retain the 16-word limit. Inactive scalar leaves are canonical zero/false; only scalar-only sums admit same-nominal equality. A helper argument copies the entire value; a helper return uses the hidden caller-owned result slot, counting its pointer against the 32-word signature bound. Process entry payload results, nested/recursive sums, references and nested arrays are rejected. Raw tag values are not source-visible. Ordinary verification can check more payload contracts than independent linear certification, which rejects unsupported actual query shapes instead of falling back.



## Explicit generic scalar record instances

Use `struct Box<T> { value: T }` and explicitly instantiate `Box<i8>` in both types and constructors, e.g. `new Box<i8> { value: -7 }`. Templates support 1–4 distinct parameters, whose actual arguments must be scalar fixed-width integers or bool. Template validation also covers unused templates and concrete type references in dead branches. Flat scalar layout and exact nominal identity are retained through monomorphization; the CLI diagnostics may display generated internal type labels, but user counterexample paths retain the original binding and field names, e.g. `b.value`.

Different arguments give different nominal types, even when a parameter is absent from the fields. Missing, excess or invalid type arguments, unsupported nested generic template fields, conflicting reserved-prefix identifiers and unknown or duplicate type parameters are rejected. Up to 256 concrete generic record instantiations are supported. Every instantiated record is verified through the ordinary MIR pipeline, and native ABI/result slots follow the existing record rules.

```sh
rable validate examples/generics/mixed_instances.rb
rable verify --json examples/generics/negative/false_generic_contract.rb
rable build-linear examples/generics/linear_generic.rb -o out/generic
```

## Freestanding relocatable object emission

```sh
rable build-object source.rb --entry boot_value -o output.o
rable build-linear-object source.rb --entry boot_value -o output-linear.o
```

Both commands accept the two required options in either order after the source path. `--entry` must name a source function using an ASCII identifier, and `-o` must name a fresh `.o` output file. Missing, duplicate or unrecognized options, an invalid identifier or a wrong output suffix are usage errors (exit 2). An unknown or inadmissible entry, ordinary proof failure, unsupported independent certification, or object emission/publishing failure returns nonzero. No existing output is overwritten; no partial object is published.

This is a distinct backend target: a relocatable x86-64 ELF64 `ET_REL` object, with a single global `rable_entry` symbol and no Linux executable wrapper or process syscall. The selected function must explicitly bear both `#[verified]` and `#[total]`, have no parameters, return an integer/bool/unit, and have an empty or literal-true precondition. The source module is verified as a whole; selecting an entry cannot skip an unrelated failing contract. A source `main` is not required. The linear-object command additionally checks every applicable UNSAT query certificate and passes the resulting exact admitted MIR token to the same backend without fallback.

The caller supplies a compatible x86-64 System V environment and aligned valid stack. No boot/runtime startup, external arbitrary-input interface, asynchronous interrupt safety or OS device access is implied. `run` and `validate` continue to target ordinary Linux executable sources. A hosted test harness that calls `rable_entry` can observe concrete behavior, but it is not proof of bootability or universal machine equivalence.


## Explicit generic function specializations

A declaration such as `fn identity<T>(x:T)->T { return x; }` denotes a template, and `identity::<i16>(42)` selects a particular concrete function. A callable specialization must meet the existing explicit-total and acyclic-call requirements. Function type arguments must be explicit concrete scalar or bounded owned ABI types (including records, fixed arrays and sums), with 1–4 distinct bound type parameters. Ordinary source types, contracts, record constructions and nested explicit generic calls are substituted using the concrete arguments before MIR lowering.

The compiler validates template declarations and structural references even when unused; it fully typechecks and verifies only the used concrete bodies. Different instances are verified independently. Wrong or missing arguments, unsupported owned layouts, invalid generic templates, recursive specializations, reserved-prefix source identifiers and generic `main` declarations are errors. No universal theorem across arbitrary generic type arguments is claimed. Template instance failures can mention generated function names (prefix `__rable_mono_fn_`) in the JSON findings, with concrete counterexample values. There is a separate 256-function-instance cap in addition to the generic record cap.

```sh
rable validate examples/generic-functions/nested_calls.rb
rable verify --json examples/generic-functions/negative/false_instance.rb
rable build-linear examples/generic-functions/linear_generic.rb -o out/generic-fn
rable build-object examples/generic-functions/freestanding/entry.rb --entry boot_value -o out/generic-entry.o
```

Freestanding exports and process entries cannot be generic templates. The selected closed source function may call fully instantiated verified helpers, as in the concrete `boot_value` wrapper above.


## Lexical slices over fixed arrays

Borrow half-open ranges with `let s: &[i64] = &data[start..end];` or `let s: &mut [i64] = &mut data[start..end];`. Type annotations are optional but must exactly match element type and borrow mode. Start, end, len and slice-index values use `u64`. Mutable endpoint variables may subsequently change; the borrow captures the original offset and length. Every access must prove both the view-local bound and backing-array address arithmetic. The compiler does not copy an array to form a slice.

Invalid intervals and out-of-slice accesses are proof failures, even where an out-of-slice array index happens to fall within the backing array. Replayed proofs report the concrete endpoint/index input, e.g. `start=3, end=2` or `i=2`. Write through a shared slice, conflicting whole-owner borrows, owner access during an exclusive borrow, unsupported escaping/reborrowing, non-u64 endpoints/indices and wrong annotations are type/lifetime errors. Lexical scope release restores access to the owner.

```sh
rable validate examples/slices/snapshot_endpoints.rb
rable validate examples/slices/exclusive_write.rb
rable verify --json examples/slices/negative/out_of_slice.rb
rable build-object examples/slices/freestanding/entry.rb --entry boot_value -o out/slice.o
```

There is no general slice runtime type for external calling conventions: lexical slice construction is local and lowered into captured bounds and checked indexing of the existing array. The freestanding object exposes only the usual closed scalar entry. The existing native validation compares concrete scalar output after slice reads/writes; this is not a universal proof of physical memory behavior.


## Shared fixed-array helper references

Explicitly total nonrecursive helpers may take immutable `&[T; N]` parameters with scalar integer/bool elements and fixed length 0–256. Supported caller arguments are a live shared lexical whole-array loan, an explicit `&data` of an owned array, or a forwarded shared parameter of the exact declared shape. A helper reads through `(*r)[i]` and `(*r).len()`, and contracts refer to the immutable entry referent using `old(*r)`. Dereferencing can also produce a by-value copy within existing aggregate limits.

These references are internal read-only call parameters, not unrestricted local/return values or external ABI arguments. A single native canonical pointer word addresses the caller-owned initialized array slot. The ordinary verifier checks bounds and treats the referent as an immutable snapshot. The independently executed model compares actual shared stack loads with the scalar result after the call. The pointer word counts toward the 32-word internal ABI limit, including any hidden aggregate result word.

```sh
rable validate examples/shared-refs/forward_alias.rb
rable validate examples/shared-refs/large_array.rb
rable verify --json examples/shared-refs/negative/out_of_bounds.rb
rable build-object examples/shared-refs/freestanding/entry.rb --entry boot_value -o out/shared.o
```

The bounds failure example reports a concrete `i=4` and referent values such as `r[0]=7`. Refuted postconditions use the same exact referent-index witness format. Writes through shared parameters, escaping/reborrowing/materializing reference values, explicit mutable-reference arguments, incompatible shapes and calls crossing the purity/totality boundary fail closed.


## Exclusive fixed-array effects

Use a `&mut [T; N]` parameter for an exclusive reference to a caller-owned fixed scalar array. The reference binding is immutable, but the verified helper may assign `(*r)[i]` after proving the index. In the postcondition `old(*r)` observes entry state and `(*r)` observes the updated referent. Caller proofs discard prior current-value facts about modified owners and may assume only proved callee contracts. A missing effect postcondition can therefore leave a correct caller's obligation unknown.

```sh
rable validate examples/exclusive-refs/value_snapshot.rb
rable validate examples/exclusive-refs/loop_effect.rb
rable verify --json examples/exclusive-refs/negative/false_contract.rb
rable build-object examples/exclusive-refs/freestanding/entry.rb --entry boot_value -o out/exclusive.o
```

Duplicate shared reference arguments are allowed, but a mutable argument cannot alias any other shared/exclusive argument to the same owner. Reference reservations apply throughout argument evaluation and nested calls. Scalars and aggregate values are snapshotted at their source argument evaluation before later mutating calls, which preserves evaluation order in compiled code and verification. Writes through shared references, reborrow/escape, invalid shapes, immutable owners, incompatible or aliased reference arguments and invalid index operations are rejected.

Refuted effect postconditions report concrete entry referent values such as `r[0]=7`. A stale post-state or an insufficient frame contract cannot be used to admit code. The exclusive ABI uses a caller-owned internal pointer, not an external input interface. It does not authorize raw pointer arithmetic or concurrent mutation.


A verified total internal procedure may declare `-> ()` or omit its return type; `set(&mut data, 42);` executes a unit-valued call as a statement. Normal completion and bare `return;` are both supported. Write effects and old/new referent contracts are checked exactly as for scalar-returning helpers. Unit does not become an ABI argument type.

```sh
rable validate examples/exclusive-refs/unit_procedure.rb
```


## Shared dynamic-slice helper parameters

Declare an immutable `&[T]` scalar slice parameter and read its selected referent via `(*r)[i]` or `(*r).len()`. The `old(*r)` entry snapshot is available as an index or length base in postconditions. A valid shared lexical range, explicit direct `&data[start..end]`, or forwarded shared slice parameter is accepted. There is no implicit fixed-array coercion. No slice-valued copy, return or external pointer ABI is supported. The separate exclusive mode is described below.

The internal ABI is pointer plus captured length, two words against the existing signature cap. The backing owner has length up to 256, but the currently supported logical slice profile is at most 64 elements, checked at creation/use by the verifier. Native code uses the checked extent and relative bound before accessing the backing storage. Range and cap violations reject verification; a backing-array bound alone cannot establish a relative slice index. Wrong element types, escapes, reborrowing, mutation through shared slices and later nested effects conflicting with earlier shared argument reservations are rejected.

```sh
rable validate examples/shared-slices/forward_alias.rb
rable validate examples/shared-slices/exact_cap.rb
rable verify --json examples/shared-slices/negative/relative_bounds.rb
rable build-object examples/shared-slices/freestanding/entry.rb --entry boot_value -o out/shared-slice.o
```

A replayed false contract or bounds violation can include `r.len` and active cells such as `r[0]` as exact input values. The proof-resource cap and immutable internal pointer/length boundary are limitations of this experimental implementation; no general dynamic external ABI or independently certified linear proof for all such queries is implied.
## Exclusive dynamic-slice helper effects

`&mut [T]` is the mutable counterpart to the checked shared-slice ABI.
A total internal procedure may write `(*r)[i]` relative to the captured
logical extent, forward the same exclusive view to another exact mutable
parameter, and state old/current referent and length effects in its contract.
The caller derives its new active cells only from admitted postconditions;
physical backing cells outside the actual view remain unchanged. The
conservative ownership reservation covers the whole backing owner, so even
disjoint mutable ranges of one owner cannot be passed simultaneously.
Separate shared and mutable owners may be mixed; no mutable-to-shared
coercion or reborrow is implicit.

```sh
rable validate examples/exclusive-slices/page_buffer/main.rb
rable validate examples/exclusive-slices/mixed_widths.rb
rable validate examples/exclusive-slices/boundary_extent.rb
rable verify --json examples/exclusive-slices/negative/false_frame.rb
rable build-object examples/exclusive-slices/page_buffer/main.rb --entry main -o out/page-buffer.o
```

See the [page artifact](exclusive-slice-artifact.md) for the modular
initializer/readback, native boundary observations and explicitly rejected
cases. The same 256-cell backing / 64-cell logical cap applies. Failure
diagnostics distinguish concrete false effects from insufficient frame facts;
unsupported proof queries never reach native emission.

## Local multi-file source projects

All source compilation commands take the entry `.rb` file. Explicit `mod name;`
loads one of `name.rb` or `name/mod.rb` in the parent's logical module directory;
both existing is an error. For example, `foo::bar` under the project root loads
`foo/bar.rb` or `foo/bar/mod.rb`, regardless of how `foo` is represented. Each file
can declare local private or `pub` functions, records and enums; explicit
`use crate::path::symbol as alias;` imports only visible items. Root local names
remain unqualified; child declarations do not supply native or freestanding
root entries by accident.

The loader follows source declaration order, rejects duplicate canonical files
and cycles, and limits the whole project to 8 MiB UTF-8 source, 256 files, 32
module levels, and 128-byte ASCII module identifiers. It checks canonical path
containment including symlinked directories and files. Only regular source files
inside the root entry's parent directory are accepted. This local source discovery
is not a filesystem sandbox or protection against simultaneous hostile filesystem
mutations. There are no package/network imports, arbitrary file paths, wildcard
imports or reexports.

The verifier still checks the entire resolved project, including unused private
non-generic declarations. Proof traces use the compiler's internal, injective
module symbol names; those are not source-coordinate fields. Source, syntax,
module-resolution and MIR diagnostics use each real file with local byte ranges.

## Generic Option/Result library examples

`examples/result-library/stdlib` provides ordinary source modules:

- `option.rb`: `pub enum Option<T> { None, Some(T) }` plus proved generic
  constructors `some` / `none` and `unwrap_or`.
- `result_types.rb`: `pub enum Result<T, E> { Ok(T), Err(E) }` plus proved generic
  `is_ok`.

The generic nominal types have no privileged compiler treatment. Explicit
specializations use `Result::<i8, bool>::Ok(v)`,
`Result::<i8, bool>::Err(e)`, and corresponding match patterns or
`is_variant` / `payload` contract operands. A unit constructor omits the
parentheses, e.g. `Option::<i64>::None`. Generic function bodies may qualify
paths using their scalar type parameters. Explicit aliases imported across
modules resolve to the original nominal declaration.

`arithmetic.rb` checks signed i8 and unsigned u16 addition without overflowing
the native operation; the mathematical postconditions identify precisely when
the result is successful and what error variant means. `lookup.rb` returns the
indexed entry if within the logical borrowed slice and `None` otherwise;
`consumer.rb` uses exhaustive matching and the library contract to safely
translate these results. The main example exercises signed extrema, overflow
and underflow, unsigned maximum, an interior slice, absent index and empty
slice. The wide example exercises a full-width unsigned value and Bool.

```sh
rable validate examples/result-library/main.rb
rable validate examples/result-library/wide.rb
rable build-object examples/result-library/main.rb --entry main -o out/result-library.o
rable verify --json examples/result-library/negative/wrong_guard.rb
```

The Linux observer exposes only a process exit's low 8 bits, while strict
validation compares the full modeled return. No universal generic theorem,
arbitrary aggregate payload layout, complete standard library, or independent
linear certificate for every Result query is implied.

## Owned aggregate Option/Result library

`examples/owned-result-library` composes the ordinary nominal declarations
`Option<T>` and `Result<T,E>` with bounded owned records and fixed
one-dimensional arrays. The type arguments are explicit and preserve exact
nominal identity (including element type and array extent). A payload access
must prove variant definedness before projecting record fields or array
indices; the logical snapshot and private ABI preserve owned copies. All
flattened payload words, including inactive fields and the tag, must fit a
32-word limit. No source-visible raw layout, pointers, nested sums, recursive
layouts, or aggregate generic function parameters are implied.

The example separates allocation selection (`Result<Handle,bool>`) from commit
against the selected generation, preserving the tag and all unmodified cells.
A full/exhausted table returns `Err(true)`. Lookup returns `Option<Slot>` and
the copied `Option<[Slot;CAP]>` snapshot stays independent of later release
and reuse. The consumer proves that stale handles are absent, successful
lookups have the current generation/value, and the original snapshot retains
the original value. A scalar external wrapper alone is exported:

```sh
rable validate examples/owned-result-library/main.rb
rable validate examples/owned-result-library/wide.rb
rable validate examples/owned-result-library/exhausted.rb
rable verify --json examples/owned-result-library/negative/wrong_guard.rb
rable build-scalar-object examples/owned-result-library/main.rb --entry exercise -o out/owned-result.o
bash tests/integration/check-owned-result-library.sh target/debug/rable
```

The independent C harness checks full-width values (including 65576),
out-of-range transport rejection and repeated invocations. The negative
fixtures check wrong nominal specializations/array extent, exact named
record/array field witnesses, inactive payload access and unsupported layout
or reference type arguments. This is ordinary verification and concrete
translation validation, not a universal generic theorem, general allocator,
or independent certificate for all aggregate solver queries.


## Const-generic owned buffer

A nominal record may declare `struct Buffer<T,const N:u64>{data:[T;N],...}`.
Use explicit `Buffer<u16,const CAP>` or `Buffer<u16,const 4>` in
annotations and record constructors. The named argument must be a declared
constant of exact u64 type; equality of evaluated value, not identifier
spelling, determines specialization identity. A runtime variable does not
become a compile-time argument. Capacities 0 through 32 are possible, but the
entire record must fit 32 flattened words (including metadata) and all usual
layout/ABI limits. Up to four combined type and const parameters are
supported. No const generic functions or sum templates, arbitrary expressions
in const argument positions, implicit inference, or universal proofs over
capacities are implied.

The actual multi-module `examples/const-generic-buffer` uses concrete helpers
over the same buffer template for a signed two-cell staging queue, a four-cell
FIFO with preserved logical order and physical frame, and an eight-cell
bounded fill/readback loop. Named aliases and equivalent literals specialize
to exactly the same record; a shadowing runtime binding does not capture a
const argument. The C harness observes the full checked scalar result,
including 65576, and rejects out-of-range transport words.

```sh
rable validate examples/const-generic-buffer/main.rb
rable validate examples/const-generic-buffer/wide.rb
rable validate examples/const-generic-buffer/zero.rb
rable validate examples/const-generic-buffer/shadow.rb
rable verify --json examples/const-generic-buffer/negative/false_frame.rb
bash tests/integration/check-const-generic-buffer.sh target/debug/rable
```

All examples use ordinary verification of concrete typed MIR and concrete
translation validation. The negative fixtures reject mismatched or phantom
capacities, wrong argument kind/type, runtime capacity, unsupported const
function binder, excessive extent or layout width, and refuted bounds/frame
contracts. This is a fixed-capacity owned value library, not a heap allocator
or a public aggregate memory ABI.


## Explicit initializedness arena

`examples/owned-arena` is a concrete owned region resource API with
`Arena<const CAP>` state, typed `Result<Handle,bool>` selection, and
`Option<u16>` read. Allocation picks the first available non-exhausted
generation; reserve verifies identity, range, dead slot and exact next
generation against the current state. Write verifies identity, range,
liveness and generation and sets initializedness. Read additionally checks
initializedness. Release requires live matching generation, clears the value
and flags, and never wraps the generation. Failed mutations return the
original owned state; their postconditions and successful mutation frames
name all relevant fields and every unrelated slot.

The consumer proves and exercises full/empty, double reserve/release, invalid
index, stale generation and distinct explicit identities, plus independent
owned copies. A separate program reaches generation 65535, releases it, and
rejects attempted reuse/wrap. Public record fields and caller-supplied handle
values remain ordinary language values; this API does not provide opacity,
global unique identities, shared mutable regions or general use-after-free
protection. The checked scalar external wrapper transports no raw pointers or
aggregate layout.

```sh
rable validate examples/owned-arena/main.rb
rable validate examples/owned-arena/wide.rb
rable validate examples/owned-arena/generation_limit.rb
rable verify --json examples/owned-arena/invalid_uninitialized_claim.rb
rable verify --json examples/owned-arena/invalid_uninitialized_read.rb
rable build-scalar-object examples/owned-arena/main.rb --entry exercise -o out/arena.o
bash tests/integration/check-owned-arena.sh target/debug/rable
```

Counterexamples to false API claims include `a.slots[0].initialized=false`,
`h.arena_id=4` against identity 3, and a stale generation 1 against generation
2; other negatives cover bounds, accidental initializedness frame changes
and generation overflow. A direct uninitialized payload read may be
inconclusive when the verifier cannot independently replay a failure
through an abstract call; it is still rejected, with no executable emitted.
The separate false-variant claim yields a concrete witness. This distinction
keeps ordinary verification and concrete translation validation honest.

## Checked ranges and bounded byte-buffer codec

Source loops use `for i:u64 in start..end invariant { P } { ... }`.
Both endpoints are evaluated once in source order before binding the immutable
induction variable. The compiler constructs a finite half-open CFG loop with
generated bounds invariants and ranking measure `end-i`. Equal endpoints
still enter the invariant proof cutpoint but execute no body; reversed
endpoints skip that cutpoint and the body. User invariants remain inductive
obligations. Bounds, arithmetic, postconditions and definedness are verified
as usual; no iteration sampling or hidden unchecked arithmetic is used.

`examples/range-buffer-codec` consumes and produces a fixed seven-octet
storage record: version 1, payload length 3, a big-endian u16 reading, flags
0..7, and a little-endian sum of preceding five bytes. The exact prefix
invariants prove the checksum and its 1275 upper bound. This additive
checksum detects some ordinary format errors, not malicious tampering. The
decoder checks logical slice length before any indexing, then exact version,
length, flags and checksum, returning an ordinary typed
`Result<Reading,bool>`. Its contract means acceptance if and only if all
conditions hold. Encoding specifies the exact recombined reading, flags and
checksum, and the composed range-copy into a nine-byte envelope preserves
all bytes outside the selected segment. The consumer proves that encoding,
copying into the interior and decoding returns exactly the original reading
and flags.

```sh
rable validate examples/range-buffer-codec/main.rb
rable validate examples/range-buffer-codec/extrema.rb
rable validate examples/range-buffer-codec/roundtrip_exact.rb
rable validate examples/range-buffer-codec/frame_edges.rb
rable verify --json examples/range-buffer-codec/invalid_checksum_claim.rb
rable build-scalar-object examples/range-buffer-codec/main.rb --entry exercise -o out/codec.o
bash tests/integration/check-range-buffer-codec.sh target/debug/rable
```

The concrete C harness independently calculates the seven bytes, packs them
into a u64 for observation, compares 72 valid reading/flag combinations and
checks application-level invalid flags, invalid transport words and repeated
calls. The codec's byte array or owned result are not an external ABI.
Negative source fixtures assert impossible checksum/truncation acceptance,
incorrect parsed value or surrounding frame, unsafe index, false invariant
on an equal range, non-integer induction type and mutation of the range binder.
Ordinary source verification and concrete translation validation do not
imply universal native equivalence or independent linear certificates for
all codec queries.


## Bounded in-memory record journal

The composed project reuses `examples/range-buffer-codec/format.rb` and
`codec.rb` with `journal_state.rb`, `journal.rb` and
`journal_consumer.rb`. The two-slot journal stores decoded readings in an
owned private record (11 flattened words), never arbitrary addresses.
`append` proves separate exact format validity and capacity availability
flags, and accepts precisely their conjunction. Format validation is the
existing slice decoder; selection uses a checked half-open range with
unlabeled `continue;` for each live or generation-exhausted slot and
`break;` at the first eligible slot. The inductive prefix invariant proves
every skipped slot unavailable. Break exits the nearest active loop;
continue goes to that loop's normal continuation (its checked induction
increment for a range). Both paths are checked in typed MIR.

Append preserves the caller-provided identity and every unrelated slot,
selects the exact first available index and next nonwrapping generation,
and stores the decoded value/flags with explicit live/initialized state.
Read returns a typed result only for matching identity, index, generation,
liveness, initializedness and valid flags. Invalidation clears the flags
and record, preserving generation and unrelated slots. Failed operations
preserve the state. The concrete consumer observes full and empty states,
malformed data with capacity still available, cross-journal rejection,
stale read and duplicate invalidate, reuse and old snapshot independence.
The additional exhaustion program skips a generation-max slot before
selecting the last eligible slot, releases generation 65535, denies reuse,
and rejects uninitialized or malformed public slot records.

```sh
rable validate examples/range-buffer-codec/journal_main.rb
rable validate examples/range-buffer-codec/journal_wide.rb
rable validate examples/range-buffer-codec/journal_generation_limit.rb
rable verify --json examples/range-buffer-codec/journal_invalid_first_fit.rb
rable build-scalar-object examples/range-buffer-codec/journal_main.rb --entry exercise -o out/journal.o
bash tests/integration/check-bounded-record-journal.sh target/debug/rable
```

The independent C harness checks 72 valid full-width scalar observations,
invalid application flags, noncanonical transport words and repeated calls.
Eight negative examples refute claims about first-fit selection, checksum,
full/exhausted acceptance, unrelated record frame, uninitialized/stale
reads, and foreign identity. No aggregate C memory interface is exposed.
This is a bounded in-memory collection with invalidation/reuse, not
append-only file persistence or crash consistency; identities are explicit
caller values, handles are not opaque capabilities, copies can diverge, and
there is no global uniqueness, heap allocator, raw pointer or general
lifetime guarantee. Ordinary proof and concrete model/native validation
remain distinct from universal codegen correctness.


## Experimental resource proof-only checker

`rable verify-resource FILE.rb [--json]` checks the standalone compositional byte-owner profile independently of the executable compiler. Success proves the abstract ordinary resource contracts; it does not authorize an ELF, `run`, or ordinary `build`. JSON reports `proof_verified` separately from `admitted` and `execution_supported`, with the latter two false. Unsupported obligations and unvalidated countermodels remain `unknown`. See [record-builder acceptance](resource-record-builder-acceptance.md). A successful proof-only report is not admission to the separate explicit resource build below.

## Explicit bounded native ownership builds

```sh
mkdir -p out
rable build examples/closed-resource/fresh-reader.rb --profile resource -o out/fresh-reader
rable build examples/closed-typed-sequence/signed-scalar.rb --profile typed-sequence -o out/signed-scalar
```

Choose exactly one explicit profile and an unused explicit output path. `resource`
accepts the narrower closed compositional byte-owner graph; `typed-sequence`
accepts the narrower one-frame initialized Copy-scalar/flat-record profile.
Each checks the exact source proof, bounded plan and every complete modeled
allocation schedule before same-filesystem no-clobber publication.
The `resource` build does not execute its generated program and labels its
all-available result as modeled; fixed native regressions remain separate.
The original typed-sequence route still observes one controlled ordinary
process on the exact original ELF. The build returns
CLI 0 on publication; source `u8` returns (including 255) are process statuses,
not CLI failures. Unknown, unsupported shape, invalid model, failed process or
publication errors reject without backend fallback. Ordinary default `build`,
`run`, `validate`, File and I/O profiles are unchanged. The typed-sequence controlled process
observes exit and descriptors rather than a physical allocator trace; neither
profile is an adversarial sandbox. See the [resource limits](bounded-resource-build-profile.md)
and [typed-sequence limits](bounded-typed-sequence-build-profile.md).

## Explicit bounded read-only file-prefix build

```sh
mkdir -p out
rable build examples/closed-file-prefix/main.rb --profile file-prefix -o out/prefix
```

The standalone verified source has one fixed read-only acquisition of
relative `input.txt` with literal N in 0..16, an ordinary total pure
`analyze(lo:u64, hi:u64, used:u64)->u8`, and the exact typed main match.
Only after successful EOF, close and owner cleanup can the actual packed
Copy bytes reach the helper. Application returns are 0..127; transport
errors 2..7 are tagged as 130..135. No caller-supplied runtime path,
ordinary fallback or generic native File API is admitted.

The explicit build requires an unused `-o OUTPUT`, rechecks the whole
source proof, and checks finite representative decoded histories and
negative controls. It executes the exact candidate only against its own
private generated scratch files before no-clobber publication; it does not
open your working-directory `input.txt` at build time. Running the output
uses its fixed relative path in a trusted working directory. Finite tests
are not host isolation or physical resource-trace evidence. See [the
profile and budget limits](file-prefix-driver-design.md).
## Experimental initialized-value sequence checker

`rable verify-sequence FILE.rb [--json]` is an explicit proof-only entry point for the
closed, acyclic, one-frame owned sequence source profile. It parses and typechecks
the actual standalone source, resolves concrete scalar and bounded record/array
element types, checks exact initialized prefixes, and enumerates every modeled
ordinary reserve outcome. Its return relation is the declared finite set of
complete typed literals; it is not inferred from observed execution.

The profile currently accepts a single closed annotated main with explicit
Alloc effect, concrete initialized `Vec<T>` element types, direct sequence
operations, branches, owner moves, immediate typed conditional-result matches,
and explicit cleanup. It requires a literal
return relation (or literal true for unit). The capacity bound is in elements,
with a separate logical cell cost derived from the exact element shape. See
[the source design](owned-sequence-source-design.md) for precise restrictions.

Two mutating operations return an immediate conditional copy result:

~~~rb
match vec_try_replace(&mut values, 0, replacement) {
    Option::<Sample<u16>>::Some(previous) => { /* use the old value */ },
    Option::<Sample<u16>>::None => { /* no payload */ },
}
~~~

Here `values` must be a live mutable `Vec<Sample<u16>>`; `replacement`
is a complete literal or known copy local of that exact element type.
`vec_try_replace` returns the old complete element and overwrites just that
initialized index. It returns None, without any change, if the index is
outside the initialized prefix (including spare capacity). Use the same
two-arm syntax with `match vec_try_pop(&mut values)` to return and remove
the last initialized element, or None if empty. Both preserve capacity and
owner identity, consume no reserve response, and bind a fresh immutable
copy only in Some's lexical scope. Some and None arms may appear in either
order, but both must be present once with exactly the owning element type.
Option here is only the immediate match marker: no stored wrapper, general
sum declaration, deferred payload, returned Option, implicit allocation or
default value on failure. See the [conditional outcome design](owned-sequence-pop-replace-design.md).

Direct `local.field` is supported on initialized copy records, including
concrete generic record elements read from a Vec or obtained as a Some
payload. For example, after a successful reservation and push:

~~~rb
let item:Sample<i16> = vec_at(&values,0);
vec_drop(values);
return item.reading;
~~~

The record is a complete independent copy. Its direct field may be used in a
matching typed assignment, return, ordinary supported primitive operand or
bool guard. Under `verify-sequence-module`, a direct field can also be a
copy argument, such as `echo(previous.reading)`. A nested field requires
an intermediate explicitly typed local. Chained projections, field
assignment, array indexing, temporary bases like
`vec_at(&values,0).reading`, and field expressions in ghost contracts
remain unsupported. The exact nominal type and initialized value are checked;
a projection creates no extra owner or allocation response.

A valid proof exits 0. A source/structural error, a modeled counterexample
(return outside the allowed relation or access beyond initialized length), or
an inconclusive proof exits 1; CLI usage errors exit 2. A capacity request
outside the checked profile or exhausted proof work is `unknown`, not modeled
allocation denial. Error output does not invent a concrete allocation schedule.

With `--json`, the schema version is 1 and profile
`closed-initialized-sequence-proof-only`. `status` distinguishes
`verified`, `refuted`, `unknown`, and `error`. Both `admitted` and
`execution_supported` are always false, and `proof_verified` is true only
for a completed proof. On success the report includes the number of complete
modeled normal paths, distinct observed returns, charged proof work, and
structural peak owners and logical cells; these statistics are null on failure.
Source failures retain the ordinary diagnostic spans.

The command does not create an executable, call a native allocator or change
the behavior of ordinary verification, build, run, validation or portable
proof commands. No automatic fallback exists between this abstract sequence
profile and the existing executable byte-buffer or ordinary pure MIR profiles.
A source program accepted here is not thereby admitted for execution.

## Experimental sequence module checker

`rable verify-sequence-module FILE.rb [--json]` is a separate, opt-in proof-only
checker for a standalone closed sequence module with direct verified helper
calls, initialized copy arguments/results, explicitly transferred `Vec<T>`
owners, and direct call-scoped whole-owner loans. The module uses one coherent
nominal type catalog and the same bounded
initialized-value sequence operations as `verify-sequence`. A by-value owner
parameter consumes the caller's binding; an owner result installs one fresh
or transferred descriptor at a new caller binding. Untaken caller owners are
suspended and framed, never copied, and all other owners must be explicitly
retired. Main still returns only unit or a copy value. A helper may receive
`&Vec<T>` or `&mut Vec<T>` from a distinct initialized caller owner with
exact nominal element type; the latter also requires a mutable owner binding.
The direct `&owner` / `&mut owner` loan lasts for that synchronous call only.
Shared formals may use `vec_len` and `vec_at` directly; exclusive formals
may additionally reserve and push. A normal return restores the original
owner at the lender binding, with the exact identity, unchanged shared
capacity and initialized values, or the exclusive loan's actual capacity and
prefix after its permitted updates. The original owner is inaccessible while
lent, and distinct caller peers remain framed. Repeated owner actuals (even
two shared loans of the same owner), loan forwarding/reborrowing, escaping
or returning a loan, dropping/moving a borrowed formal, and pop/replace on
a loan are rejected. There are no stored outcome wrappers, recursive calls
or CFG loops. Unit helpers and copy-only helpers with no Alloc effect are
supported when their declared effect set is exact. This is a restricted
closed-call model, not general lifetime inference or a native borrowed-owner
ABI.

For every modeled ordinary path from parameterless main, the checker replays
the actual reachable helper bodies with the captured argument values and checks
their return relations on every encountered return. A copy helper's single
ensures is a finite disjunction of exact complete literal results or equalities
with immutable copy parameters (unit requires literal true). An owner result
requires two ensures: one exact identity clause (`proof_fresh_owner(result)`
or `proof_same_owner(result,old(param))`) and a finite disjunction of complete
capacity and initialized-prefix equalities over captured entry values. No
ownership snapshot permits an actual second owner. Main still has its explicit
finite literal relation. A false helper contract rejects even when
main has a correct return. This is not a universal proof of any helper for
arbitrary inputs: *all declarations* receive static checks, while dynamically
uncalled declarations receive no body/contract proof.

Exit codes match `verify-sequence`: 0 complete proof, 1 error/refutation/unknown,
2 usage error. Capacity outside the modeled profile and exhausted shared
work/path budgets remain unknown. No allocation failure is inferred from
proof exhaustion. JSON uses schema 1 and proof scope
`closed-main-reachable-calls`. The profile remains
`closed-copy-call-sequence-proof-only` for typed modules without owner-bearing
signatures; typed owner-taking/returning modules are reported as
`closed-owner-transfer-sequence-proof-only`. Modules containing whole-owner
loan formals use `closed-whole-owner-loan-sequence-proof-only`. Front-end
errors have no typed module and keep the original command-family label. The
fields `admitted` and
`execution_supported` are always false. Only a complete proof sets
`proof_verified` true. Successful reports distinguish complete main paths,
distinct main returns, static declaration count, reached function count,
and the names of declarations not dynamically proved. Structural peaks and
global proof work are also reported; `modeled_owner_call_events` and
`modeled_owner_return_events` count owner-bearing calls and owner-valued returns
summed over the complete modeled paths, not distinct static sites or real
allocations. Complete-proof statistics are null on failure. Modeled rejection
diagnostics include the failing function, activation, block and operation where
available. A failed owner-bearing return relation has a structured
`modeled_owner_return` with caller sites, ordered captured copy/take/share/mut
arguments, and actual unit/copy/owner result; owner snapshots expose logical
identity,
shape, capacity and the entire initialized prefix. Integer element values
are typed decimal strings to preserve exact full-width values in JSON.
These are abstract proof observations, not a complete reserve-response
counterexample schedule.

For a false return relation the diagnostic also identifies the original
source declaration and its exact `ensures` expressions, names the captured
parameters and the actual modeled call chain, and displays the actual
complete result with record field names and initialized owner contents.
The JSON finding contains `source_declaration` (file, byte span, line and
column, original parameter names and clause text), `call_chain`, and the
separate `proof_detail` with the exact typed proof error. The source span
locates the declaration or clause, not the precise dynamic return instruction;
the MIR site remains available separately. No source location is fabricated
if the diagnostic cannot be associated with an original declaration.

Neither proof-only command changes ordinary verification, build, run or other
execution routes. See the [copy-helper design](owned-sequence-copy-helpers-design.md)
and [owner-transfer design and complete source example](owned-sequence-owner-transfer-design.md),
plus the [whole-owner loan example and scope](owned-sequence-whole-owner-loans.md).

## Bounded line report executable

`rable build-line-report FILE.rb -o OUTPUT` uses the ordinary checked
line-output record (two packed u64 words, u64 extent, u8 status) and its
private compiler-generated field/ABI proof. It admits only a single
LF-framed bounded stdin read and the proved output prefix of at most
16 bytes on stdout. Source status must be below 255; 255 represents an
unsuccessful completed write. The pure `verify-line-output` and
`interpret-line-output` commands remain proof/reference-only and do not
reserve 255. Ordinary build, compact line and byte profiles are unchanged.
Linux x86-64 only; the fixed finite validation runs before atomic
no-clobber publication of an executable. See
[examples, validation scope and limits](bounded-line-output.md#bounded-report-executable).

## Bounded stream report executable

`rable build-stream-report FILE.rb -o OUTPUT` builds the separately checked
closed Copy-state stream profile on Linux x86-64. The fixed loop handles
at most 32 line attempts, 16 input/output bytes per line, and only commits
source state after its complete proposed output. Process exit 0..6 describes
the loop stop reason, not the source u8 status; source status 255 remains
valid data. The build performs finite model/native correspondence checks
before atomic no-clobber publication, and does not admit arbitrary effects.
See [shape, stop codes, examples and validation limits](bounded-stream-transition-cli.md#bounded-stream-report-executable).

## Bounded heap-map build (explicit model-only profile)

```sh
rable build compiler/rable-codegen/tests/fixtures/public_heap_map_collision.rb --profile heap-map -o out-map
```

The standalone verified main has no parameters, returns u64 with an explicit
finite exit-domain contract, and declares only Alloc. This first native
associative owner admits exactly `HashMap<u64,u64>` with literal operations,
direct call-scoped owner borrows and explicit move/drop. Capacities exactly
0/2/4/8/16/32/64/128/256, minimum runtime tier selected deterministically from the
largest stored literal reserve site, at most two live owners, at most three positive reserve sites and
64 operations. See [the precise staged source model](heap-map-private-profile.md)
for intrinsic results and supported source shape.

The compiler binds the original source bytes and proof to a single retained
ELF, compares independent typed source, table/ownership byte and decoded
machine observations for every full and shorter allocation history. It
rejects malformed, unsupported or inconclusive graphs without fallback and
never executes generated code during compilation. The retained image is
published without clobbering an existing output, including dangling links.
The report gives selected maximum table slots, full and shorter
complete/incomplete counts, modeled normal
exit and modeled exit codes. This is not arbitrary generic HashMap, borrowed
iteration, proof of Linux behavior or a general allocator interface.
