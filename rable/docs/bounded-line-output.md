# Bounded line output: proof-only returned value

The existing bounded input profile can also describe a pure packed output
value. This separate projection does **not** implement stdout, add a
native ABI, or admit any new executable route. The existing compact
`build-line-stdio` profile is unchanged.

A root program specifies an output record with these fields in order;
its nominal name is chosen by source code:

```rable
struct Output { lo:u64, hi:u64, used:u64, status:u8 }
```

The root is parameterless, explicitly `#[verified]`, declares only
`effects [Io]`, returns this record and starts with the same exact
`io_read_line16` prefix as the existing scalar profile. It does not claim
host I/O totality, perform another read or use a write operation. The
root contract may refer only to its result and scalar result fields,
not to the initial or subsequently projected local variables.

The compiler canonically resolves the ordinary project and creates a
private pure aggregate-returning continuation. Three immutable private
word arguments are copied into the exact original mutable local
bindings; the kind remains immutable. The generated formal names and
continuation identity are inserted after canonical module resolution
and use a prefix forbidden to source. The pure continuation is total
under the same completed-read domain as the scalar profile (both word
contents arbitrary). The compiler adds an ordinary checked result
postcondition `result.used <= 16`; an out-of-range extent is rejected,
not truncated or assumed. The typed status is a u8. Every lowered
ordinary function must pass its contracts, and the checked record shape
and private entry identity bind the interpretation to the exact graph.

The output words hold a little-endian 16-byte mathematical value;
only its proved extent `used` is the proposed output prefix. Generic
output may have extent zero; the compiler does not assume printable
text, a terminal LF, or zero padding beyond the proposed extent. The
actual measurement library proves those stronger properties for its
report. In the [example](../library/temperature_line_output_example.rb),
the source calls the existing `measurement_line_code` and
`present_line_code` functions and returns their exact packed words,
report extent and compact status. There is no formatter or status
switch duplicated in the compiler.

```sh
rable verify-line-output library/temperature_line_output_example.rb
rable interpret-line-output library/temperature_line_output_example.rb 3931203932:eof
```

For input bytes `91 92` followed by EOF, this produces a JSON
reference observation containing status 2, output extent 8, and
`output_hex:"61626f766520300a"` (the bytes `above 0\n`). Its output
words and complete input framing remain present as exact decimal JSON
integers. This is diagnostic data returned by the compiler, not a
program writing to stdout. The same bounded supplied-case syntax and
limits as `interpret-line-stdio` apply. Missing terminal replies,
refuted or unknown obligations, reference traps and fuel exhaustion
are rejected without a partial success report.

The verifier discards its ordinary admission token after checking
the immutable plan. Ordinary build, the existing byte and compact-line
build commands, and all freestanding object commands are unchanged
and do not admit this new effect profile. No aggregate foreign ABI
or pointer is exposed. To connect actual output later would require
an additional bound proof/ABI and independently modeled completed
output observations, including failures, before native correspondence
could be considered.

The independently generated 1863-case measurement oracle checks
framing, exact packed output words, proposed output extent, compact
status and every emitted-prefix byte:

```sh
python3 rable/tests/integration/check-line-output-reference.py /path/to/rable
```

This is exact finite reference interpretation of a mathematically
checked ordinary continuation, not actual host output or a machine-code
equivalence theorem.

## Pure scalar field projection

The optional reference command `interpret-line-output-fields` first
checks the same aggregate continuation, then generates and verifies a
private pure scalar selector in the exact unchanged ordinary graph.
The selectors 0, 1, 2 and 3 mean `lo`, `hi`, `used` and `status`.
Its preconditions are the exact original completed-read domain and
`selector <= 3`; invalid tuples are outside the function's domain,
not assigned a reserved data value. Each call invokes the actual checked
aggregate continuation once, then returns the requested typed field.
Status is widened losslessly from u8. Ordinary verification also checks
the selector-specific result bounds (extent <=16, status <=255).
No source-defined formatter or field value is duplicated.

For each complete supplied reply sequence, this command independently
executes the original aggregate and all four selector evaluations with
the same input tuple; any disagreement, trap or exhausted fuel fails
without a partial report. Its distinct JSON profile identifies this
comparison. The fixed, compiler-generated transformation and typed
ordinary call establish field identity in the mathematical model;
the finite reference comparisons additionally check the implementation.

    rable interpret-line-output-fields library/temperature_line_output_example.rb 3931203932:eof
    python3 rable/tests/integration/check-line-output-reference.py /path/to/rable --fields

This is a proof-only preparation step. It does not expose a scalar
foreign ABI, emit an object, execute any native code, or perform a program
stdout operation. An eventual native interface would need a separate
domain/transport proof and artifact correspondence.

### Pure scalar transport preparation

The compiler's internal `prepare_line_output_abi` routine accepts
only an existing checked field projection. It preserves the exact
aggregate and selector MIR and appends a single fixed pure scalar
entry. The existing scalar object signature gate is unchanged:
the six full-width transport words contain `lo, hi, used, kind,
selector, inspect_domain`, and the two return words remain
`(status, value)`. Kind and selector must be canonical u8 words,
and inspection mode must be a canonical Boolean word.

The original complete input domain and the selector bound determine
validity. Inspection mode returns `(0, 1)` when the domain holds
and `(0, 0)` otherwise; it never invokes the continuation. Invalid
canonical transport returns `(1, 0)` through the existing scalar
wrapper. A valid value query returns `(0, actual selected field)`
without narrowing; an out-of-domain value query returns a fallback
zero that is **not** an indication of validity. In particular, zero
and every other u64 word remain legitimate field values. Ordinary
verification rechecks the full generated graph and proves the
inspection relation, exact call precondition and conditional extent
and status bounds. The bound proof is checked against the exact
immutable transformed graph before ordinary scalar object emission.

A private Linux x86-64 integration test uses the real imported
measurement source, the existing ordinary scalar object compiler,
and one constant-data host fixture. All 1863 independent oracle input
tuples are compared with the four full-width fields and validity
queries on the same generated object. No C code computes the report
or parses measurements; it only compares returned test values. The
test also checks the invalid domain and noncanonical-word partitions.
All 13 output classes are compared with ordinary ABI interpretation.
These are finite native checks, not a universal machine-code theorem.

There is no new compiler command or public line-output executable
route. The existing pure reference commands remain unchanged.
This pure object test does not perform input or output for a Rable
program; connecting any actual line output still requires separate
completed-output semantics and native correspondence.

### Distinct prospective write-failure status

The additional pure `prove_line_report_status` gate reserves 255 only
for a future report-write profile. It does not change the generic
line-output proof or scalar object verification: in those profiles,
every u8 (including 255) remains valid data. For the prospective
report profile the compiler independently strengthens the exact
aggregate result contract with `result.status != 255`. It also
checks the propagated nonfailure result for the status selector and
for the existing scalar ABI's valid value-query branch. Inspection,
invalid transport and invalid-domain responses retain their existing
semantics. The complete strengthened ordinary graph must pass; a
false or inconclusive result does not confer this additional proof.
The original pure code, domain, and graph identity remain unchanged
and the additional ordinary proof token is bound to them.

This proves that successful report completion could retain the exact
source status, including zero, while a future incomplete write could
have a separate status 255. It does not perform, model or admit an
actual write, choose a host status by sampling, or add an executable
route. The actual imported temperature analyzer proves this property
over its complete symbolic completed-read domain.

### Private report candidate regression

The test-only report candidate uses the exact verified aggregate and
scalar field adapter, the existing bounded line read framing and the
existing fixed one-byte stdout runtime. It reads at most 17 completed
responses, inspects then evaluates each of the four fields (eight
fixed calls), and uses at most sixteen acyclic write stages. It writes
only the active prefix, in order, and stops at the first unsuccessful
write. Successful completion retains the source status; a completed
zero-progress or error response uses the separately proved reserved
status 255.

The candidate is created only in a private temporary directory. Before
any actual process is started, the exact generated ELF is independently
decoded and compared with the pure source reference, bounded abstract
write model and the independent literal measurement oracle. All 1863
complete measurement cases, 252 failure-offset cases and 126 exhausted
write schedules are checked. Exhausted schedules are inconclusive,
never modeled as a fabricated exit. The separate generic abstract
extent fixtures do not claim machine execution of the analyzer.

After this entire gate succeeds, 1838 physically controllable input
cases and thirteen initial stdout errors are compared on the unchanged
Linux x86-64 candidate, including exact stdout bytes, process status,
consumed stdin position and an empty stderr. The initial write-error
fixture uses an ordinary read-only private stdout descriptor. Partial
read errors, failures after a written prefix, zero progress and
incomplete schedules remain model-only. The artifact is checked byte
for byte before and after each controlled case.

This finite regression is not a proof of machine behavior for every
possible line or host response. It neither publishes an executable nor
adds a Rable command, runtime syscall, external pointer or descriptor
capability. Existing public profiles retain their previous scope.
