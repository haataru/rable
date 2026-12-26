# Typed pure byte calls in scalar stdio

The [library client](../library/uppercase_stdio_example.rb) makes an
actual typed source call to the existing ordinary verified
[ASCII case helper](../library/ascii_case.rb) on the byte obtained
from stdin. It imports the helper by ordinary module syntax:
`mod ascii_case; use crate::ascii_case::uppercase_ascii as normalize;`
and calls `normalize(byte)`. Unlike the independently written
[observation fixture](../examples/ascii-byte-observation/main.rb), the
source main does not reproduce the byte transformation. The original
[two-function example](../examples/pure-byte-stdio/main.rb) also works.

```sh
target/debug/rable verify-byte-stdio library/uppercase_stdio_example.rb --json
```

This command checks the source-level composition, not an executable.
A successful report has `proof_verified: true`, `admitted: false`,
`execution_supported: false` and 514 distinct modeled normal observations.
Those fields describe the proof-only invocation; they do not pass the
separate native gate. The existing verify, build, run, validate and
object-emission routes do not admit the combined IR. On Linux x86-64,
the explicit build command below checks one compiler-produced ELF
before publishing it.

## Checked source and typed plan

A parameterless verified root `main() -> u8 effects [Io]` must call
one ordinary, nongeneric, explicitly verified total pure
`u8 -> u8` helper. Its parameter is immutable and its preconditions
must be missing or literal true. Further ordinary verified total
nongeneric functions, including private dependencies of an imported
helper, may be declared in the local module tree, and the complete
ordinary graph must pass verification. The main has exactly one direct
call binding `let mapped:u8 = helper(byte);` with no mutability or
nonlocal argument. The effect plan must have one read, one typed pure
call and one write site; its argument is the actual read local, and
the write uses the actual call destination. Only bounded acyclic
scalar stdio operations are supported. Owners, other effects,
generic/nominal/constant/method declarations, and loops remain outside
this staged profile.

The existing bounded canonical project loader reads the root and its
explicitly declared regular local module files once, rejecting source
paths escaping the project root and duplicate or undeclared modules.
The dedicated resolution mode shares the ordinary module catalog,
visibility and alias checks and canonical rewriting. Only root
main's body may resolve the two existing exact byte-I/O intrinsic
names; ordinary functions and contracts retain ordinary resolution.
Reserved source-name or alias conflicts reject before canonical
rewriting. The selected call's canonical identity is bound to the
actual ordinary graph's function index; the private scalar ABI checks
are rechecked on that index, not bypassed by accepting a mangled name
as a public entry. The existing public ordinary resolver and
freestanding source-name gate are unchanged.

Lowering uses two private projections of the same resolved AST:
replace only the selected call by its original direct argument, or
by a u8 literal probe. Existing scalar source lowering checks both
projections and their exact return contract. The lowering requires
identical locals, entry, blocks, exits, and contracts except for
exactly one typed assignment to the same destination. It converts
that site to a distinct typed `Op::Call { dest, input, helper }`;
the exact ordinary MIR graph and helper index are retained in the
same private plan. Neither projection escapes as an executable
graph. This avoids source-name guessing or user-supplied tables.

## Proof and reference

The ordinary verifier must prove the helper graph and
`check_finite_byte_image` must establish the exact result for all
256 inputs, using bounded ordinary evaluation and modular proof.
No caller-supplied image can be substituted.

The proof-side finite traversal interprets the typed plan, applying
the proved image only at the actual call site. It checks every
completed read/write schedule:

- The call occurs only for a successful read, and its argument
  equals that observed byte. It must precede the write.
- The write must attempt that exact mapped byte, with either accepted
  or failed outcome. Return 0 means accepted; return 3 means the
  failed attempt.
- EOF and read failure return 1 and 2, respectively, and perform
  neither call nor write.
- All normal returns must also satisfy the source-declared return set.

The independent reference interpreter runs the actual typed graph
and calls the ordinary MIR evaluator on the concrete argument,
without consuming the proof image. It compares all 516 schedules
(two possible write outcomes for each of 258 read outcomes),
including both hypothetical write statuses on EOF/read failure.
Those nondata cases coincide, yielding 514 distinct correlated
observations. The helper evaluator has a 100,000-fuel budget per
execution; each scalar plan traversal permits at most 4,352
operations/terminators, consistent with the admitted plan's static
4,096-operation and 256-block caps. Budget exhaustion or a reference
disagreement is inconclusive, never acceptance.

The immutable proof-only token binds the exact typed plan and its
ordinary verified graph. Only the dedicated native route described
below consumes it; the token alone does not grant executable admission.

## Dedicated native build (Linux x86-64)

```sh
target/debug/rable build-byte-stdio library/uppercase_stdio_example.rb -o /tmp/rable-byte
printf a | /tmp/rable-byte
printf z | /tmp/rable-byte
```

This produces one reusable static ELF. The typed call compiles into
a real runtime call to the compiler-produced ordinary helper object,
not a constant result, manually reproduced transform, or generated
lookup table. Its compiler-private scalar ABI accepts one canonical
64-bit word and returns the status and result as two words. The caller
checks status zero and the exact u8 range before using the actual
returned value. It uses only the existing standard byte read/write
support object and existing Linux start stub. The caller, pure helper,
and runtime have fixed checked symbol sets; the caller must contain
exactly one helper relocation. Neither a user-selected symbol nor a
supplied object or executable can enter this construction.

The build first proves the exact source plan and ordinary graph. It
then links the candidate in a temporary directory, derives the fixed
helper entry from that ELF, and independently decodes all 516 supplied
read/write schedules without enabling allocation or additional I/O.
The model resolves the linked helper symbol from the candidate itself
and observes exactly one actual call after each successful read,
before the write, with the original input byte in the scalar argument
word. EOF/error must enter the helper zero times. All 512 data-case
calls and all 514 distinct correlated observations must agree with the
complete proof/reference relation. The decoder's existing 256 KiB
stack bound and instruction limits stay unchanged. The caller has a
64 KiB frame cap, and ordinary helper compilation retains its call-chain
resource checks.

Only then does the builder execute those same 516 controlled native
cases, on that unchanged candidate, with private input/output fixtures
including the existing ordinary read/write denial responses. The full
decoded return argument and attempted/delivered byte are checked against
the source proof; real process exit and delivered byte are independently
checked against decoded observations. It verifies the candidate bytes
before each case and again before atomic no-clobber publication of that
same file. Candidate reads are bounded by the existing 16 MiB ELF
validation limit. The private temporary directory and byte checks
provide the normal local build binding; they are not a sandbox against
another hostile process running under the same account. Any incomplete
proof, unsupported instruction, model/actual
mismatch, trap, timeout, invalid artifact binding, or existing output
refuses publication. Ordinary build routes remain unchanged.

This is finite model and controlled native evidence for completed
one-byte operations, not a theorem about general machine-code refinement,
general system I/O, arbitrary host states or host liveness. The
ordinary compiler, Cranelift, fixed runtime, static link and source-level
semantics remain trusted; the exact candidate is crosschecked on the
existing supported domain. No owner, allocation, file, network,
arbitrary effectful call, stream loop or Unicode case conversion is
added. The dedicated command validates only its internally generated
artifact and never runs a user-supplied executable.

```sh
cargo test --locked -p rable-logic -p rable-cli --test pure_byte_io
cargo test --locked -p rable-logic --test modular_pure_byte_io
cargo test --locked -p rable-codegen pure_byte_io::tests
```
