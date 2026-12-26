# Proved literal computation with native stdout

The compiler now accepts a very narrow composition of an ordinary pure
byte computation and the existing closed byte-I/O profile. The pure call
is **constant-folded after an ordinary proof of its exact literal result**.
There is not an ordinary runtime function call inside the effect CFG.

```sh
cd rable
target/debug/rable verify examples/literal-stdout/main.rb --json
target/debug/rable build examples/literal-stdout/main.rb -o /tmp/literal-stdout
/tmp/literal-stdout
target/debug/rable validate examples/literal-stdout/main.rb
```

The example calls the ordinary verified ASCII transform with literal 97.
After proving that exact call returns 65, the compiler lowers 65 into
the existing verified stdout route. The generated static Linux ELF
writes the byte `A` using the existing byte-I/O runtime, with no C
application adapter. It returns 0 for successful writing and 3 for a
modeled write error. The verification report identifies the folded
helper, literal, result and proof outcome, explicitly marking
`runtime_call:false`. No runtime proof token or helper object is emitted.

## Eligibility

This is intentionally confined to a standalone file with exactly two
functions: the explicitly verified total ordinary non-generic helper
with one immutable u8 parameter and u8 result, and the existing
parameterless non-total verified `main effects [Io]`. The helper
has no effects, no nontrivial preconditions, and no effect-intrinsic
or compiler-reserved name. No modules, imports, additional declarations
or generic method/trait metadata enter this route. The first statement of
main must be an immutable explicitly typed u8 declaration whose initializer
is a direct call to that helper on one in-range integer literal:

```rust
let output:u8 = uppercase_ascii(97);
```

After substitution the closed profile must contain only scalar locals,
scalar assignment/equality and exactly one stdout write operation site.
Other helper calls, dynamic input, stdin, allocation, file operations and
multiple writes remain unsupported in this route. Existing one-main
effect programs keep their previous route.

## Proof and observation boundary

The compiler works from one parsed source snapshot. It first lowers and
verifies the exact isolated ordinary helper. Concrete ordinary MIR
execution at the selected byte supplies a candidate under a finite fuel
budget; execution alone does not establish a proof. A fresh ordinary
parameterless caller is then appended to the exact admitted helper graph:
it invokes that helper on the same literal and requires equality of its
returned value with the candidate. The existing ordinary verifier
rechecks the complete graph, and both selected proof findings must be
proved. Any refutation, inconclusive proof, invalid shape, trap or
evaluation fuel exhaustion blocks the optimization and cannot emit an
executable.

Only then is that exact original initializer replaced by the proven
byte, retaining its source span, and the now-unused helper declaration
removed from the transformed main. The unchanged closed-effect lowering,
verification, independent reference check and native backend consume
that transformed program. The ordinary and closed-effect proof stages
are distinct: passing the literal proof is not admission of main.
No previously established proof for one candidate is reused on another
source or literal, and no externally supplied result table or executable
helper object is trusted.

The ordinary proof establishes the value substitution. The existing
closed byte-I/O checker establishes the modeled ordinary return and
write relation of the transformed program. The validation command
independently checks the decoded ELF policies and controlled real
exit/output observations. This does not establish equivalence for
arbitrary host behavior, signals, scheduling or termination of a blocking
write.

```sh
cargo test --locked -p rable-cli --test literal_stdout
```

These tests verify output and report identity, exact proof refutation,
inconclusive literal proof and unsupported inputs with no artifact,
and the existing independent stdout validation. Runtime pure calls from
effectful code, real-input-dependent computation and the standalone
measurement line application remain open gates; see
[the staged design](finite-byte-io-design.md).
