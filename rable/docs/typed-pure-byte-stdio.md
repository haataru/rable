# Typed pure byte calls in scalar stdio (proof only)

The [standalone example](../examples/pure-byte-stdio/main.rb) makes an
actual typed source call to an ordinary verified helper on the byte
obtained from stdin. Unlike the independently written
[observation fixture](../examples/ascii-byte-observation/main.rb), the
source main does not reproduce the byte transformation.

```sh
target/debug/rable verify-byte-stdio examples/pure-byte-stdio/main.rb --json
```

This command checks the source-level composition, not an executable.
A successful report has `proof_verified: true`, `admitted: false`,
`execution_supported: false` and 514 distinct modeled normal observations.
The existing verify, build, run, validate and object-emission routes
do not admit the combined IR; no fallback or generated object is
used. Runtime helper call emission and module imports remain separate
work.

## Checked source and typed plan

Exactly two standalone functions are required: an ordinary,
nongeneric, explicitly verified total pure `u8 -> u8` helper, and a
parameterless verified `main() -> u8 effects [Io]`. The helper's
parameter is immutable, and its preconditions must be missing or
literal true. The main has exactly one direct call binding
`let mapped:u8 = helper(byte);` with no mutability or nonlocal
argument. The effect plan must have one read, one typed pure call and
one write site; its argument is the actual read local, and the write
uses the actual call destination. Only bounded acyclic scalar stdio
operations are supported. Owners, other operations/effects, extra
declarations, loops, generic calls and ordinary module imports are
outside this profile.

The source is read once as a bounded standalone file (no module
discovery). Lowering uses two private projections of the same AST:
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
ordinary verified graph. No native emitter consumes it. These are
completed modeled host responses, not evidence that a real host
operation returns, or a theorem about x86/Cranelift refinement.
The next stage must consume this typed call boundary through a
separate verified runtime-call lowering; it must not replace the
helper by a manual transform or claim this proof as native support.

```sh
cargo test --locked -p rable-logic -p rable-cli --test pure_byte_io
```
