# Working on Rable

Use the narrowest change that establishes the intended property. The project is clean-room: use the specification, local source and independently derived tests; do not import code or proofs from other verifying compilers. Keep the distinction between an executable check, an SMT answer, a replayed certificate and a theorem explicit.

## Where changes belong

- `rable/compiler/` and `rable/examples/`: source semantics, MIR admission and compiler behavior. See the [Rable workflow](skills/rable/SKILL.md).
- `tessera/`: explicit dependent proofs. See the [Tessera workflow](skills/tessera/SKILL.md).
- `x86-model/`: modeled instruction and process behavior. Keep the model independent of native code generation.
- `rable/tests/integration/` and `rable/formal/lean/`: shared integration checks and independent formalizations.

## Review and testing

- Branch by change, not by worker. Keep unrelated refactors out of a behavior change.
- For a verifier change, pair a valid program with a near-miss that must be rejected. Never weaken a contract, change an expected result, or increase a resource limit just to pass a test.
- For an ABI or backend change, compare compiler output with the reference semantics and test the emitted artifact on the target system. Record the platform; do not call a host-only test a native target run.
- Take particular care at proof admission, memory, ABI and cross-component boundaries. Keep parser, proof search, proof checking and code generation responsibilities distinct.
- Respect local disk budgets before running builds. Use the configured capped workspace and shared serialized build guard when available; never create unbounded target directories or duplicate full-tree build snapshots. On a low-space or I/O error, stop all builds, preserve source changes and report the blocker. Remove only verified regenerable build artifacts, not source or user data.
- Use the pinned tools and checks in [CI](.github/workflows/ci.yml). Report the command, result and any checks not run. Follow the [contribution guide](rable/docs/CONTRIBUTING.md) and [code of conduct](rable/docs/CODE_OF_CONDUCT.md).

Do not represent test counts or lines of code as evidence of proof-system soundness.
