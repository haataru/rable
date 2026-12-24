# Contributing to Rable

Rable is a clean-room research compiler. Aim for simple, specific, idiomatic code that can be inspected and checked by another engineer. The project takes inspiration from the Go language team's emphasis on readable code and small, understandable designs; its Rust implementation follows Rust idioms, not a literal transcription of Go style.

## Design and code style

- Prefer the shortest design that retains the relevant invariants. Introduce a new abstraction when two concrete use cases justify it, not to anticipate speculative functionality.
- Name things after the concepts they represent. State preconditions, invariants, ownership, numeric domains and failure modes at module boundaries. Avoid clever shortcuts and hidden behavior.
- Keep parsing, type checking, proof search, proof checking, code generation and execution-model responsibilities separate. A failed or unsupported proof is not an admitted proof. Do not remove validation to make a test pass.
- Use idiomatic Rust: explicit enums and exhaustive matches, small typed functions, precise errors, no unnecessary cloning, no unnecessary `unsafe`, clear ownership. Any essential unsafe boundary needs a local safety argument and independent tests.
- Run rustfmt. Address Clippy warnings at their cause; suppress a lint only with a specific reason. Do not use blanket allowances to manufacture a green build.
- Comments explain why, invariants, tradeoffs, or tricky behavior rather than repeating the code. Keep proof assumptions, limitations and trusted components explicit. Never claim a theorem proves a larger subsystem than it actually models.
- Add positive and negative regression tests before declaring a feature ready. Test exact boundaries, malformed input, unsupported cases, and independent executable or mathematical evidence when applicable. No generated filler, vendored code counted as project functionality, or line-count padding.

## Git and review

1. Start a narrowly scoped branch from a known integration base. Name branches by the actual feature, fix, test suite or documentation change, never by a worker identity. Use separate Git worktrees for independent concurrent changes where supported. Use isolated Cargo target directories for concurrent worktrees; the final integration has its own build cache so a sibling artifact cannot conceal a stale or broken revision. The integration lead defines shared interfaces before concurrent editing.
2. Commit cohesive changes, including their tests and documentation. Use concise imperative messages describing actual behavior. Do not hide broken tests or unrelated refactors in a change. Avoid meaningless checkpoint spam; preserve reviewable milestones.
3. Reconcile cross-crate dependencies on the integration branch, grouped by the coherent change. Check each branch for scope, interface consistency and test results. Reserve deep independent review for the proof kernel, verifier, memory/ownership model, ABI and code generation; ordinary modules use lightweight architecture review and CI. Merge conflicts deliberately, never overwrite another contributor's unreviewed work.
4. On the integrated branch, run all checks below, including real Linux native and independent proof examples. Only a passing integration with the appropriate level of review is eligible to reach `main`. Preserve earlier passing commits and use ordinary non-force publication. A failing step stays explicit, not marked complete.
5. Automated and AI-assisted contributions are welcome when they preserve this project workflow. Be accurate about authorship, tests, observed behavior and proof scope; do not claim independent personal authorship of generated work or conceal material information from reviewers.

## Local checks

Run from the `rable/` Cargo workspace.

```sh
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked --workspace
cargo build --locked -p rable-cli
bash tests/integration/check-examples.sh target/debug/rable
bash tests/integration/check-linear.sh target/debug/rable
bash tests/integration/check-scalar-abi.sh target/debug/rable
bash tests/integration/check-nested-records.sh target/debug/rable
bash tests/integration/check-record-fields.sh target/debug/rable
bash tests/integration/check-owned-queue.sh target/debug/rable
bash tests/integration/check-bitwise.sh target/debug/rable
```

Run the independent Lean checks listed in `.github/workflows/ci.yml` with the pinned Lean toolchain. CI must check the same integrated revision that will be published, not a different local tree. The working compiler requires the documented host dependencies. Report any unexecuted platform or unavailable tool as a limitation.

For larger changes, first specify what is accepted, what is rejected, the formal boundaries and the tests needed to establish observable behavior. Keep the primary Rust-like surface readable by humans as well as agents.
