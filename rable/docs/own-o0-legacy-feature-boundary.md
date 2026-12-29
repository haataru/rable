# Experimental own-only codegen library feature boundary

The normal compiler retains the existing legacy backend by default. The four
pinned Cranelift dependencies are selected by `legacy-cranelift`, which is the
codegen crate's default. The CLI continues to use that default; no CLI/profile
migration is part of this boundary. Explicit own O0 routes retain their original
features, source proof types, independent model gates, and output restrictions.
When the legacy feature is disabled, its APIs are absent rather than forwarded
to a different backend or implemented by error stubs.

The original backend remains available to unit tests as a pinned differential
reference through dev-dependencies. Existing integration targets that call the
legacy APIs require `legacy-cranelift`; default CI still builds and runs them.
No claim about normal/build dependency absence may be inferred from a test build
or the package lockfile. The compiler-owned fixed Rust runtimes and external
assembler/linker are unchanged and remain distinct from self-hosting.

## Required acceptance (not run by source-only extraction)

Run from `rable` in the existing pinned Linux x86-64 build environment, with
separate package-scoped invocations to avoid workspace feature unification:

```sh
set -euo pipefail
all8=own-o0-line-model,own-o0-prefix-model,own-o0-line-report-model,own-o0-scalar-stream-model,own-o0-file-buffer-model,own-o0-typed-vector-model,own-o0-stream-report-model,own-o0-typed-mutation-model
legacy=$(cargo tree --locked -p rable-codegen --target x86_64-unknown-linux-gnu -e normal,build --prefix none --format '{p}')
for crate in cranelift-codegen cranelift-frontend cranelift-module cranelift-object; do
  grep -E "^${crate} v0\.116\.1([[:space:]]|$)" <<< "$legacy"
done
for f in own-o0-experimental own-o0-effects-experimental ${all8//,/ } "$all8"; do
  graph=$(cargo tree --locked -p rable-codegen --target x86_64-unknown-linux-gnu -e normal,build --no-default-features --features "$f" --prefix none --format '{p}')
  if grep -E '^cranelift-' <<< "$graph"; then exit 1; fi
  cargo check --locked -p rable-codegen --lib --no-default-features --features "$f"
  cargo clippy --locked -p rable-codegen --all-targets --no-default-features --features "$f" -- -D warnings
  cargo check --locked --release -p rable-codegen --lib --no-default-features --features "$f"
done
cargo build --locked --release --target x86_64-unknown-linux-gnu -p rable-codegen --lib --no-default-features --features "$all8"
cargo check --locked -p rable-cli
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo fmt --all -- --check
```

Run the existing exact own-O0 standalone and combined feature model/object
selectors, including all descriptor, mutation, and runtime correspondence
rejections, with the same list/non-ignored checks. Rerun the original legacy
model and default reference selectors, compare default integration test target
inventory against the predecessor, and preserve the original authorized native
regression workflow (no new generated process or broad ignored-test execution).
A no-default unit test may compile the reference dev-dependencies; it is not the
normal/build graph proof above. The default CLI's own package tree must still
include the four legacy pins. Only a later separately accepted CLI parity gate
can change that.
