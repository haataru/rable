# Cross-project checks

This directory contains executable integration checks. The independent
mathematical models are in [formal/lean](../formal/lean/), and the compiler
source and its Cargo workspace are in [rable](../).

| Directory | Purpose |
| --- | --- |
| [integration](integration/) | Linux integration checks for emitted executables and objects. |
| [formal/lean](../formal/lean/) | Lean 4 models, theorem checks and paired source fixtures. |

On Linux x86-64, build the compiler before running the native fixtures:

```sh
cd rable
cargo build --locked -p rable-cli
bash tests/integration/check-examples.sh
```

The [Lean guide](../formal/lean/README.md) lists the separate mathematical
checks and their pinned toolchain. These checks cover stated properties, not
a proof of the entire compiler.
