# Cross-project checks

This directory contains independent reference mathematics and executable
integration checks. The compiler source and its Cargo workspace live in
[`rable/`](../rable/).

| Directory | Purpose |
| --- | --- |
| [formal/lean](formal/lean/) | Lean 4 models, theorem checks and paired source fixtures. |
| [scripts](scripts/) | Linux integration checks for emitted executables and objects. |

On Linux x86-64, build the compiler before running the native fixtures:

```sh
cd rable
cargo build --locked -p rable-cli
bash ../src/scripts/check-examples.sh
```

The [Lean guide](formal/lean/README.md) lists the separate mathematical
checks and their pinned toolchain. These checks cover stated properties, not
a proof of the entire compiler.
