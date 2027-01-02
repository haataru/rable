# Rable

Research preview. Under active development.

Rable is a Rust-like systems language for writing native x86-64 Linux programs with machine-checkable contracts. Source files use the `.rb` extension.

Rable has three goals:

- **Correctness**: Check functional contracts, memory accesses, arithmetic and termination against the program's semantics.
- **Systems programming**: Support explicit ownership, borrowing, resource management and I/O in low-level programs.
- **Native execution**: Compile to efficient machine code and independently check the behavior of supported executables.

## Overview

Rable functions can specify preconditions and postconditions. This example is from [verified calls](rable/examples/verified_calls.rb):

```rust
#[verified]
#[total]
fn increment(x: i64) -> i64
    requires { 0 <= x && x < 100 }
    ensures { result == old(x) + 1 }
{
    return x + 1;
}
```

The caller proves the precondition; the compiler checks the body against the contract. The frontend lowers Rable to typed MIR, where proof obligations are checked before code generation. Z3 helps discharge ordinary obligations, while Tessera checks explicit proof terms separately.

Ordinary native compilation currently uses Cranelift. An independent x86-64 backend is under development, starting with O0. The x86 model compares supported machine-code executions against the MIR reference semantics.

## Components

| Directory | Contents |
| --- | --- |
| [rable](rable/) | Language, compiler, examples and formal semantics. |
| [tessera](tessera/) | A checker for explicit proofs in dependent type theory. |
| [x86-model](x86-model/) | An independent execution model for a subset of x86-64 Linux ELF programs. |

## Demos

- **[Binary search](rable/examples/binary_search.rb)**: A verified search over a sorted array, with a precise result contract and a termination measure.
- **[Typed sequences](rable/docs/bounded-typed-sequence-build-profile.md)**: Bounded owned collections with typed elements, checked allocation, mutation and cleanup.
- **[Stream report](rable/docs/temperature-stream-profile-example.md)**: A stateful program that reads multiple input lines, updates verified state and writes report bytes to stdout.

## Getting started

On x86-64 Linux, use the [pinned Rust toolchain](.github/workflows/ci.yml), GNU binutils and the Z3 shared library.

```sh
cd rable
cargo build --locked -p rable-cli
target/debug/rable verify examples/verified_calls.rb
target/debug/rable validate examples/verified_calls.rb
```

See the [language guide](rable/docs/guide.md) and [compiler documentation](rable/README.md) for supported features, build profiles and examples.

## Security

Verification applies to the stated contracts and modeled environment. Rable has not undergone a comprehensive independent security audit and is intended for trusted inputs. See [SECURITY.md](.github/SECURITY.md) for the trust boundary.

## Acknowledgments

[Anthropic's Rattle](https://github.com/anthropics/rattle) inspired the combination of contracts, a verifiable MIR and a formal machine model. Rable and Tessera are independent implementations.

## License

Copyright 2026 haataru. Distributed under the [Apache License 2.0](LICENSE). Third-party dependencies retain their respective licenses.
