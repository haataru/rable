# Rable

Research preview. Not maintained and not accepting contributions.

> [!WARNING]
> No comprehensive security audit has been completed. Do not use Rable for deployment or verification of untrusted code.

Rable is a Rust-like systems language that checks function contracts before compiling to native x86-64 Linux code. Source files use the `.rb` extension.

The experiment separates three questions: does a function meet its contract, does an explicit proof inhabit its stated type, and does a particular executable agree with the MIR interpreter? The following components answer those questions at different levels.

| Directory | Contents |
| --- | --- |
| [rable](rable/) | The language, compiler, examples, integration checks and independent Lean formalizations. Start here to write a program. |
| [tessera](tessera/) | A checker for explicit proofs in dependent type theory. |
| [x86-model](x86-model/) | A bounded execution model for a subset of x86-64 Linux ELF programs. |
| [skills](skills/) | Working notes for agents writing Rable programs and Tessera proofs. |

## Overview

A contract says what a function promises, not how to implement it. Here is a function from the [checked call example](rable/examples/verified_calls.rb):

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

At a call to `increment`, the caller must establish the two bounds on `x`. Within the function those bounds justify the checked addition. After the call, the caller can use the postcondition without inlining the body.

The compiler translates each function into typed control-flow blocks (MIR). It constructs proof obligations for contracts, indexed accesses, arithmetic and loop invariants. For the ordinary verification path, Z3 helps discharge those obligations. A failed or inconclusive obligation blocks code generation. Cranelift compiles the admitted MIR into native code.

## Demos

- **[Owned byte buffer](rable/examples/owned-byte-buffer/).** A closed allocation-effect program verifies both successful reservation and denial, compiles to a static ELF with a private no_std runtime, and releases its buffer before returning. This is a restricted heap profile, not a general allocator or a proof of native equivalence.

- **[One-byte stream](rable/examples/stdio-byte/).** A closed I/O-effect program distinguishes a read byte, end of input and read/write failure. It can echo any byte in a static ELF; its return contract is checked over modeled I/O outcomes, not arbitrary host behavior.

- **[Bounded line analyzer](rable/docs/bounded-line-native-candidate.md).** One native ELF reads a line of up to 16 stored bytes from stdin, calls the ordinary verified measurement parser, and returns a compact status. The explicit build profile proves its exit range and validates the exact artifact on a fixed corpus; it has no stdout or general I/O admission.

- **[Bounded stream](rable/examples/bounded-stream/).** A canonical invariant-checked loop reads arbitrary bytes into reserved storage and returns the successful byte count. Its symbolic proof checks the initialized prefix and dynamic request bound without enumerating input streams. Native code contains a real backedge; validation compares deterministic modeled and native read/exit observations.

- **[Bulk stream](rable/examples/bulk-stream/).** The bounded induction rule supports partial reads into reserved spare capacity up to 4096 bytes, preserving the exact initialized sequence. Full decoded return, requested and actual read sizes, and controlled native file consumption are checked independently.

- **[Binary search](rable/examples/binary_search.rb).** For any four sorted integers, including repeats, the result partitions the array around a search key. The postcondition describes both sides of that partition; the loop's measure proves termination.

- **[Measurement report](rable/docs/guide.md#measurement-report-a-composed-executable).** An ordinary compiled application composes bounded sorted values, exact typed insertion/removal outcomes and reusable contracts for three signed measurement batches. The modeled full report is `0xffff8000800a0207`; the native Linux exit is 7. The batches are fixed, not a general input/reporting service.

- **[Proof terms](tessera/).** Tessera checks explicit terms for dependent functions and pairs, induction on natural numbers, and equality transport. Its kernel is separate from the compiler: a theorem checked by Tessera cannot by itself authorize an executable.
- **[Translation checks](x86-model/).** `rable validate` compares the MIR interpreter with a separately decoded execution of a generated binary and the real Linux process. These are observations of that program, not a proof of the backend for every program.

## Getting started

On x86-64 Linux, use the Rust toolchain pinned in [CI](.github/workflows/ci.yml), GNU binutils (`as` and `ld`) and the Z3 shared library. The generated static executable does not need Z3.

```sh
cd rable
cargo build --locked -p rable-cli
target/debug/rable verify examples/verified_calls.rb
target/debug/rable validate examples/verified_calls.rb
```

For a failure you can inspect, run `target/debug/rable verify --json examples/negative/off_by_one.rb` from the same directory. With `x = 1`, the result violates the promised upper bound. See the [language guide](rable/docs/guide.md) for proof replay, freestanding objects and the supported subset.

## Security considerations

A successful check concerns the stated contract and the implemented model. It does not show that the contract captures the intent, that Cranelift preserves every MIR program, or that arbitrary binaries can run safely. The linear certificate profile independently checks evidence for a restricted fragment; the [Lean models](rable/formal/lean/) establish properties of their own definitions rather than certify the Rust toolchain. See [SECURITY.md](SECURITY.md) before running unfamiliar inputs.

## Open questions

Which MIR obligations should be expressible as explicit Tessera terms? Which machine-level observations are enough for a useful backend refinement theorem? Both are research questions, not guarantees of the current implementation.

## Inspiration / Acknowledgments

[Anthropic's Rattle](https://github.com/anthropics/rattle) inspired the combination of contracts, a verifiable MIR and a formal model of x86-64. Rable and Tessera are independent implementations. Tessera is not AnTT, and proofs about Rattle do not transfer to Rable.

## License

Copyright 2026 haataru. Rable is distributed under the [Apache License, Version 2.0](LICENSE). See [NOTICE](NOTICE).
