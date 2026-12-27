# Rable

Research preview. Not maintained and not accepting contributions.

> [!WARNING]
> No comprehensive independent security audit has been completed. Do not use Rable for deployment or verification of untrusted code.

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

Ordinary values include [bounded nested Copy sums](rable/docs/nested-copy-sum-acceptance.md), such as `Result<Option<u8>, u16>`. The shared layout allows up to eight direct sum levels and 32 flattened words, including inactive payloads and tags; private call limits still apply. Access requires the correct variant at each level. This does not admit sums embedded inside records or arrays, nested ownership resources, or general aggregate equality.

## Demos

- **[Owned byte buffer](rable/examples/owned-byte-buffer/).** A closed allocation-effect program verifies both successful reservation and denial, compiles to a static ELF with a private no_std runtime, and releases its buffer before returning. This is a restricted heap profile, not a general allocator or a proof of native equivalence.

- **[Compositional closed byte owners](rable/docs/bounded-resource-build-profile.md).** `build FILE.rb --profile resource -o OUTPUT` admits a standalone bounded `Vec<u8>` graph with verified helpers, explicit moves, shared/exclusive loans and owner returns. It checks every bounded allocation-response schedule against source, role and decoded machine observations before no-clobber publication, without executing the generated application during compilation. Separate fixed-source native regressions remain.

- **[Closed typed sequences](rable/docs/bounded-typed-sequence-build-profile.md).** `build FILE.rb --profile typed-sequence -o OUTPUT` admits bounded standalone sequences of initialized Copy scalars or nonempty flat scalar records. A single frame can use `vec_try_pop`, `vec_try_replace`, or both; each returns the previous typed element or `None`. Mixed mutation publication compares all bounded model histories on the exact image without executing it during compilation. The composed owner-only route supports closed fresh-owner and Take/return helpers. The model-only mixed variant additionally supports both mutation operations across owner transfers and returns; composed graphs containing only one mutation kind remain unsupported. Nominal identity, exact bytes, explicit cleanup and allocation choices are checked. Neither ownership profile supplies general `Vec<T>`, unrestricted lifetimes or host I/O.
- **[Bounded closed text](rable/docs/bounded-text-build-profile.md).** `build FILE.rb --profile text -o OUTPUT` admits closed checked graphs with `String`, `Vec<u8>`, and `Vec<u16>`, including UTF-8 conversion, error recovery, supported owner-return helpers, and bounded append between distinct Strings. Every bounded allocation history is compared across proof, source reference, byte semantics and the exact decoded ELF. Unlike the native ownership build gates, this compiler command does not execute the generated artifact.
- **Bounded scoped loans.** `build FILE.rb --profile scoped-loan -o OUTPUT` separately admits direct shared or exclusive `Vec<T>` loans to Unit helpers in a closed acyclic graph: either one direct loan per helper throughout, or exactly two independent direct loans per helper throughout. Pair lenders must be distinct, even for two shared loans. Mixed helper arities are not admitted. It verifies every bounded complete and shorter allocation history against the independent source and decoded machine models; the build does not execute the generated ELF. Loan forwarding, reborrowing, escaping references, and general lifetime inference are outside this profile.

- **[Bounded file-prefix composition](rable/examples/closed-file-prefix/).** `build FILE.rb --profile file-prefix -o OUTPUT` acquires at most 16 bytes from fixed relative read-only `input.txt`, performs explicit cleanup, then calls the selected ordinary verified helper with the packed prefix. Representative decoded histories and controlled private scratch executions gate the exact ELF before publication. This is not arbitrary-path file I/O or a sandbox.
- **[Bounded heap map](rable/docs/heap-map-private-profile.md).** The explicit Linux x86-64 `build FILE.rb --profile heap-map -o OUTPUT` admits standalone one-frame `HashMap<u64,u64>` with initialized allocator-backed slots of capacity 0/2/4/8/16/32/64/128/256/512/1024/2048/4096, literal new/reserve/put/get/remove/move/drop operations and explicit cleanup, with at most two live owners: 64 operations and three positive reserve sites through 256 slots; above 256 slots, a sparse profile with at most 16 operations and two positive reserve sites. It checks every finite allocation-choice history, source contracts, independent ownership/byte observations and decoded exact ELF before no-clobber publication; compilation does not execute the generated ELF. The sparse 256- and 4096-slot fixed fixtures have separate controlled Linux observations; the dense collision and ordinary 4096-slot boundary workloads remain model-only. These are not fully occupied 256- or 4096-entry demonstrations. The distinct typed map dialect selects exact bool/u8/i16/u64 owner/result declarations with capacities 0/2/4/8, at most 64 operations and three positive reserves, and byte-domain u64 status/u8 payload or literal return. Two fixed typed Slots8 Linux observations are separate; HashSet uses the separate profile below. This public command does not admit borrowed iteration or a general generic HashMap. A separate [private borrowed Map cursor profile](rable/docs/private-map-iterator-native-gate.md) has two exact controlled Linux observations; it is not publicly selectable.
- **[Bounded heap set](rable/docs/private-heap-set-native-gate.md).** The separate Linux x86-64 `build FILE.rb --profile heap-set -o OUTPUT` admits standalone one-frame `HashSet<K>` with exact bool/u8/i16/u64 keys, capacities 0/2/4/8, literal create/reserve/insert/contains/remove/move/drop, explicit cleanup and Bool or byte-domain u64 return. Duplicate insertion is read-only and does not change owner revision. Every complete and shorter allocation history must match independent typed, raw byte and decoded model evidence on one retained original before no-clobber publication; compilation never launches it. Two exact fixed Set fixtures separately have controlled normal Linux observations; allocation denial remains modeled. Not arbitrary generic HashSet, mixed Map/Set, borrowed iterators or a general heap runtime.
- **[Bounded file report](rable/examples/bounded-file-report/).** `build FILE.rb --profile file-report -o OUTPUT` verifies standalone pure init/step/finish and final formatter over fixed relative read-only `input.txt` (up to 4096 bytes), after completed cleanup, then writes at most 16 bytes to stdout. Admission uses verified source and finite independent sampled machine histories; compilation never opens the runtime input or runs generated code. It is not exhaustive translation validation, arbitrary-path I/O, or a sandbox.

- **[One-byte stream](rable/examples/stdio-byte/).** A closed I/O-effect program distinguishes a read byte, end of input and read/write failure. It can echo any byte in a static ELF; its return contract is checked over modeled I/O outcomes, not arbitrary host behavior.

- **[Bounded line report](rable/docs/bounded-line-output.md#bounded-report-executable).** `build-line-report` reads at most one LF-framed line (16 stored bytes, 17 completed read responses), calls an ordinary verified pure continuation and writes up to 16 proved output bytes. The [raw echo](rable/examples/line-report/raw_echo.rb) preserves binary data; the [temperature report](rable/library/temperature_line_output_example.rb) composes the existing parser and formatter. A fixed decoded and controlled native corpus gates the exact ELF before the local output is published. No C or Python application adapter is needed. This is one-line I/O, not an unrestricted effect ABI.

- **[Bounded stream](rable/examples/bounded-stream/).** A canonical invariant-checked loop reads arbitrary bytes into reserved storage and returns the successful byte count. Its symbolic proof checks the initialized prefix and dynamic request bound without enumerating input streams. Native code contains a real backedge; validation compares deterministic modeled and native read/exit observations.

- **[Bulk stream](rable/examples/bulk-stream/).** The bounded induction rule supports partial reads into reserved spare capacity up to 4096 bytes, preserving the exact initialized sequence. Full decoded return, requested and actual read sizes, and controlled native file consumption are checked independently.

- **[Binary search](rable/examples/binary_search.rb).** For any four sorted integers, including repeats, the result partitions the array around a search key. The postcondition describes both sides of that partition; the loop's measure proves termination.

- **[Fixed-batch statistics](rable/docs/guide.md#measurement-report-a-composed-executable).** An ordinary executable composes bounded sorted values and typed insertion/removal outcomes. Its measurement batches are fixed.

- **[Bounded stream report](rable/docs/bounded-stream-public-acceptance.md).** `build-stream-report` combines an ordinary verified initializer and state transition with real stdin/stdout in one ELF. The [temperature example](rable/docs/temperature-stream-profile-example.md) preserves an alarm streak across lines, uses typed `Result<Option<BatchTransition>, u8>` outcomes in its library and formats exact report bytes. The [binary example](rable/examples/stream-report/main.rb) uses the same transport for raw bytes. At most 32 line attempts, 16 stored input bytes and 16 output bytes per line are admitted. State commits only after a complete report; the checked build validates the exact artifact before publication.

- **[Proof terms](tessera/).** Tessera checks explicit terms for dependent functions and pairs, induction on natural numbers, and equality transport. Its kernel is separate from the compiler: a theorem checked by Tessera cannot by itself authorize an executable.
- **[Translation checks](x86-model/).** For ordinary executable programs, `rable validate` compares the MIR interpreter with separately decoded machine execution and the real Linux process. Some effect profiles compare only modeled host responses. These are observations of the supported program, not a proof of the backend for every program.

## Getting started

On x86-64 Linux, use the Rust toolchain pinned in [CI](.github/workflows/ci.yml), GNU binutils (`as` and `ld`) and the Z3 shared library. The explicit checked native ownership and file-prefix builds also need the local `/usr/bin/prlimit` utility (util-linux) for their controlled process check. The generated static executable does not need the compiler, solver or these build tools.

```sh
cd rable
cargo build --locked -p rable-cli
target/debug/rable verify examples/verified_calls.rb
target/debug/rable validate examples/verified_calls.rb
```

For a real bounded stdin/stdout example, choose an unused output path:

```sh
target/debug/rable build-line-report examples/line-report/raw_echo.rb -o /tmp/rable-raw-echo
printf 'hello\n' | /tmp/rable-raw-echo
# stdout is exactly hello (no LF); exit 0.
```

The build checks the ordinary continuation, exact output extent and private calling convention, and compares the candidate with a finite decoded/reference corpus and controlled Linux executions.

For a stateful example, build once and supply multiple lines:

```sh
target/debug/rable build-stream-report library/temperature_stream_profile_example.rb -o /tmp/rable-temp-stream
printf '91\n92\n93\n70\n' | /tmp/rable-temp-stream
# no new alarm
# open above 0
# no new alarm
# no new alarm
# exit 0 (empty EOF).
```

For closed allocation-effect examples, select the profile explicitly:

```sh
target/debug/rable build examples/closed-resource/fresh-reader.rb --profile resource -o /tmp/rable-fresh-reader
target/debug/rable build examples/closed-typed-sequence/signed-scalar.rb --profile typed-sequence -o /tmp/rable-signed-scalar
target/debug/rable build examples/closed-typed-sequence/pop-status.rb --profile typed-sequence -o /tmp/rable-pop-status
target/debug/rable build examples/closed-typed-sequence/replace-sample.rb --profile typed-sequence -o /tmp/rable-replace-sample
target/debug/rable build examples/closed-typed-sequence/mixed-status.rb --profile typed-sequence -o /tmp/rable-mixed-status
target/debug/rable build examples/closed-typed-sequence/composed-mixed.rb --profile typed-sequence -o /tmp/rable-composed-mixed
```

The default build remains unchanged. The explicit builds require complete proof and bounded machine observations. The byte-owner, nonmutating typed-sequence and single-kind mutation routes additionally check an ordinary process on the same image before publication. One-frame and composed mixed mutation instead publish the same validated image without a build-time application process. Source `u8` is the generated process exit; successful compilation returns CLI status 0. See the [security boundary](SECURITY.md) before compiling unfamiliar code.

These finite checks are not a universal proof of machine-code correctness or arbitrary host behavior.

For a failure you can inspect, run `target/debug/rable verify --json examples/negative/off_by_one.rb` from the same directory. With `x = 1`, the result violates the promised upper bound. See the [language guide](rable/docs/guide.md) for proof replay, freestanding objects and the supported subset.

## Security considerations

A successful check concerns the stated contract and the implemented model. It does not show that the contract captures the intent, that Cranelift preserves every MIR program, or that arbitrary binaries can run safely. The linear certificate profile independently checks evidence for a restricted fragment; the [Lean models](rable/formal/lean/) establish properties of their own definitions rather than certify the Rust toolchain. See [SECURITY.md](SECURITY.md) before running unfamiliar inputs.

## Open questions

Which MIR obligations should be expressible as explicit Tessera terms? Which machine-level observations are enough for a useful backend refinement theorem? Both are research questions, not guarantees of the current implementation.

## Inspiration / Acknowledgments

[Anthropic's Rattle](https://github.com/anthropics/rattle) inspired the combination of contracts, a verifiable MIR and a formal model of x86-64. Rable and Tessera are independent implementations. Tessera is not AnTT, and proofs about Rattle do not transfer to Rable.

## License

Copyright 2026 haataru. Rable is distributed under the [Apache License, Version 2.0](LICENSE). See [NOTICE](NOTICE).
