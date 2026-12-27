# The Rable language

Rable checks contracts over typed MIR and emits native Linux x86-64 code for the admitted program. The [language guide](docs/guide.md) describes the supported types, call conventions, evidence formats and freestanding target.

## How a program is checked

1. The parser and type checker lower source to typed control flow with explicit checks for bounds, arithmetic and other safety conditions. Rable's MIR uses typed locals; it is not an SSA language.
2. Preconditions describe legal inputs, postconditions constrain the result, and loop invariants must hold initially and after an iteration. A total loop also needs a decreasing measure. An `unknown` result is not a successful proof.
3. The verifier checks every function, including those unreachable from `main`. Code generation consumes the admitted MIR rather than an arbitrary success flag.
4. The Cranelift backend emits the entry point and reachable helpers. Translation validation compares concrete executions or supported modeled host responses with independent observations; it does not prove a general theorem about the backend.

## Build and run

The commands below assume this directory as the working directory on x86-64 Linux, the Rust toolchain used by [CI](../.github/workflows/ci.yml), GNU binutils, and the Z3 shared library. CI pins Z3 4.13.3; older
solvers (notably Ubuntu 24.04's 4.8.12) can report `unknown` on valid
finite-word contracts within the same resource budget. The workflow records
the release archive and SHA-256 digest so local tests can use the same library.

```sh
cargo build --locked -p rable-cli
target/debug/rable verify examples/answer.rb
mkdir -p out
target/debug/rable build examples/answer.rb -o out/answer
./out/answer
echo "$?"  # 42: the program's result, not a verification failure
target/debug/rable validate examples/answer.rb
```

Use a fresh output filename for each `build`. The explicit bounded native ownership and file-prefix profiles require the same Linux toolchain and local `/usr/bin/prlimit` (util-linux); no additional runtime tools are needed by the generated static ELF.

```sh
mkdir -p out
target/debug/rable verify-resource examples/closed-resource/fresh-reader.rb --json
target/debug/rable build examples/closed-resource/fresh-reader.rb --profile resource -o out/fresh-reader
target/debug/rable verify-sequence-module examples/closed-typed-sequence/signed-scalar.rb --json
target/debug/rable build examples/closed-typed-sequence/signed-scalar.rb --profile typed-sequence -o out/signed-scalar
```

The verification commands alone are proof-only. The explicit builds are restricted to their separately validated closed source profiles; the same linked ELF is checked before no-clobber publication. Neither profile is selected automatically by ordinary `build`. See the [byte-owner](docs/bounded-resource-build-profile.md) and [typed-sequence](docs/bounded-typed-sequence-build-profile.md) limits.

To inspect a rejected contract, run `target/debug/rable verify --json examples/negative/off_by_one.rb`. The [CLI reference](docs/cli.md) explains the distinction between an invalid program, a counterexample and an inconclusive obligation.

For checked bounded stdin/stdout, use the separate build routes:

```sh
target/debug/rable build-line-report examples/line-report/raw_echo.rb -o out/echo-line
printf 'hello\n' | out/echo-line
target/debug/rable build-stream-report library/temperature_stream_profile_example.rb -o out/temp-stream
printf '91\n92\n' | out/temp-stream
```

The first reads one bounded line; the second retains state across up to 32 line attempts. Both use verified ordinary pure continuations with a separate bounded transport (up to 16 stored input bytes and 16 output bytes per line). The public build gates use finite decoded and controlled native observations. See the [line profile](docs/bounded-line-output.md#bounded-report-executable) and [stream profile](docs/bounded-stream-public-acceptance.md) for precise stop/error behavior.

For a real local read-only example, use the separate explicit file profile:

```sh
scratch=$(mktemp -d)
target/debug/rable build examples/closed-file-prefix/main.rb --profile file-prefix -o "$scratch/prefix"
printf '7' > "$scratch/input.txt"
(cd "$scratch" && ./prefix)
# exit 3; no stdout
```

The build only uses its own private controlled scratch fixtures. The runtime
program uses fixed relative `input.txt` in the trusted working directory;
this is not a general file API or an adversarial sandbox. See the [bounded
file-prefix limits](docs/file-prefix-driver-design.md).
## Reading the implementation

| Path | Start here for |
| --- | --- |
| [compiler](compiler/) | Syntax, typed MIR, SMT verification, code generation, reference semantics and CLI. |
| [library](library/) | Verified borrowed byte/text routines and explicit error values. |
| [examples](examples/) | Runnable programs, including [module imports](examples/modules/demo/main.rb) and [binary search](examples/binary_search.rb). |
| [docs](docs/) | The [architecture](docs/architecture.md), feature specifications and [roadmap](docs/roadmap.md). |
| [formal/lean](formal/lean/) | Independent Lean definitions, theorem checks and paired source fixtures. |
| [tests](tests/) | Linux integration checks for emitted executables and objects. |
| [Tessera](../tessera/) | Standalone explicit proof checking, distinct from MIR verification. |
| [x86 model](../x86-model/) | The supported machine semantics used by translation validation. |

The supported programming model is narrower than Rust. Bounded aggregates, checked references and freestanding computation objects are implemented. The [closed owned byte-buffer example](examples/owned-byte-buffer/) additionally verifies and compiles a restricted `Vec<u8>` profile to a static native binary with explicit allocation failure. The [one-byte stream example](examples/stdio-byte/) adds explicit fallible stdin/stdout to the closed profile. The [owned String example](examples/owned-string/) adds proof-checked consuming conversions between byte and text owners, with no copy or native retag. The [consuming UTF-8 Result example](examples/owning-result/) adds a typed failure branch returning the original byte owner unchanged. The [read-only file marker](examples/readonly-file/) adds a linear local `File` resource with a single bounded byte read and explicit close; decoded validation checks isolated abstract file policies without opening user files. The [cyclic file-validator fixture](docs/file-capability-language.md#private-bounded-validator-regression) adds private decoded and controlled scratch-file observations, but that validator itself has no public build. The separate [bounded file-prefix profile](docs/file-prefix-driver-design.md) admits a fixed read-only `input.txt` composition with literal bound 0..16, cleanup before a proved pure helper, and independent representative model and controlled scratch execution checks. The [bounded file-fold profile](examples/bounded-file-fold/) admits pure verified init/step/finish over a fixed read-only input.txt of at most 4096 bytes, with finite independent source/decoded-model checks and no generated process during compilation. The separate [bounded file-report profile](examples/bounded-file-report/) adds a verified pure final formatter and up to 16 stdout bytes after successful file cleanup, with the same finite sampled independent model admission and no runtime file access or generated execution during compilation. The explicit [closed resource profile](docs/bounded-resource-build-profile.md) admits bounded compositional `Vec<u8>` owner graphs, and the separate [closed typed-sequence profile](docs/bounded-typed-sequence-build-profile.md) admits a one-frame native Copy-element subset. The earlier [typed byte graph](docs/generic-owned-sequence-design.md#checked-byte-representation-milestone) is its source-bound representation layer, not an unrestricted `Vec<T>` guarantee. A general allocator interface, arbitrary raw memory access, general source I/O and a bootable kernel are not supported.

The [core and standard library expansion](docs/core-stdlib-rfc.md) documents the next ownership and heap integration stages. General ownership, heap and I/O integration remains incomplete; the closed profile (up to four distinct byte owners) is deliberately separate from ordinary pure MIR admission.
