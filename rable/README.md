# The Rable language

Rable checks contracts over typed MIR and emits native Linux x86-64 code for the admitted program. The [language guide](docs/guide.md) describes the supported types, call conventions, evidence formats and freestanding target.

## How a program is checked

1. The parser and type checker lower source to typed control flow with explicit checks for bounds, arithmetic and other safety conditions. Rable's MIR uses typed locals; it is not an SSA language.
2. Preconditions describe legal inputs, postconditions constrain the result, and loop invariants must hold initially and after an iteration. A total loop also needs a decreasing measure. An `unknown` result is not a successful proof.
3. The verifier checks every function, including those unreachable from `main`. Code generation consumes the admitted MIR rather than an arbitrary success flag.
4. The Cranelift backend emits the entry point and reachable helpers. Translation validation compares one concrete execution with independent observations; it does not prove a general theorem about the backend.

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

Use a fresh output filename for each `build`. To inspect a rejected contract, run `target/debug/rable verify --json examples/negative/off_by_one.rb`. The [CLI reference](docs/cli.md) explains the distinction between an invalid program, a counterexample and an inconclusive obligation.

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

The supported programming model is narrower than Rust. Bounded aggregates, checked references and freestanding computation objects are implemented. The [closed owned byte-buffer example](examples/owned-byte-buffer/) additionally verifies and compiles a restricted `Vec<u8>` profile to a static native binary with explicit allocation failure. The [one-byte stream example](examples/stdio-byte/) adds explicit fallible stdin/stdout to the closed profile. The [owned String example](examples/owned-string/) adds proof-checked consuming conversions between byte and text owners, with no copy or native retag. The [consuming UTF-8 Result example](examples/owning-result/) adds a typed failure branch returning the original byte owner unchanged. The [read-only file marker](examples/readonly-file/) adds a linear local `File` resource with a single bounded byte read and explicit close; decoded validation checks isolated abstract file policies without opening user files. A general allocator interface, arbitrary raw memory access, general source I/O and a bootable kernel are not supported.

The [core and standard library expansion](docs/core-stdlib-rfc.md) documents the next ownership and heap integration stages. General ownership, heap and I/O integration remains incomplete; the closed profile (up to four distinct byte owners) is deliberately separate from ordinary pure MIR admission.
