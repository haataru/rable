# Explicit bounded typed-sequence build profile

This is a candidate for native closed Copy-element sequences. The ordinary
`verify-sequence-module` command remains proof-only; a successful proof is
not itself permission to emit an executable. The separately selected build
route must pass its exact finite decoded model and controlled Linux process
checks before no-clobber publication.

```sh
rable verify-sequence-module examples/closed-typed-sequence/signed-scalar.rb --json
rable build examples/closed-typed-sequence/signed-scalar.rb --profile typed-sequence -o /tmp/signed-scalar
rable build examples/closed-typed-sequence/distinct-records.rb --profile typed-sequence -o /tmp/distinct-records
rable build examples/closed-typed-sequence/zero-growth.rb --profile typed-sequence -o /tmp/zero-growth
```

This initial native profile is one standalone, closed, acyclic, parameterless
verified main with a u8 result and typed Copy sequence ownership. The admitted
sequence elements are supported scalars and nonempty flat scalar records
with dense compiler-defined byte layout; equal physical layouts do not merge
nominal record types. It uses fixed constant capacity and index requests,
with up to 64 bytes per owner and at most three positive growth responses per
completed path. Zero-size requests consume no response. Move, explicit drop,
initialized element read and length are supported in this restricted shape.

This does not establish a general native `Vec<T>`, arbitrary nested or
zero-width elements, cross-function owner calls, automatic Drop, unrestricted
lifetimes, host I/O, or the ordinary default build route. Finite decoded model
history equality is not a universal machine-code equivalence theorem or a
physical heap trace. A controlled normal Linux execution separately observes
the actual program's exit and file descriptors, not its allocator decisions.
No independent security audit or adversarial sandbox guarantee follows.

## Candidate packaged smoke

The optional `--typed-sequence-profile` switch to
[research-release-smoke.py](../tests/integration/research-release-smoke.py)
copies three fixed sources from the candidate into the independent temporary
directory. These are the same source fixtures selected by the typed-sequence
CLI tests; their expected reports and process statuses are specified
independently rather than inferred from the compiler.

| Source | Complete modeled allocation histories | Maximum positive growth responses | Expected ordinary process exit |
| --- | ---: | ---: | ---: |
| `signed-scalar.rb` | 4 | 2 | 73 |
| `distinct-records.rb` | 4 | 2 | 149 |
| `zero-growth.rb` | 1 | 0 | 157 |

The signed scalar example exercises negative i16 values and moving the owner
after growth; its exit distinguishes the branch, while the decoded model
checks the actual retained values. The record example uses distinct nominal
types with identical scalar field layouts, signed extrema and boolean fields.
The zero-growth example exercises an empty owner and a no-op reserve.

The smoke checks the complete proof-only reports, exact build summaries,
regular ELF64/x86-64 executable output, and a second observation of each
unchanged published ELF outside the checkout with empty PATH, five-second
timeout, empty output, and unused controlled input. It checks regular and
dangling-symlink no-clobber, one refuted source contract, three provable but
outside-native fixtures (66-byte reserve, fourth positive growth, zero-width
elements), wrong build routes, and invalid explicit-profile flags. Rejected
cases must produce no artifact.

This adds 25 checks without changing the existing 38 I/O/baseline checks or
13 optional resource-profile checks. Selecting all optional profiles gives
76 checks. The typed-sequence option is a source-only acceptance candidate
until the exact packaged binaries are exercised. Record actual observed
results and exact candidate SHA after that rehearsal; this document makes
no claim of an official release or package publication.
