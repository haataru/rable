# Explicit bounded typed-sequence build profile

This is a candidate for native closed Copy-element sequences. The ordinary
`verify-sequence-module` command remains proof-only; a successful proof is
not itself permission to emit an executable. The separately selected build
route must pass its exact finite decoded model before no-clobber publication.
Nonmutating and one-kind mutation routes also observe a controlled Linux
process; one-frame and composed mixed mutation builds do not execute the generated ELF.

```sh
rable verify-sequence-module examples/closed-typed-sequence/signed-scalar.rb --json
rable build examples/closed-typed-sequence/signed-scalar.rb --profile typed-sequence -o /tmp/signed-scalar
rable build examples/closed-typed-sequence/distinct-records.rb --profile typed-sequence -o /tmp/distinct-records
rable build examples/closed-typed-sequence/zero-growth.rb --profile typed-sequence -o /tmp/zero-growth
rable build examples/closed-typed-sequence/take-return.rb --profile typed-sequence -o /tmp/take-return
rable build examples/closed-typed-sequence/fresh-owner.rb --profile typed-sequence -o /tmp/fresh-owner
```

The explicit build profile requires a standalone, closed, acyclic,
parameterless verified main with a `u8` result and typed Copy sequence
ownership. For one function the compiler inspects every stored block,
including dormant branches. A graph with no mutation keeps the original
one-frame route. A graph using `vec_try_pop`, `vec_try_replace`, or both
selects the corresponding one-frame Vector-only extension. A mixed graph uses
one combined history and the exact runtime containing both operations. Mixed
publication is model-only: the compiler compares all full and shorter
histories against the exact proof, independent source and byte evaluator and
decoded image, then publishes that retained image without running it during
compilation. The one-kind routes retain their controlled normal process
observation. No mixed graph is retried through another route.
Both operations return the previous typed element as `Some` on success,
or `None` if there is no such element. Replace preserves length and other
elements. Pop shortens the initialized prefix without allocating.
A multi-function module without mutation selects the separate composed owner-only route:
helpers may return a fresh owner or consume one owner and return that exact
nominal owner identity. Distinct suspended caller owners retain their values. Multiple functions with both stored Pop and Replace kinds select the separate composed mixed model-only gate. A multi-function graph with only one mutation kind is rejected. This mixed gate checks exact original frame/primitive/owner identities, previous typed payloads, Copy write freshness, nonselected owners and all complete/short allocation histories before publishing the retained image. It does not execute the generated process during compilation.
The selection is deterministic; a rejected graph never retries another
profile. Each stored helper has the restricted owner ABI and a single exact
returned owner local; compiled frame and scope limits remain fail-closed.
The admitted
sequence elements are supported scalars and nonempty flat scalar records
with dense compiler-defined byte layout; equal physical layouts do not merge
nominal record types. It uses fixed constant capacity and index requests,
with up to 64 bytes per owner and at most three positive growth responses per
completed path. Zero-size requests consume no response. Move, explicit drop,
initialized element read and length are supported in this restricted shape.

For example, build `examples/closed-typed-sequence/pop-status.rb` or
`examples/closed-typed-sequence/replace-sample.rb` with the same explicit
profile. The first returns the popped byte; the second returns the code field
of the replaced record rather than the replacement. Both return 17 when
their one reservation is denied. Allocation denial and incomplete schedules
are compared in the models, not induced in the ordinary host process. The
combined `mixed-status.rb` fixture replaces 93 by 41 and pops 41, with 17
for a denied modeled reservation. Its build report records the modeled
normal exit, not a physical execution. The `composed-mixed.rb` source runs
Replace inside an ownership-taking helper, returns that exact owner, then Pop
in the caller with a suspended unrelated peer. It models eight complete, four
shorter-complete and three incomplete allocation histories, with modeled
normal status 41 and denial states 17/19. Compiling it uses the same explicit
profile without a build-time generated process. The fixed native regression is
separate from public admission.

The two composed examples exercise ownership-preserving transfer through a
helper and a fresh-owner factory while an unrelated caller owner remains
live. Their ordinary results are 173 and 181 respectively, with four complete
modeled response vectors and two maximum positive growth replies each.

The composed route checks each complete finite allocation response vector,
all shorter completed histories, and explicitly rejected incomplete prefixes
against the exact source proof, independent reference, byte evaluator and
actual decoded frame/role/heap observations before publication. Nonmutating
composed builds additionally check a controlled ordinary process; composed
mixed publication is model-only. `modeled_histories` counts the complete vectors (`2^K`), with
`K` the sealed maximum positive growth count, not physical allocator choices.

This does not establish a general native `Vec<T>`, arbitrary nested or
zero-width elements, unrestricted function signatures, shared or exclusive
loans across the native call boundary, automatic Drop, unrestricted lifetimes,
host I/O, or the ordinary default build route. Finite decoded model
history equality is not a universal machine-code equivalence theorem or a
physical heap trace. A controlled normal Linux execution separately observes
the actual program's exit and file descriptors, not its allocator decisions.
No independent security audit or adversarial sandbox guarantee follows.

## Candidate packaged smoke

The original one-frame smoke remains separate from the composed owner-call
extension described below. The optional
`--typed-sequence-profile` switch to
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
76 checks before the file-prefix and new composed/loan extensions.

The separate `--composed-typed-sequence-profile` checks the two fixed
`take-return.rb` and `fresh-owner.rb` examples (four modeled histories,
two growth responses, normal exits 173 and 181), their exact proof-only
owner-transfer reports, and one independent reuse of each unchanged ELF.
It preserves both regular and dangling no-clobber checks and rejects a
refuted main contract and a proved helper whose capacity exceeds the native
64-byte bound. This opt-in adds 13 checks without replacing the original 25.
The independent `--whole-owner-loan-proof` adds two verification-only checks
for the documented scoped shared/exclusive example and its false contract;
no loan executable is produced. All eight optional switches in the complete
smoke give 100 expected checks. The separate `--utf8-owner-proof` opt-in is
only for a compiler exposing the explicit UTF-8 owner sequence proof profile;
it adds two source-proof checks, for 102, without admitting native String
calls. The proof-only source combines truncation repair, a checked String
owner return and explicit `string_into_bytes`; the false capacity contract
must be refuted with the exact text flavor and initialized prefix. The new
extensions are source candidates
until the exact packaged binaries are exercised. Record actual observed
results and exact candidate SHA after that rehearsal; this document makes
no claim of an official release or package publication.
