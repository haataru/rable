# Rable capability matrix: functional MVP checkpoint

**Research preview, 2026-12-27.** This is a revision-specific inventory, not
a release announcement or a new definition of MVP. The acceptance target
remains [functional MVP acceptance](mvp-acceptance.md), followed separately
by the [hardening gate](mvp-hardening-plan.md).

- **Published source baseline:** `9e2582fc9e68ad5720ef1322736bdca4af8e9672`
  (main at the time of this inventory).
- **Integration candidate:** `81f27a1398ff34c2fd623eeb12350205db01eb47`.
  Candidate-only changes are labeled below; their presence at that revision
  is not a claim that main, the complete integration CI, packaged acceptance
  or an official release has been updated.
- **Following standard-library candidate:** based on the integration revision
  above, incorporating scalar-window decoding `7340d302`, associative source
  models `a71f82a5` / `53f6644b`, and the separately tested fixed decoded model
  `6920160686042b9353fedcbd4379a3102141bbbb`. These isolated results require
  full integrated acceptance before publication; they do not widen ownership
  or I/O admission.
- **Dynamic associative semantics candidate:** exact isolated reference and
  theorem sources from `c62dd3d8c8fc616b298814f2e384d809241fbd46` are integrated
  atop the standard-library candidate. This is a bounded host-language
  logical owner model, not an ordinary Rable source collection or a new
  compiler admission. Integrated acceptance is still pending.
- **Slots256 and typed logical associative candidate:**
  `c87e6c2dd387606f98d843aa06e7b9552505ac24` builds two fixed sparse
  u64/u64 map programs with capacities through 256 and compares all 30
  source/reference/decoded histories; their two ordinary Linux statuses
  105 and 77 were separately observed after the exact retained-image gate.
  The separate 60-collision dense case matches 7 modeled histories and
  24,210 byte events on its successful rehash; it is model-only and does
  not fill 256 slots. The public extension selects the minimum tier from
  all literal reserve sites, now including 128/256; a separate custom
  source has passed all 7 complete/short model histories (ordinary modeled
  status 113), not host execution. The accompanying [typed associative reference](typed-associative-copy-scalar-model.md)
  is a pure logical Map/Set owner model for exact built-in Copy scalar
  witnesses (bool/u8/i16/u64), not source syntax, native generic collections,
  a target layout, or a compiled iterator. Integrated publication remains
  separate from these local observations.
- **Combined associative activation candidate:** the selected public
  legacy sparse tier extends through 4096 slots with the stricter
  16-operation/two-positive-reserve graph; the explicit typed map dialect
  remains Slots8 with byte-domain return. The two fixed sparse4096 and
  two fixed typed Linux tests are separate from public model-only build
  acceptance. Dense Slots256 and the maximum ordinary sparse4096 probe
  remain model-only; no generic HashSet runtime or arbitrary composition.
- Evidence rows describe the admitted source paths and recorded exact
  fixtures. They do not extrapolate a successful bounded case to an
  unrestricted implementation of the corresponding feature.

## Reading the evidence

| Evidence | What it establishes | What it does not establish |
| --- | --- | --- |
| Source proof | The implementation establishes the supported obligations of the stated contract in the modeled semantics, with inconclusive obligations rejected. Total functions also establish their supported termination conditions. | That the specification describes everything the caller intends, or that every host effect/backend translation is correct. |
| Independent finite allocation histories | For a sealed closed graph with at most K positive growth responses, the relevant finite schedules of granted/denied requests are compared with the source model, proof observations and decoded exact ELF. Some routes also explicitly compare all shorter completed and incomplete prefixes. | All possible programs, physical heap traces, hostile allocators or actual process behaviors in unmodeled environments. |
| Representative decoded histories | The same emitted image is compared against independent source and modeled transport/byte observations for a bounded set of representative inputs and response schedules. | Exhaustive proof for every input file/stream or universal compiler refinement. |
| Controlled Linux observation | The exact model-gated image executes selected ordinary or fixed scratch inputs; return and permitted observable effects are checked according to that fixture. | A real trace of every allocator decision, all possible short writes, arbitrary host inputs or production assurance. |
| Proof kernel/Lean | Tessera checks explicit dependent proofs; portable linear replay checks its supported certificates; Lean establishes properties of its own formal definitions. | A theorem in one of these systems does not by itself admit arbitrary Rable source or certify the Rust compiler, solver, Cranelift or operating system. |

These distinctions apply even when a test corpus is extensive. A proof-only
CLI success is not a native artifact. A physical regression of a fixed
fixture is not a build-time execution gate for general admitted sources.

## Verification and ordinary source

| Public route at baseline | Supported capability | Current boundary |
| --- | --- | --- |
| `verify FILE.rb`, ordinary `build FILE.rb` | Typed ordinary functions, checked integer arithmetic and control flow, bounded initialized aggregates, nonescaping supported internal references/slices, imported modules, nominal records and sums, finite generic specialization, Copy-value methods, static traits/bounds. Ordinary verification checks all functions. | Bounded type/layout/call profiles and explicit contracts; generic inference is restricted to known type witnesses and exact const shapes. Recursive layouts, arbitrary reference escape, dynamic dispatch and arbitrary mixed effectful/resource programs are not inferred or admitted by ordinary build. |
| `check-mir`, `generate-portable`, `check-portable`, `build-portable`, `build-linear` | Canonical typed MIR evidence and independent replay in the documented linear fragment; explicit proof artifacts and source binding. | Portable replay is restricted. Ordinary solver admission and separate explicit Tessera proof checking are not interchangeable. |
| `verify-resource` | Compositional abstract byte-owner contracts, including admitted move/borrow/return and failure branches. | Proof only; does not emit or execute a resource ELF. |
| `verify-sequence`, `verify-sequence-module` | Initialized typed sequence proof. The module route checks reachable calls from a closed main, including the supported owner transitions and scoped loans. | Proof only. Uncalled functions receive static checks, so they are not counted as executed histories. Unsupported/inconclusive proof is not admission. |
| `verify-byte-stdio`, `verify-line-stdio`, `verify-line-abi`, `verify-line-output`, `verify-stream-transition` | Proof of the supported pure callback, layout, output extent or transition relation for the selected input/output profile. | The proof path itself does not perform native I/O or publish an ELF. |

See the [language guide](guide.md), [CLI contracts](cli.md) and
[proof-only resource profile](bounded-resource-build-profile.md) for precise
type, contract and layout limits. The ordinary `validate` route can compare
MIR evaluation, independently decoded machine execution and a real process.
Ordinary executable validation is an explicit execution operation; do not
assume that every build route runs a generated program.

## Executable profile matrix

Unless labeled **candidate delta**, rows describe the published baseline.
Explicit build profiles require an unused output path. Unsupported proof,
source shape, layouts or comparison results fail rather than retrying an
unrelated profile.

| Route | Real admitted operation | Key bounds / exclusions | Machine evidence and build-time process |
| --- | --- | --- | --- |
| Ordinary `build` / `validate` | Native closed ordinary computation; reusable verified pure library algorithms, bounded call/record/array/slice examples. | Supported ordinary MIR and native ABI only; not arbitrary heap or OS effects. | Source admission and supported concrete MIR/decoded/native comparisons via `validate`; ordinary build is not a universal translation theorem. |
| `build --profile resource` | Closed standalone `Vec<u8>` graphs, explicit owner moves/cleanup, supported shared/exclusive borrowing and owner-valued function returns. | At most 4 live owners, 64 bytes per owner, 3 positive growth responses per expanded path; other bounded call/frame/event limits. No arbitrary allocators, external inputs, or general Drop. | Exact finite allocation-history comparison plus a controlled ordinary process at baseline. **Candidate delta:** model-only public build, retained non-executable image until same-image model gate and publication; separate fixed Linux examples remain. |
| `build --profile typed-sequence` | Native initialized Copy scalar or nonempty flat scalar-record vectors; nominal identity, explicit owner cleanup; nonmutating fresh-owner and Take/return helpers. One-frame `vec_try_pop`, `vec_try_replace`, or both, returning previous value or None. | 64 bytes per owner, finite constant capacity/index and bounded calls, at most 3 positive growth responses. No general nested/non-Copy elements, reference escapes or arbitrary mixing of mutation and calls. | Exact finite histories; nonmutating and one-kind mutation also run a controlled ordinary build-time process. One-frame mixed mutation build is model-only. **Candidate delta:** composed graphs with both stored operation kinds admit a separate model-only route; the composed one-kind mutation graph remains unsupported. |
| `build --profile text` | Closed `String`, `Vec<u8>`, `Vec<u16>`, checked consuming UTF-8 conversion with original-owner recovery on invalid bytes, read initialized bytes and execute supported owner-return helpers. | 64 bytes per owner, at most 3 positive growth choices, only bool/u8/u16/u64 Copy roles, bounded call depth/work. No whole-owner loans, general lifetime system or arbitrary dynamic element shapes in this route. | Complete bounded source/reference/byte/decoded allocation histories; public build does not execute its artifact. **Candidate delta:** `string_try_append(&mut dst, &src)` for distinct String holders, exact suffix, source/peer preservation, transactional growth and above-64-byte refusal; same-image model-only publication, separately fixed Linux growth/no-growth/refusal regressions. |
| `build --profile scoped-loan` | Closed acyclic direct shared/exclusive `Vec<T>` holder calls to Unit helpers with exact restoration of the original lender. Supported shared reads and exclusive storage updates. | 64-byte machine profile; at most 3 positive growth responses and bounded role/activation/stack budgets. One loan formal per helper at baseline; no escaping/stored references, forwarding, reborrows or arbitrary owner/value mixed ABI. | Complete and shorter histories compared on exact retained compiler image; no generated process at build time. **Candidate delta:** uniform two-loan helpers, distinct lender identities, ordered restoration of both; no mixed arities or unrestricted alias analysis. |
| `build --profile file-prefix` | Fixed read-only `input.txt` prefix acquisition, cleanup, ordinary verified helper on exact bytes. | 0..16-byte bound and overflow probe. Fixed relative path and trusted working directory. | Proof and representative decoded histories; controlled scratch input/exit comparison gates exact build. Does not read the user's runtime input during compilation. |
| `build --profile file-fold` | Acquire fixed `input.txt`, close/release, fold verified pure `init/step/finish` over exact chunks and return an application status. | Up to 4096 bytes, 16-byte chunks, flat Copy state (1..8 words), 0..127 application status, transport status separate. No caller path, arbitrary output or arbitrary effectful callback. | Proof plus representative sampled source/decoded histories; no generated process or real runtime-file access during compilation. Fixed Linux acquisition/fold fixtures are separate. |
| `build --profile heap-map` | Allocator-backed one-frame legacy `HashMap<u64,u64>` and explicit bool/u8/i16/u64 typed maps with literal create/reserve/put/get/remove/move/drop with exact initialized slots and explicit cleanup. | 0/2/4/8/16/32/64/128/256/512/1024/2048/4096 slots, exact minimum source tier, two live owners, 64 operations/three positive reserves through 256 slots and sparse 16 operations/two positive reserves above 256; typed only 0/2/4/8 slots with 64 operations/three positive reserves and byte-domain u64 status/u8 payload or literal return; no arbitrary branching, generic key laws or borrowed iterators. | Source/reference/byte-footprint/decoded complete and shorter finite histories on one retained original, no generated process during compilation. |
| `build --profile heap-set` | One-frame exact typed `HashSet<K>`, independently checked neutral zero lanes, read-only duplicate insertion, typed membership/removal/store status, explicit move/drop. | bool/u8/i16/u64 keys, 0/2/4/8 slots, two live owners, three positive reserve sites, 64 operations, Bool or byte-domain u64 return. No Map/Set mixing or generic traits/borrowed iterators. | All source/reference/byte/decoder complete and shorter histories on one retained original; no generated process during build. Two fixed private Linux normal observations are separate; allocation denial remains modeled. |
| **Candidate-only:** `build --profile file-report` | Same acquisition/fold plus pure `fold_report(State)` and exact final stdout byte sequence. If acquisition fails, no formatter/output. | Fixed 4096-byte file, up to 16 output bytes, write one byte at a time; terminal output failure returns 136, already delivered prefix may remain. | Proof and representative sampled decoded histories, including each first write failure position for largest observed report extent. No build-time generated process or runtime input access. One separate retained fixed Linux fixture covered absent/empty/17/257/4096/4097-byte inputs and initial stdout denial; partial output failures remain modeled. |
| `build-byte-stdio`, `build-line-stdio`, `build-line-report` | Real stdin byte or one LF-framed line processed by ordinary verified callbacks, optionally real stdout. | One byte, or at most 16 stored line bytes and 17 completed reads; one-line report up to 16 stdout bytes with reserved write-failure exit 255. No arbitrary I/O composition. | Profile-specific decoded/controlled native corpus on exact artifact before publication. |
| `build-stream-report` | Stateful native stdin/stdout stream; verified pure initializer/transition/formatting, carry state across completed lines and commit it only after completed output. | At most 32 line attempts, each at most 16 input/output bytes; distinct source outcome and process stop (0..6); bounded typed state/ABI. | Profile-specific model and controlled Linux corpus, without C/Python application adapters. Not unbounded streaming or a general event/effect runtime. |
| `build-object`, scalar object, and corresponding linear object commands | Verified freestanding or scalar transport object; supported ordinary instructions without OS startup wrapper. | Only documented low-level ABI; no general heap, interrupts, scheduler, device layer, or arbitrary operating-system calls. | Hosted object/reference checks and a separate fixed verified journal QEMU component boot with assembly bootstrap; no general Rable bootloader/OS or hardware certification. |

The supported profile names are the actual specific commands in each
revision's help; **automatic profile selection is not part of the published baseline or either
candidate interface**. A future planner must choose a single checked
whole-source route, reject ambiguous/unsupported programs and never silently
combine the independently admitted effects. Automatic selection would reduce
the user's routing burden, not by itself expand what programs can compile.

Details: [resource](bounded-resource-build-profile.md), [typed sequences](bounded-typed-sequence-build-profile.md),
[Text](bounded-text-build-profile.md), [file-prefix](file-prefix-driver-design.md),
[stream](bounded-stream-public-acceptance.md), [freestanding](freestanding-design.md),
[guest evidence](freestanding-guest-observation.md). Candidate-only detailed
file-report and append evidence lives with the integration candidate; it
must not be treated as baseline support.

## Programs that show the boundary

Choose each command's documented trusted environment and a fresh output.
These are representative examples, not proof by example of an unrestricted
language.

- [Ordinary map](../library/bounded_map_example.rb): exact fixed-capacity
  associative insertion, replacement, lookup and removal; native and
  independent scalar-object checks. `BoundedMap<T,N>` uses initialized
  inline key/value arrays with at most 8 u64 keys, unique active-prefix
  entries and a linear search, not a hash table or dynamically grown heap.
- [Bounded deque](../library/bounded_deque_example.rb) and
  [measurement report](guide.md#measurement-report-a-composed-executable):
  reusable inline collections and exact typed results; distinguish the
  proof-only [record-valued deque](../library/record_deque_example.rb)
  from the observed native scalar examples.
- [Moved owners](../examples/closed-resource/moved-owners.rb),
  [typed record sequences](../examples/closed-typed-sequence/distinct-records.rb)
  and [value replacement+pop](../examples/closed-typed-sequence/mixed-status.rb):
  real heap-backed closed graphs, but different profile routes.
- [Fixed file fold](../examples/bounded-file-fold/): read a real binary
  file in one ELF, close all resources, compute its checksum. The candidate
  example in `examples/bounded-file-report/` additionally emits the exact
  bounded checksum text from a source formatter.
- [Temperature stream](temperature-stream-profile-example.md): a single
  standalone ELF processes multiple actual measurement lines and remembers
  the alarm state across lines; fixed transport limits still apply.
- [Journal guest](freestanding-guest-observation.md): a fixed verified
  bounded component executed with an independent assembly bootstrap in
  an isolated emulated guest, not a native Rable OS.

**Candidate-only library milestone:** `library/slice_cursor.rb` adds a
pure `next<T>(view: &[T], position: u64) -> Option<SliceItem<T>>` for shared
scalar slices of up to 64 logical elements. It returns an exact copied
value and next offset, or None when exhausted; the caller resupplies the
same view. Source proof/reference and actual decoded fixed-image
comparisons are present at the candidate revision. It does not store a
reference, establish an iterator lifetime, or provide a general
`Iterator` implementation, heap-vector traversal or mutating iterator.

**Following standard-library candidate:** The [scalar UTF-8 window](utf8-window-scalar.md)
adds `utf8_window_decode([u8;4], used)` to the existing pure boundary test.
It recovers the exact Unicode scalar value and width for a complete first
scalar, distinguishes incomplete/empty/malformed/outside-extent outcomes,
and leaves inactive or later bytes irrelevant. Isolated source contracts,
independent standard-library Unicode oracles and fixed decoded machine
checks completed. This is not a borrowed or owned String iterator,
Unicode normalization or streaming I/O implementation.

The [associative collection models](associative-owned-collections-design.md)
add pure four-slot `HashMapModel` and a `HashSetModel` facade with exact
`u64` keys and `u64` Copy values (set payload neutral), logical capacity
0..4, checked collision placement, lookup/replacement, remove, snapshot
cursor and modeled growth. A denied or invalid growth preserves every old
initialized field; strict successful growth preserves the precise
key/value relation across fresh placement. Isolated source proof/reference
checks cover 540 map histories, 181 set histories and rejected false
contracts. A fixed emitted ordinary ELF test compares 30 independently
packed observation cells (63 bits) from both actual modules against MIR
and the decoded machine, with no generated process. Lookup is deliberately
linear scan and storage is initialized inline Copy backing, not dynamically
allocated storage, generic key-law admission or a heap allocator. Allocation
availability is an explicit model input, not a physical allocation response.
No new executable ownership profile is introduced here.

The separate `dynamic_map_reference` in the semantics crate models a
logical dynamically sized `u64` map backed by initialized slots, with a
bounded simulation horizon, distinct owner/backing/loan identities,
transactional allocation answers, move/drop, shared/exclusive loans and
a shared cursor bound to its exact originating store and live loan.
Denied growth preserves the prior map and all peers; successful growth
uses fresh backing and retires the old allocation identity exactly once.
Five isolated Rust semantic tests cover 32 complete allocation-choice
vectors, growth, collisions and negative authority/frame cases. The
independent Lean placement-trace model has 16 axiom-audited theorem reports;
it proves exact counts for accepted placements, not a refinement of the
Rust model or a target allocator. This is not a native heap implementation,
a generic key/hash law admission, a Rable source `HashMap<K,V>`, a native
borrowed iterator or a public executable build profile.

## Functional work still needed before the intended MVP

1. **Unified ordinary/effectful composition.** A verified ordinary function
   should be usable within resource/collection/file/stream operations without
   requiring a new fixed driver for each combination. Expand the checked
   effect, ownership and machine representation together. Demonstrate a
   native program that opens an explicitly supported input with typed
   failures, transforms variable-sized data using heap-backed collections,
   emits output, and closes/drops resources on every path. General filesystem,
   networking, concurrency and arbitrary OS behavior are not current
   capabilities; scope them explicitly rather than counting a fixed profile
   as a general API.
2. **General ownership and collections.** Connect the supported typed
   resource, mutation, text and loan graphs where their proofs and native
   ABI genuinely compose. Extend initialization/move/drop and lifetimes
   across ordinary control flow and aggregate ownership without weakening
   rejection. Expand the initial bounded u64/u64 heap-map candidate to generic heap-backed
   `HashMap<K,V>` and `HashSet<T>` with
   explicit admissible key/value shapes and equality/hash semantics, checked
   membership/uniqueness, exact update/removal, resize/rehash and allocation
   failure preserving the prior collection. The inline map/set and dynamic
   logical owner models establish an initial
   semantic contract, not the heap-backed ownership, generic equality/hash
   laws, borrowed iteration or native allocation gate.
3. **Borrowed iteration and lifetimes.** Advance the copied-value cursor
   toward real borrowed collection iterators with explicit lender identity,
   validity and scope, disallow stale use after mutation or reallocation,
   prove exhaustion/progress and preserve unaffected elements. Shared
   iteration and restricted exclusive traversal should each have their own
   admitted source and native tests; no reference may escape a holder's
   lifetime. General lifetime inference and iterator traits remain separate.
4. **Practical platform boundary.** Improve documented low-level
   representations, freestanding allocation/storage interfaces and hosted
   I/O with checked error/effect semantics. Establish reproducible native
   behavior of the representative systems artifact; separately test any
   claimed guest/platform behavior. A relocatable object, bounded guest
   component or a fixed I/O adapter is not a verified OS.
5. **MVP acceptance and release.** Re-run proof, negative, independent
   semantic/model and real-program checks for the exact integrated revision.
   Build the release package reproducibly in the documented environment,
   verify it outside the checkout, then complete functional acceptance and
   the separate hardening gate. Do not equate lines of code, passing CI or
   a percentage estimate with those gates.

## Security scope

Use trusted code, proof artifacts, tooling, binaries and working
directories. Rable has no comprehensive independent security audit; it is
not an adversarial sandbox, production certification, universal machine
correctness theorem or guarantee that a program meets unstated intent.
See [security policy](../../.github/SECURITY.md). Profile-specific sampled
comparison and fixed physical observations are intentionally described
separately throughout this matrix.
