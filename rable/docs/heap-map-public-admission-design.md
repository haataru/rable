# Planned model-only public heap-map admission

Status: explicit public candidate source implementation, still requiring
integrated model acceptance and separately approved fixed native gates
before publication to main. The new build path performs model-only
publication; fixed native launch authority remains test-only.
No general HashMap or host allocator correctness claim.

## Proposed route

```text
rable build FILE.rb --profile heap-map -o OUTPUT
```

Only explicit profile selection, Linux x86-64, a standalone source, and an
explicit distinct output. The current ordinary, resource, typed-sequence,
scoped-loan, text and file profiles remain unchanged, with no fallback or
automatic promotion. In particular a generic HashMap source rejected in an
older route must remain rejected. The scope is the exact graph in
[heap-map-private-profile.md](heap-map-private-profile.md): u64/u64 Copy keys
and values, one straight-line verified main, literal operands, 0/2/4/8/16/32/64/128/256 slot
capacity, exact minimum source-selected runtime tier, no more than two simultaneously live owners, three positive
reserve sites, direct call borrows only, explicit move/drop. No generic key,
escaping borrow, implicit allocation, arbitrary host effect or branching.

The front end reads the exact one source snapshot through the existing
standalone-reader boundary (regular UTF-8 file, canonical source identity).
Do not reopen or reparse a different version to emit. Bind the input snapshot
exactly by byte equality to the sealed graph. Reject output equal to input or
any existing file/symlink, including dangling links. Reject implicit output,
duplicate profile selection and unsupported platform before emission.

## Sealed stages

1. `prepare_source(source)` in the same gate module is the common pure seam.
   Verify the exact source once and derive K from that graph. Require all
   2^(K+1)-1 schedules of lengths 0..K, using each exact proof history once.
   Independently evaluate the graph through the semantic Store, check every
   source site, operation result, live/backing/loan identity frontier and
   initialized table lane against the proof, both completion/return domain
   and missing response. Reconstruct the reference return field from its
   actual result locals. Complete full schedules cannot stop for missing
   allocator response. The fixed fixture path delegates to this seam then
   **additionally** checks its own independent literal expectations
   (full outcomes, shorter outcome, response consumption).
2. Compile exactly that sealed `VerifiedHeapMap` via the existing isolated
   runtime and private emitter. No user-supplied runtime, tool arguments,
   output assembler, pointer input or caller-constructed graph. Do not copy
   the fixture gate or loosen its captured function/role/catalog checks.
3. Retain the emitted original ELF inside a fresh mode-0700 directory on
   the output's filesystem; mode 0400. Hold a read-only fd and the exact
   observed byte image (not just a hash). Check canonical path, regular file,
   dev/inode, mode, size, nlink=1, and bytes before and after each history.
   For every source-derived schedule use the existing independent decoder
   on that same image. Compare the exact finalized call targets, operations,
   argument roles, marker chronology, initialized 24-byte slots, old
   results, allocation/free chronology/footprint, owner and peer identities,
   full-width terminal argument or exact missing allocation boundary.
   The existing `compare_catalog`, `observe` and
   `compare_machine_history` are the gate; never substitute a weaker
   publication-only check or reuse fixture evidence on new source.
4. Only after all histories pass, produce a private consumed
   `ModelMatchedHeapMap` state with no public constructor. Its data includes
   the source-bound proof and original held image/descriptor plus an
   independently calculated report (K, full, shorter complete/incomplete and
   modeled exits). Do not expose a path or publish method on the unvalidated
   candidate; no execution capability belongs to either state.
5. On explicit output publish, recheck source identity and the retained
   image/fd/mode/bytes plus destination absence. Use the existing
   model-only publication pattern: change original to mode 0500 via its
   held file descriptor; recheck held and named inode and exact bytes/mode;
   same-filesystem hard-link atomically to the previously nonexistent
   output; no rename over an occupant, copying fallback, symlink following
   or re-emission after model validation. Keep the candidate private until
   the final successful link, then drop the private directory. If the
   destination races into existence, return failure and leave its bytes
   and inode untouched. If any identity/proof/decoder mismatch occurs,
   discard only private scratch. No generated process during compilation.

The route report must explicitly say that finite exact allocation-history
model validation was used and no generated ELF was executed during the build.
No success from unsupported, inconclusive, missing or tampered histories.
The output is a real image, but this gate is not proof of every behavior of
Linux or an independent security audit. It is not complete generic HashMap
support; no borrowed/map iterator or HashSet heap API is implied.

## Activation and acceptance

First require the existing private fixed-source decoder integration tests
(all 37 histories) and a separately approved exact fixed native fixture
after no-launch preflight. If the decoder cannot model a supported image,
leave the public route disabled, do not bypass the missing semantics.

After those gates, the public route implementation must use one reusable
production gate rather than duplicating proof/reference/byte-model code.
Only then add the exact help snapshot, explicit CLI action, public profile
docs and CI coverage. Preserve all existing tests and proof budgets.

Proposed exact no-launch regression tests:
- `candidate_heap_map_source_preparation_is_exact_and_non_fixture_specific`
  (registered private pure test in this checkpoint): independently different
  sources with K=0/1, exact result fields, full and incomplete histories,
  invalid effects/capacity/type, owner leaks and false contract rejected.
- `candidate_heap_map_model_only_publication_without_launch`: two additional
  non-fixture sources, K=0/1/2, collision/zero/stale/full and transfer; publish
  using the same gate as CLI, decode the published image again, compare exact
  original bytes/inode and every schedule. Do not launch the binary.
- `candidate_heap_map_rejects_bad_source_and_output_without_launch`: false
  contract, unsupported generic element/borrow/branch/effect, leak/double
  drop/use-after-move; zero output on each failure; existing regular/dangling
  output and source path remain untouched.
- `candidate_heap_map_rejects_changed_original_and_late_occupant`: after
  independent model match, replace identical bytes at new inode, alter
  bytes/mode, or create output immediately before publish; all reject
  without changing existing destination, and no generated process.
- Integration CLI tests must use an additional source not from fixed private
  fixtures, verify explicit `-o` and no fallback, inspect mode/ELF and exact
  report wording with no generated process; help test confirms activation
  only once production route is ready.
- Existing one-frame typed-sequence and composed resource/model-only
  publication and all older CLI profiles must remain unaffected.

The following files will need review at activation only:
`rable-codegen/src/heap_map_gate.rs`, `heap_map_fixture.rs`,
`buffer_link.rs`, existing codegen exports and the CLI's explicit build action,
snapshot reader and help. The public candidate enables only the model-only path; fixed native harness,
literal fixture assertions and their test authority remain test-only.
