# Own x86-64 backend, first private O0 checkpoint

## Goal and scope

Rable should eventually compile its own language using a Rable-written native
backend rather than depend on Cranelift. The original implementation of this
new O0 path is clean-room Rust in the existing codegen project: straightforward
instruction selection, deterministic stack placement and exact ELF emission.
It is not yet a self-hosted compiler, an optimizing backend or a replacement
for any existing public `build` profile. The existing Cranelift dependency
remains in the workspace; only the new emission route is independent from it.
The existing backend is an independent differential comparator, not a fallback.

The first checkpoint accepts just one retained verified, total, parameterless
ordinary `main` returning `u64` or `bool`, with locals of those same scalar
types. No nontrivial entry precondition is admitted. No external source graph,
foreign/external calls, recursive calls, even internal helper calls, allocation,
references, records, arrays, heap, effects, I/O, arbitrary syscalls, enums,
other integer widths, generic ABI or module loading are admitted here. The
ordinary verifier may accept a program outside this subset; the O0 backend
must refuse it rather than silently switch to the existing backend.

## Layers and ownership boundaries

1. **Artifact admission (`o0/mod.rs`).** Receive only the actual immutable
   `VerifiedProgram`, with its exact MIR and proof-owned numbered checks.
   Check the source-level shape, closed entry, bounded locals, blocks and
   statements. The completed candidate retains the source program and exact
   output data. The candidate cannot accept user-supplied code bytes and is
   never allowed to write or launch an executable.
2. **Typed lowering (`o0/lower.rs`, and ABI layout module).** Traverse actual
   MIR block/local identities, distinguish values by declared type, preserve
   the original acyclic CFG, allocate stable stack slots for locals and bounded
   temporaries. First planned operations are boolean/unsigned scalar
   constants and locals, checked add/subtract/multiply, selected scalar
   comparisons/logical operators, local assignment, branch/goto and return.
   Exact supported operators are enumerated by the lowering implementation.
   All unsupported operations fail closed; verified unreachable blocks may
   emit a trap without fabricating a result or proving dead checks. A runtime
   check may disappear only when its original function/check identity is
   proved by the actual token on that exact MIR. Machine arithmetic being
   finite-width does not by itself establish wrapping source semantics.
3. **Own assembler (`o0/asm.rs`).** Deterministically encode the selected x86-64
   instructions; resolve only locally created labels and explicit rel32
   fixups, refuse unbound/duplicate labels, invalid stack slots, overflows and
   unsupported registers/conditions. Use a simple RBP-based SysV stack frame,
   fixed aligned words and bounded scratch slots. No register allocator yet;
   RAX/RCX are caller-saved scratch and ordinary return uses RAX. Initial
   scalar values are canonical full register words (bool zero-extended). Narrow
   u8 metadata is reserved for a future explicit implementation, not admitted.
   This layer is not a general assembler and does not parse external assembly.
4. **Own image packer (`o0/elf.rs`).** Pack a static sectionless Linux x86-64
   ET_EXEC with one exact RX load image (base `0x400000`), a non-executable
   stack descriptor, fixed 176-byte prefix and checked 17-byte startup.
   Startup calls the raw-text `main` entry at offset zero, transfers full
   RAX to RDI, invokes `exit`, and traps if it returns. Neither this step nor
   the prior lowering uses Cranelift, an external assembler or linker.
   An independent structural reader rejects unexpected header, segment,
   extent, permission, displacement, entry and text discrepancies.
5. **Independent acceptance (`o0/validate.rs`).** Compare source MIR
   interpretation, exact own candidate decoded machine result and the old
   backend's decoded machine result over explicit finite fixtures. Keep
   full modeled return word distinct from Linux's low status byte; reject
   discrepancies even if the status byte agrees. Before comparing, require
   exact source/token binding and structural image validation. The independent
   model limits the whole ELF to 1 MiB, slightly narrower than the raw text
   capacity of 1 MiB. The sealed
   matched data token retains only the original candidate after checks; no
   host execution or general compiler correctness follows from its existence.

The test-only module declaration prevents a user-visible entry or alternative
public build fallback. Source-only component commits may contain isolated
files for parallel review; an integration candidate must combine all layers
and pass actual local/CI verification before reporting functionality.

## Acceptance and development sequence

- **O0-A: fixed scalar objects/images.** Produce genuine machine bytes from
  the simple verified MIR subset, not values precomputed by the host. Check
  deterministic full-byte image equality under repeated own emission;
  independent semantic/exact decoded results must match. Exercise constants
  with differing high bits, locals, branch directions, checked arithmetic,
  bool canonicalization, dead blocks, unsupported source types/operations,
  and negative header/text/source identity tests. No physical execution in
  this source/decoded checkpoint.
- **O0-B: controlled native observation.** Separate explicit acceptance for
  fixed harmless programs, same retained original image after its full
  preflight. Compare normal physical low-byte statuses, preserve higher
  return bits only as model evidence. Do not imply arbitrary ELF admission.
- **O0-C: widen ordinary coverage.** Add calls using an exact checked ABI,
  signed arithmetic and all native integer widths, record/sum/array layouts,
  explicit memory/ownership calling convention, remaining control-flow
  features and traps; every addition needs independent finite comparisons.
  The existing public Cranelift path remains available separately while the
  new backend grows, not as a hidden fallback.
- **O0-D: Rable-written backend.** Port instruction encoding, labels,
  relocations, stack layout/lowering and image writer into Rable using the
  actual language and appropriate verified data/I/O composition. Compare the
  Rable implementation to the Rust O0 and independent verifier/model using
  the same documented source subset. The previous narrow mini-language
  compiler is a useful rehearsal, not proof of Rable self-hosting.
- **Bootstrap:** stage0 builds stage1 with its own backend; stage1 builds the
  actual compiler source into stage2, with semantic equivalence, deterministic
  output under the pinned environment and independent proof/translation
  validation. Grow the supported source subset until it covers the compiler's
  own implementation instead of claiming self-hosting from the small O0-A
  gate. O1/O2/O3 optimization comes after stable O0 semantics and an explicit
  equivalence obligation for every transforming pass.

No third-party compiler source is consulted. Existing Rable IR, semantics,
formal proof and codegen may be used for compatibility and differential
comparison, with this own native emission path implemented from scratch.

## Full replacement is a parity gate, not the private scalar experiment

**Current local evidence:** O0-A's first acyclic `u64`/`bool` checkpoint at
`3dadc571` passed 19 targeted tests and strict formatting/Clippy. Actual
own-emitted instructions matched the original verified MIR and the existing
backend for eight fixed scalar sources, including full 298 versus low status
42, `u64::MAX`, and distinct equal-result programs. The separate fixed native smoke at `7f1ebc4d` also passed its original
same-image preflight and exactly eight controlled Linux runs, normal exit
bytes `[42, 42, 255, 42, 42, 42, 1, 0]`. All original inode/byte checks and
mode restoration passed; no baseline image ran. The full values remain
model evidence, not wider physical process observations. This is a private
bounded foundation, not complete O0, a replacement for the default, or a
public CLI. No additional host execution is implied by integrating the smoke.

The completion criterion for replacing Cranelift is **every currently admitted
native Rable source and every existing public native route has an own O0
implementation** that preserves the route's exact verified scope. An old
rejection is not an excuse to widen admission, and an old accepted program
must not become unsupported simply to claim parity. Inventory the actual
public entry points and all private runtime/object builders feeding those
routes; update this inventory whenever a new route lands before cutover.
The detailed implementation inventory and parity matrix is maintained in
[own-o0-cranelift-parity.md](own-o0-cranelift-parity.md).

| Required parity area | Existing behavior that must remain available |
| --- | --- |
| Ordinary `build`, `build-linear`, `build-portable`, `run`, `validate` | Existing typed MIR contracts, all accepted scalar widths/signedness, checks/traps, arithmetic and finite words, short circuit, branches, verified loops, calls and return ABI, modules/nominal identity and Copy aggregate/ref/slice layouts. Preserve proof-bound entry and artifact validation. |
| `build-object` closed and scalar external ABI | Relocatable ELF64 objects, exact exports/imports/relocations, ordinary aggregate and scalar transport, parameter/result canonicalization, rejected inputs and status/value pair; freestanding entry without Linux process wrapper. Preserve no-clobber publication and independent object validation. |
| `build --profile resource`, `typed-sequence`, `text`, `scoped-loan` | Resource CFG and ownership, nominal typed element layouts, exact allocation/denial histories, moves/call returns/loans/drop, independent peers, UTF-8 conversion and append, pop/replace and composed operations, cleanup. Existing proof-gated variants have no hidden profile substitution. |
| `build --profile heap-map`, `heap-set` | Dynamic heap table storage, every admitted type/tier and shape, exact collisions/rehash/delete/replace/duplicate behavior, ownership/denial and any admitted scoped cursors. Keep the existing per-tier bounds and independent memory traces. |
| Hosted stdin/stream and file routes | `build-byte-stdio`, line stdio/report, stream report, byte-buffer and stream/bulk-loop APIs; file-prefix/fold/report and file-buffer paths. Preserve separate verified I/O admission, source-bound calls, partial read/write, EOF, overflow, no-clobber and exact descriptor/backing ownership/cleanup. Do not silently use a generic unverified host I/O layer. |
| Common emission, linking and runtime artifacts | Own instruction emitter for every Rable-generated body and wrapper, exact fixed startup, all existing relocatable/direct-call/static-link formats, runtime imports and ABI, no new memory or arbitrary syscall authority. Maintain native file permissions, atomic/no-clobber behavior, CLI status/report/JSON compatibility and the proven freestanding/runtime package demonstrations. |

Before switching any public route, maintain a reviewable row for the old and
new source/proof/ABI coverage, including tests deliberately rejected by the
original. Run deterministic source/MIR and independent decoded-machine
comparisons against each route's original, not just status-code equality.
For resource/effect routes compare the complete bounded histories, typed
values, actual decoded calls and result stores, ownership and raw I/O effects.
For portable/freestanding routes also compare artifact format, symbol and
relocation semantics. When controlled actual execution is separately accepted,
retain exactly modeled inputs/images and compare the concrete observations.
Keep full proofs, all existing tests and release/package checks as part of the
cutover, not just the new private subset tests.

A development-only differential environment may build both backends during
this work, but the eventual own backend path must have **no fallback** to
Cranelift, whether explicit or automatic. Only after every row is accepted
can we switch the default and remove the old emitter, all `cranelift-*` direct
and transitive Cargo dependencies/features/build paths and remaining native
callers of the old code. Confirm the full clean locked/offline workspace and
package builds without those dependencies, repeat the complete CI/regression,
independent model and release smoke corpus, and check reproducibility and all
existing target/ABI routes. Reject unsupported input honestly. Separately
track any still externally built runtime/object support on the path to a
fully self-hosted toolchain; eliminating Cranelift for Rable emission does
not alone establish a self-hosted runtime or proof checker.
