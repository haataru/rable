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
