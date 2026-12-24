# Observed freestanding x86-64 ABI behavior

This describes the current pinned Cranelift 0.116.1 backend only. It is an
evidence note and an external-integration contract, not a proof of machine
execution in arbitrary operating-system contexts.

## Current object and caller contract

- Target: `x86_64-unknown-none-elf`, explicit System V integer calling
  convention. The emitted artifact is little-endian x86-64 ELF64 ET_REL,
  not a process or boot image. Exactly one global text export,
  `rable_entry`, exists. The backend checks serialized symbols and
  relocations for unresolved imports, weak symbols and dynamic runtime
  sections before publication. Link placement and relocation remain the
  embedding caller's responsibility.
- The selected entry is explicitly total and verified, has no external
  parameters, returns an integer, bool or Unit, and accepts only empty or
  literal-true preconditions. Its scalar result uses canonical 64-bit RAX:
  signed sign-extension, unsigned zero-extension, bool 0/1 or Unit zero.
  Private helpers can use register and stack argument words and an internal
  result pointer when supported; these are not public ABI promises.
- Provide a valid, mapped, suitably sized sequentially owned stack. Under
  System V the caller aligns RSP to 16 bytes immediately before CALL
  (therefore the callee initially sees RSP congruent to 8 mod 16).
  Expect normal System V register preservation; do not call as an
  interrupt handler or assume it preserves all architectural state.
- The backend deliberately does not install a runtime stack limit, stack
  switching machinery, guard-page probing, asynchronous unwind support,
  or an interrupt/exception policy. The default pinned Cranelift flags
  include `is_pic=false`, `enable_probestack=false`,
  `preserve_frame_pointers=false`, and `unwind_info=true`.
  Unwind-related codegen metadata is not a guarantee of correct unwinding
  in an embedding environment. Reserve/precommit the necessary writable
  stack yourself; the object is not guaranteed to grow a guard-paged stack.
- Rable limits directly allocated native aggregate slots to 256 KiB per
  function. It rejects a reachable call-chain estimate above 2 MiB, computed
  by adding each Cranelift reported machine frame size, 256 bytes allowance,
  and the maximum child chain in the acyclic graph. This is a conservative
  compiler resource budget, not an exact measurement of caller requirements,
  a proof of the absence of hardware stack faults, or an OS-supplied stack.
  The caller also needs its own stack reserve.
- No explicit red-zone configuration or proof is supplied. The representative
  objects below allocate storage by lowering RSP before using it. That is an
  observation of those objects and of the inspected pinned x64 frame-layout
  implementation, not a project-wide red-zone-free guarantee. Until target
  restrictions and validated disassembly establish otherwise, an embedder
  must honor the platform ABI stack/red-zone assumptions and cannot treat
  these objects as automatically interrupt-safe.

## Independently hosted observations

Run:

```sh
cargo test -p rable-codegen --test freestanding_abi -- --nocapture
```

The test emits two separately verified objects for i64 and u64, using three
nested functions with eight integer words across each internal call. A
64-byte local array forces frame storage; live parameters across the nested
helper call force use of callee-saved registers. The hosted assembly harness
is assembled and linked separately using GNU binutils, so it is not part of
Rable object code, and its Linux exit syscall belongs exclusively to the
harness.

For the pinned backend, `readelf` and `nm` reported ET_REL ELF64, a sole
`rable_entry` global definition, no unresolved symbols, and none of the
tested dynamic runtime sections. `objdump -dr` showed local call
relocations and this shape for both signed and unsigned fixtures:

| Function | Observed additional RSP allocation after saved RBP | Notes |
| --- | ---: | --- |
| leaf helper | 64 B | eight array words, positive offsets from RSP |
| relay helper | 96 B | two stack argument words, spills and saved RBX/R12–R15 |
| exported entry | 16 B | two outgoing stack argument words |

Each sampled function first pushes RBP and each allocation is a multiple of
16 bytes, producing aligned nested call sites. Leaf and relay incoming stack
words are read at positive offsets from RBP. The deepest observed sample
consumes 224 bytes from harness RSP immediately before CALL, including the
three return addresses and three saved RBP words. That number is for this
particular fixture only.

The host then calls each entry three times, with exact caller stack pointer
and stack-cell canaries, nonvolatile RBX, RBP, R12, R13, R14 and R15 values,
and checks the complete 64-bit RAX result on every invocation. Both signed
`0x8000000000000001` and unsigned `0xffffffffffffffff` passed. This is
concrete ABI evidence, not exhaustive translation validation, proof of
preservation on every possible path, or evidence of bare-metal boot.

## Possible next milestone: checked scalar input boundary (design only)

Keep the existing closed entry ABI unchanged. Introduce a separate,
explicitly opted-in scalar-only entry mode if desired:

1. Limit the first version to a small fixed number of transported 64-bit
   scalar words with a defined System V signature, with no pointers, slices,
   aggregates, references or host memory supplied by callers.
2. Before reaching the verified body, validate canonical input
   representation: bool exactly 0 or 1, narrow signed values exactly their
   sign-extended representation, narrow unsigned exactly zero-extended.
   Reject all noncanonical forms rather than silently truncating. Full-width
   scalar words are interpreted by their declared signedness.
3. Prove the wrapper establishes every callee type bound and precondition.
   For an initial version permit only empty/literal-true requirements.
   Later support a small explicitly checked executable contract subset,
   with separately verified definedness and deterministic failure. Do not
   accept unchecked mathematical assumptions from external callers.
4. Define a caller-visible status and full-width result without aliasable
   memory. A possible future System V two-word scalar result (status and
   canonical value) needs its own ABI specification and actual host/model
   validation before adoption; status and result values on failure must be
   unambiguous. Do not reuse the existing one-word closed ABI silently.
5. Verify the input wrapper independently, keep generated/internal names
   unexported, and test valid canonical boundary values and ordinary invalid
   arguments without ever reaching the admitted body on failed checks.
   Machine/host observations should cover full-width signed and unsigned
   values, booleans, stack alignment, and callee-saved registers. Explicitly
   retain the limits of the freestanding object environment.

This proposal changes neither current exported signatures nor the set of
accepted inputs. The typed kernel, verifier, Cranelift, linker, and platform
assumptions continue to require independent scrutiny.
