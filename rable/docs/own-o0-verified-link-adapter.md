# Own O0 verified link adapter (private data-only)

This is an incremental bridge, not an accepted executable emitter, linker,
public backend selector, or Cranelift removal milestone. The old native
linker and buffer runtime remain unchanged.

## Exact object roles

- An already checked selected scalar object (all integer widths, Bool,
  register/stack transport) can be represented as the same original wrapper
  and local function, with its one actual bound E8 displacement restored as
  `R_X86_64_PC32` RELA at opcode+1, addend -4. Reapplying that local relocation
  must recover the retained own-emitted text byte for byte. The only export
  is the existing `rable_entry_scalar`; local helper is `rable_fn_<original
  MIR index>`. The wrapper's dual result is status RAX/value RDX, not an
  ordinary single-word ABI. Exact typed metadata and borrowed proof identity
  are retained. The existing freestanding validator still accepts only its
  expected sole export and no unresolved symbols. A future nested global-ID
  wrapper format is catalogued but not admitted by this adapter.
- The first fixed canonical mixed resource graph is independently lowered
  to its same existing one-frame role plan using both retained proofs. Exact
  stored/reachable operations derive a relocation inventory, including distinct
  Cap and Grow at the reserve site. The only undefined names permitted here
  are the existing fixed `rable_buffer_new`, `rable_buffer_grow`,
  `rable_buffer_push`, `rable_buffer_len`, `rable_buffer_cap`,
  `rable_buffer_release`, and `rable_entry_scalar`. The base runtime's other
  known operations are explicitly catalogued but rejected absent a source
  role. Runtime handles and signed error/return words are distinct retained
  wire roles; the caller must still establish exact source ownership and
  scalar type at the actual machine call. No pointer import, external symbol
  string, or extra export is accepted. `rable_main` is sole definition.
- The input to the pending resource object formatter is **not** an admitted
  machine program: its exact source call catalog, offsets, placeholders,
  signatures and symbols must pass, but the code around those calls could
  still be wrong. The synthetic placeholder-only unit test intentionally
  traps and is never executed. It tests serialization only.

## Required handoff, not yet performed

1. Resource emitter provides exact role-owned native text, frame/slot and
   call/result/guard sidecar, including both Cap and Grow and the ordinary
   checked companion's full return status/value handling. Bind actual machine
   call bytes to every retained source role and exact proof; no fallback.
2. The current mixed fixture's ordinary root `score` calls `rate`; the
   selected-width checked-object adapter presently supports noncalling bodies.
   Extend the proof-bound all-width selected closure with exact local
   relocations before substituting the actual fixture companion. Do not copy
   or inline the other source by hand, or rewrite the admitted fixture.
3. Preserve the existing compiler-owned `compile_buffer_runtime(false,false)`
   output and `buffer_link::validate_object` policy. Do not substitute a new
   runtime implementation or external object provider. Existing fixed startup
   and `link_parts_inner` are still the temporary link pipeline dependency.
   Give it only exact admitted object bytes after separate approval of the
   fixed test gate.
4. Keep retained original file identity and image binding. Existing
   `bind_ordinary_functions` must inspect the exact local call relocation in
   the original object and verify resolved linked entry/bytes, and
   `bind_mixed_direct_call` must bind the actual caller to that wrapper. The
   returned expected ordinary graph is a data seam for these unchanged
   binders, not permission to bypass them.
5. Keep existing `Captured` role inventory and
   `model_closed_canonical_resource_elf_checked` observer, verify all retained
   complete/short allocation histories against the existing independent
   canonical resource source comparison, including status/errors, ownership,
   data, and result. A linker success alone is not equivalence. Generated
   host execution/publication and switching default backend remain separate
   decisions.
6. Later expand exact symbol/relocation and role catalogs for typed storage,
   collections, file/stdio, multi-frame/multi-root companion, and freestanding
   ABIs with their existing per-profile models. Do not declare Cranelift
   independent from this one format adapter: current ordinary/resource route,
   object parser dependency, external assembler/linker, runtime toolchain,
   and every emission API still need the complete parity/cutover gate in
   `own-o0-cranelift-parity.md`.
