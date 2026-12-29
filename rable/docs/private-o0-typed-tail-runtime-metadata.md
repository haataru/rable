# Exact original typed-tail runtime correspondence preparation

This source-only audit candidate is rooted in 6d0df2ac. It changes no
normal model-report authority and does not add a relocation binder yet:
the actual exact object metadata for this runtime mode has not been
observed. The previously accepted plain Vector/scalar buffer binder
and the distinct File runtime must remain unchanged.

Source audit: compile_mutation_runtime(Mixed) compiles exactly the
existing embedded linux-buffer.rs with the pinned Rust compiler,
opt-level 2, panic=abort, static relocation model, and the sole
rable_buffer_typed_tail configuration. The original eight exports
and one additional rable_buffer_truncate_tail export are validated
against the closed ET_REL catalog. The extra source operation performs
a bounded tail transaction through the existing Buffer private fields;
the typed-tail mode does not change the source Buffer/State declarations
or State initializer. This does not establish that the emitted object's
actual symbol inventory, layout, code or relocation field contexts
equal those of the plain runtime. In particular no typed-tail count,
section ID, mangled symbol or machine field is guessed from the
previous plain-mode observations.

## Mandatory independent evidence before implementation

Run exactly this opt-in metadata-only test under the assigned guard:

cargo +1.100.1 test --locked -p rable-codegen --no-default-features --features own-o0-typed-mutation-model --lib -- o0::typed_tail_runtime_metadata::exact_fixed_typed_tail_runtime_metadata_no_launch --exact --ignored --nocapture --test-threads=1

The test compiles only the exact existing compiler-owned mixed runtime
object, parses the returned in-memory ET_REL, and records each actual
symbol/section, definition extent, raw relocation kind/offset/target,
explicit addend, exact encoded context and initialized data bytes.
It creates no linked image, generated executable, external input or
process launch. Do not select any other ignored test or claim the
diagnostic as linked model evidence.

## Narrow subsequent binder plan

- Introduce a private explicit fixed-buffer mode selector for only
  the already admitted plain and actual typed-tail catalogs. Plain and
  scalar callers retain the original eight-export exact path and
  original byte-IO correspondence. Typed-tail admits exactly the nine
  observed exports, no extra runtime modes or caller-provided object.
- Independently verify all original actual text sections, whole symbol
  extents, exact local STATE anchor/initializer and original unwind
  reference inventory from the metadata, not from assumptions about
  repr(Rust). If any unexpected data, BSS or other allocated sections,
  local functions, relocations or instruction contexts occur, stop at
  the unsupported boundary until their exact semantics are reviewed.
- Reuse the already accepted independent ELF load-range mapping and
  checked relocation arithmetic only if the actual mode warrants it.
  For each observed original field independently validate its precise
  instruction context, explicit target/addend, unique nonoverlap and
  zero original field. Compute the exact linked value using the actual
  relocation class and field address, compare every unchanged original
  instruction byte and validate loader-visible initial data/permissions.
  The source/caller/startup and full independent model histories remain
  separate mandatory checks. Unwind metadata remains nonexecuted,
  with original references and linked read-only placement accounted
  for, not a full CIE/FDE rewrite equivalence claim.
- Exact negative tests must reject plain object substituted for typed
  tail (and the reverse), altered/unknown or overlapping relocation
  fields, wrong target or in-range field addend, changed original
  initialized data, altered linked runtime code and STATE initializer,
  spoofed writable-segment mapping/permissions/BSS and wrong caller or
  startup. Keep the existing plain/scalar and legacy mutation no-launch
  regressions. Only then may a report add actual mode correspondence
  facts; immutable artifact promotion is a separate task.

No build, linked model admission, generated execution, publication or
runtime correspondence claim has been made by this source-only audit.
