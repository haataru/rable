# Proof-bound scalar StreamLoop fixed runtime correspondence

The normal opt-in scalar StreamLoop model still accepts only its original
verified canonical bound at most 64 and explicit finite abstract read /
reserve replies. The report alone retains no linked bytes. Its
private temporary linked image is now also subject to the same original
plain-buffer correspondence mechanism as the typed Vector model.

Both source routes call the exact same embedded compiler helper
`compile_buffer_runtime(false, false)`: same original runtime source, same
configuration, no File/UTF-8/bulk flags. The scalar model retains that
actual object from the existing compiler pipeline and passes its bytes to
the independent binder before and after the machine observation. The
source-only regression compares two actual complete ET_REL results of
that same configuration; metadata equality alone is insufficient.

The additional scalar byte-I/O object comes from the original fixed
`io_link::compile_runtime` route. Both text bodies (including unused write)
are independently compared without any text relocation masks. The two
original PC32 unwind references are checked against the exact section
anchors. No other original allocated data or relocation section is
admitted. The linked full function inventory, executable/data mapped
bytes, private STATE initializer (520 bytes), caller and exact startup
are checked. The expected plain-buffer/byte-IO count tuple is
(10 functions, 131 PC32 text, 16 absolute32, 18 signed absolute32,
520 STATE bytes, 10 original unwind references). Linked unwind rewriting,
padding, correctness of the Rust compiler/runtime semantics for arbitrary
programs, and full arbitrary image authority are not established.

The existing finite observational authority remains limited to the exact
selected model policy, including typed missing read. The separate immutable
linked-data API below exposes only data, not a path, runtime selection,
generated process, caller-supplied object bytes, or publication authority. FileBuffer
still has its separately bounded report API, but no linked runtime
correspondence or artifact authority; its FILES/static strings/switch
tables require a separate exact binding.

## Immutable linked data

The same explicit `own-o0-scalar-stream-model` feature additionally exposes
`compile_experimental_own_scalar_stream_linked(proof, policy)`, returning
`OwnO0ScalarStreamLinkedArtifact`. Both public entry points share one
checked candidate; the image observed by the selected exact source and
decoded model is the image returned as immutable bytes. The linked route
independently reads the whole held mode-0400 inode, checks the directory,
inode, byte identity and inventory again, then closes and removes its
private storage before yielding data. There is no separate link of a
"similar" executable.

The artifact separately retains the original borrowed proof identity,
complete policy including an unused response suffix, whole linked image
and final readback, both exact original support objects and their seals,
and the full source report / compared cutpoint count / runtime evidence.
Its `check_binding` rederives the exact source report and cutpoint
inventory with the original policy and verifies the own source-bound
caller, actual call targets, original startup and compiler-owned runtime
text and STATE correspondence against the same held bytes. The machine
cutpoint comparison was performed in the single construction gate; no
new generated process is used by this recheck. The byte getter is only
model data, not a NativeReady marker, executable publication mechanism
or authorization for different policies. Incomplete missing reads retain
a live owner and no ordinary returned result.

Regression: different independently parsed source names may yield the same
canonical whole image and value, but cannot confer another original
proof identity. A different bound can yield the same returned value yet
different code. Selecting a distinct policy can yield the same whole
image with an explicitly incomplete report. Private in-memory mutations
of both seals and data exercise exact caller/target/startup, runtime
objects, STATE and actual IO bytes; source replay rejects even mutually
changed source report and seal. No generated execution involved.

In the assigned guarded lane, use exact no-launch tests:

```sh
cargo +1.100.1 test --locked -p rable-codegen --features own-o0-scalar-stream-model --lib -- o0::implicit_stream_loop_link::owner_cutpoints::normal::exact_scalar_plain_buffer_and_byte_io_runtime_correspondence_no_launch --exact --nocapture --test-threads=1
cargo +1.100.1 test --locked -p rable-codegen --features own-o0-scalar-stream-model --lib -- o0::implicit_stream_loop_link::owner_cutpoints::normal::exact_scalar_stream_linked_artifact_rejects_detached_and_changed_evidence_no_launch --exact --nocapture --test-threads=1
cargo +1.100.1 test --locked -p rable-codegen --features own-o0-scalar-stream-model --test own_o0_scalar_stream_model
cargo +1.100.1 test --locked -p rable-codegen --features own-o0-typed-vector-model --lib -- o0::typed_vector_runtime_binding::tests::exact_fixed_vector_runtime_binding_rejects_relocation_and_state_differences_no_launch --exact --nocapture --test-threads=1
cargo +1.100.1 test --locked -p rable-codegen --features own-o0-typed-vector-model --test own_o0_typed_vector_model
```

All substituted byte buffers in the named regression are in-memory only.
The old fixed scalar and bulk thresholds and owner observers remain
unchanged. Check standalone features and joint scalar/Vector/File,
legacy gate and formatting. No physical ELF tests or all-ignored test
invocations are authorized by this source-only candidate.
