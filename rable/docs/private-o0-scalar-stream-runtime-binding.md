# Proof-bound scalar StreamLoop fixed runtime correspondence

The normal opt-in scalar StreamLoop model still accepts only its original
verified canonical bound at most 64 and explicit finite abstract read /
reserve replies. It has no artifact or generated execution API. Its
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

The existing finite observational authority remains report-only, including
typed missing read. No output bytes, path, runtime selection, generated
process, caller-supplied object bytes, or publication authority. FileBuffer
still has its separately bounded report API, but no linked runtime
correspondence or artifact authority; its FILES/static strings/switch
tables require a separate exact binding.

In the assigned guarded lane, use exact no-launch tests:

```sh
cargo +1.100.1 test --locked -p rable-codegen --features own-o0-scalar-stream-model --lib -- o0::implicit_stream_loop_link::owner_cutpoints::normal::exact_scalar_plain_buffer_and_byte_io_runtime_correspondence_no_launch --exact --nocapture --test-threads=1
cargo +1.100.1 test --locked -p rable-codegen --features own-o0-scalar-stream-model --test own_o0_scalar_stream_model
cargo +1.100.1 test --locked -p rable-codegen --features own-o0-typed-vector-model --lib -- o0::typed_vector_runtime_binding::tests::exact_fixed_vector_runtime_binding_rejects_relocation_and_state_differences_no_launch --exact --nocapture --test-threads=1
cargo +1.100.1 test --locked -p rable-codegen --features own-o0-typed-vector-model --test own_o0_typed_vector_model
```

All substituted byte buffers in the named regression are in-memory only.
The old fixed scalar and bulk thresholds and owner observers remain
unchanged. Check standalone features and joint scalar/Vector/File,
legacy gate and formatting. No physical ELF tests or all-ignored test
invocations are authorized by this source-only candidate.
