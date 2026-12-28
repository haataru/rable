# Private metered source image model

This is an additional model on top of [the packed input adapter](path-buffer-model.md).
The source graph has the same exact `compile` signature, and also
`pack([u16;16])->[u64;4]` and
`emit_word([u64;4],used:u64,index:u64)->ImageWord{bits:u64,total:u64,error:u8}`.
Every function is ordinary verified and total. Exact generated wrappers
prove output extent <=312, error implies both zero extent and bits, and
inactive word implies zero bits. The index is in words (0..38).
All original source names and bodies are checked before wrapper insertion.

Only after successful EOF and input close, invoke compile once, reject
nonzero compiler error or bytecode extent outside even 4..32 bytes,
invoke pack once, independently check observed packing matches all input
words (no replacement payload), and invoke emit_word at each of 39 indices
on the same immutable packed code and used.
Each call has the existing 100,000 ordinary execution fuel; no retry.
The observation checks each successful extent against 184+8*(used/2),
and all inactive words are zero. Any error or inconsistent extent stops
before create-new. The active 200..312 bytes are serialized from actual
returned words, with no truncation or synthesized host image.
All words, including inactive ones, are checked before opening output.
The bounded snapshot is a reference model data structure, not an ABI
aggregate returned by the source.

Transport adds explicit Image312 mode, preserving old 16/32 modes.
Each write requests at most eight bytes and after a short positive
write requests only that word's remaining suffix. The next word is
not requested until the current word completes. 313 scheduled replies
maximum, no retries on zero/error, exact accepted prefix, close precedence,
and missing/malformed replies remain inconclusive rather than ordinary errors.

The source tests use independently expected NON-executable word patterns.
Neither the actual mini-compiler nor actual ELF emitter is bound here;
the model is not a proof of ELF validity or execution, native translation,
filesystem semantics, path confinement, arbitrary system effects or a
public build route. No actual file access or generated execution.


## Actual compiler project checkpoint

The conservative generic adapter above remains independently tested with
non-executable word patterns. The later exact project tests
(`mini_compiler_path_image.rs`, checkpoint `c1af72fd`) bind the actual Rable
mini lexer, AST, compiler, packer and ELF emitter from one verified ordinary
MIR project to this scheduled transport. Distinct runtime source inputs
produce the exact independently decoded image bytes or typed errors,
without rebuilding the source project. This is a modeled filesystem
transaction and target-code observation, not an actual native compiler
process, real file creation, or a public build route.