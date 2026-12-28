# Runtime mini-source to ELF composition

This checkpoint joins the actual source compiler and target emitter as
ordinary Rable modules. No host code generates the result. It adds
neither native execution nor a general build profile.

* `mini_native::prepare_source(src:[u64;8],used:u64)` invokes the actual
  mini-language compiler once, packs its bytecode, checks the target
  emitter and returns a `PreparedElf` record with packed bytecode,
  active bytecode length, total ELF length, and separate frontend/target
  diagnostics. The record's active ABI is small; the compiler's internal
  aggregate MIR is still a separate native lowering question.
* `mini_native::word_at(prepared,index)` uses that same immutable value
  for each 8-byte output word. It calls the original target emitter,
  rechecking the bytecode and exact advertised extent; it never
  recompiles the source. Frontend errors suppress every output word,
  and target errors remain distinct. A forged/inconsistent extent
  is explicitly rejected, rather than producing a partial image.

The prepared record is Copy data, not a proof token. Users can construct
a nominal record, so an accessor separately validates its actual
bytecode and metadata. No arbitrary prepared value is claimed to
originate from the compiler. Actual file transport must bind every word
to a single successful source preparation and stage all active bytes
before create-new. The PathImage model is an independent staged
transport and should be joined to the exact actual source modules.

The composed model test lowers all seven modules to one Rable MIR graph.
It supplies eight distinct runtime source strings, checks the exact
source-derived postfix sequence by decoding the actual returned ELF
bytes, checks independent modular arithmetic, verifies that different
source expressions with the same result still produce different executable
images, and verifies ignored source padding. The negative suite checks
frontend diagnostics, too-long input, inconsistent extent, malformed
packed bytecode, and conflicting stage diagnostics. It checks every
requested output word is zero on error.

The proof harness requests admission of the actual combined module graph
after MIR serialization. Source checkpoints are not equivalent to a passed
proof, a native compiler image, or executed target output. No host process
is launched by either harness. Source-to-ELF native execution and real
bounded filesystem creation remain separate gates.
