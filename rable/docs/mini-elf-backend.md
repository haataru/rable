# Original bounded mini-language target emitter

This source-only checkpoint introduces a Rable-written backend for the
separate experimental mini language, not for general Rable. It accepts
runtime postfix bytecode (the target of `mini_compile.rb`), validates the
whole active sequence, and returns deterministic chunks of the target ELF64
image. It does not evaluate source arithmetic or specialize on a known
source string. The generated machine code performs the arithmetic.

`pack([u16;16]) -> [u64;4]` packs the frontend representation without
changing the byte order. `emit_word(code, used, index) -> ImageWord` accepts
the packed code, active byte count, and zero-based 8-byte output word index.
The result holds the little-endian word, exact total file bytes, and
diagnostic. No inactive bytecode suffix is read. Every error suppresses the
entire ELF including its header; inactive output words are zero. Files
are never written by this module.

The accepted instruction set (1 literal, 2 load, 3 add, 4 sub, 5 multiply,
6 store, 7 halt) is the existing frontend's two-byte encoding. Validation
checks active length 4..32 even, exact operand constraints, a bounded
operand stack, initialized single-assignment locals, and a single final
halt with depth exactly one. Failure classes are respectively 1 invalid
length, 2 invalid opcode/operand, 3 invalid stack, 4 invalid local, 5
invalid halt. An instruction failure is reported in encounter order.

The ELF contains only a 64-byte header, a 56-byte RX PT_LOAD and a 56-byte
explicit RW (non-executable) PT_GNU_STACK. Entry is 0x4000b0; load base is
0x400000. No section table, relocations, imports, or linker is required.
The 8-byte prologue reserves four 8-byte locals below the initial stack
pointer and fixes RBP; at most 16 operand words grow below it. Each
instruction is exactly eight x86-64 bytes with NOP padding. The only syscall
is the final Linux exit, using the arithmetic result in RDI. Runtime
arithmetic wraps modulo 2^64; a process status would expose only its low
byte. There is no claim of execution on a host or other target.

The exact output length is 184 + 8*N bytes, with N in 2..16 (200..312 bytes,
up to 39 words). A future file transport must bind every output word to
the same successful immutable compilation and pre-stage the complete
image before create-new; the current 32-byte writer is insufficient.
Do not truncate the image or treat a failed compilation as an empty file.
The packed word accessor has an intentionally small scalar interface;
actual native code generation for the Rable implementation is a distinct
gate, especially for the frontend's larger typed arena and bytecode result.

The model tests parse actual Rable MIR once, call it with varied runtime
postfix programs, compare every active byte via an independent field-level
ELF parser and strict template decoder, and independently compare full
u64 semantics with a bytecode VM. They also check ignored input padding,
zero inactive output, malformed code, locals, stack, final halt, and
equivalent arithmetic results that still emit different code. The contract
test verifies the actual emitter MIR and its serialized reconstruction.
Neither test creates or executes a target process. The initial isolated
branch tests postfix directly; source-to-ELF composition must add the
actual mini frontend as another immutable module and rerun the model gate.
