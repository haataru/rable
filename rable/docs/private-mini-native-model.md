# Private ordinary mini compiler machine observation

The actual ordinary Rable source graph (lexer, typed arena, symbol table,
postfix lowering, original ELF emitter and prepared-word accessor) has a
fixed model-only driver. It compiles once, keeps the eight-word prepared
value, and calls the actual accessor for all 39 possible output words.
The external scalar transport still rejects this aggregate signature.

The compiler-owned ordinary backend supplies its existing internal hidden
result-pointer ABI: prepare has nine by-value input words and eight result
words, while word_at has nine input words and four result words. The fixed
driver receives input in the modeled SysV registers and stack, not a real
file, process argument or inferred host result. Exact source/proof equality,
local function catalog and linked direct call-site relocations are checked.

The independent decoded observer requires the actual prepared value and
every ordered index, fresh result writes, frozen prepared storage, exact
nested direct call closure, callee-saved restoration, and bounded stack
access. Inline machine literal reads are admitted only for the current
RIP-relative memory operand wholly inside the actual linked function;
literal bytes must remain disjoint from all executed instruction bytes.
No general memory capability or syscall is added. Only the fixed modeled
exit reports a full digest of output words.

A single original nonexecuted image is reused across nine runtime cases:
six distinct source programs exercising all target opcodes, a padding
variant, and two typed source diagnostics. Exact ELF bytes match an
independent fixed-source oracle and the ordinary MIR result. All output
is suppressed on error. This is a finite decoded model gate, not a
general aggregate external transport, native process execution or
filesystem admission. The emitted target bytes are never run.
