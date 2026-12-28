# First Rable-written mini compiler

This is an experimental bounded library compiler, not a Rable self-hosting
compiler. It consumes supplied runtime source bytes, parses a separate tiny
language, and emits deterministic stack bytecode. The compiler does not
execute or constant-fold the source expression.

## Source and target

The input is up to 64 bytes, represented as eight little-endian u64 words
plus the active byte length. SP, TAB, LF and CR are whitespace.

    program = { "let" name "=" expr ";" } "return" expr ";" EOF
    expr    = atom { ("+" | "-" | "*") atom }
    atom    = number | name
    name    = "a" | "b" | "c" | "d"
    number  = 1 to 3 decimal digits with numeric value 0..255

Operators associate left-to-right with equal precedence. There are no
parentheses, implicit unary minus, comments, functions or control flow.
Bindings are unique and visible only after their initializer and semicolon.
The arithmetic domain of all variables/literals is u64 with modulo-2^64
addition, subtraction and multiplication.

The tokenizer in mini_lexer.rb returns token boundaries over runtime input. Packed word decoding, exact per-byte chunk whitespace scanning, exact keyword classification, numeral/word dispatch, and source progress have separate checked contracts. The overall grammar and bytecode meaning are additionally checked by an independent oracle; the contracts do not assert a global source-language equivalence theorem.
mini_compile.rb builds the nominal typed arena from mini_ast.rb and
checks symbol declaration before LOAD. The first verified arena admits at most eight Copy nodes; exhaustion is error 4, not silently truncated source. The second pass walks AST nodes in
append order, independently checks that each binary child ID matches the
current postfix stack, checks every LOAD against earlier STORE, and emits
two-byte instructions:

| Opcode | Operand | Operation |
|---|---|---|
| 1 | literal byte | push literal |
| 2 | slot 0..3 | push local |
| 3 | 0 | pop two, push lhs + rhs |
| 4 | 0 | pop two, push lhs - rhs |
| 5 | 0 | pop two, push lhs * rhs |
| 6 | slot 0..3 | store single expression result |
| 7 | 0 | halt with final result |

Output uses sixteen u16 words (each little-endian pair), with a byte length
and explicit diagnostic. All bytes beyond the active output are zero. No
error returns a partial output. Diagnostics: 1 syntax, 2 unknown name,
3 duplicate declaration, 4 AST or output capacity, 5 lexical/number,
6 input too long, 7 inconsistent internal AST/bytecode state.

For example, runtime source "let a=7;return a*6;" yields the bytecode
01 07 06 00 02 00 01 06 05 00 07 00 (12 bytes). An independent VM
executes that bytecode to 42. A different input goes through the same
compiler MIR; nothing is rebuilt or specialized for input bytes.

## Acceptance

The compiler/reference tests resolve one project and use the actual Rable
MIR with runtime source words. The Rust oracle independently parses that
source, computes its mathematical result, checks every emitted byte, and
then executes the emitted bytecode in a separate stack VM. It is an oracle,
not a replacement compiler. The contract test round-trips the actual
compiler MIR then requires admission of every contract.

This first checkpoint intentionally has no native host execution, file
creation/argv adapter, general heap collection, object link, or standalone
target executable claim. Later acceptance should connect the Rable
compiler's bytecode output to target lowering and bounded real file I/O,
while retaining exact diagnostics and byte-for-byte reference comparison.
