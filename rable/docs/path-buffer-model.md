# Whole-input path buffer (private model)

An exact ordinary verified total source entry
`compile(src:[u64;8], used:u64)->Program` returns the nominal record
`{words:[u16;16], used:u64, error:u8}`.
Its generated wrapper proves calls under `used <= 64` and the result
extent `used <= 32`; the actual declaration must establish the same
extent. All original functions lower successfully before insertion and
must verify. A source may not use stronger input preconditions without
proving them at the wrapper boundary; inactive lanes are arbitrary
in the proof, and zero-filled in the transport observation.

The existing [path-report transport](path-file-report-model.md) retains
all its read, EOF, close, create-new, ownership, write and error rules.
Its explicit capacity selector has two supported modes: Report16 and
Buffer32. The original observe entry always selects Report16.
The separate verified source adapter selects Buffer32. No excess result is
truncated and no caller supplies output payload. The active prefix of
the result's 16 words is serialized little-endian exactly once. A nonzero
source error is a distinct computation outcome after successful reader
cleanup and before create-new; even if the source returns partial words,
this modeled history neither opens nor creates the destination. On success
the application status is zero; transport errors remain separate.

Tests exercise a small ordinary compiler-shaped callback (not the
actual mini-compiler), including full 64-byte packed input,
short fragmentation, odd output lengths, 32-byte result, compiler
error before creation, every partial-output failure position and
proof/reference refusal. This is a finite independent transport
model with an exact proof of the ordinary source computation's
contracts; not a native File/argv implementation, a proof of the actual
mini-compiler, real filesystem semantics, a public build profile or
a host execution authority. No arbitrary path operations are performed.
