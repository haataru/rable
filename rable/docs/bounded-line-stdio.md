# Bounded line stdio: continuation proof

This source profile describes one bounded line. Its `verify-line-stdio`
command is proof-only; the separate [native build](bounded-line-native-candidate.md)
also proves the compact exit range and validates the emitted artifact.
The existing native byte-stdio path is unchanged.

A root program can start with one modeled observation:

```rable
#[verified]
fn main() -> u64 effects [Io]
    ensures { result <= 4 }
{
    let mut lo:u64=0;
    let mut hi:u64=0;
    let mut used:u64=0;
    let kind:u8=io_read_line16(&mut lo,&mut hi,&mut used);
    return cast::<u64>(kind);
}
```

Local names are not prescribed. The three distinct mutable u64 destinations,
in declaration order, must be zero initialized; the read must immediately
bind an immutable u8 kind. The one modeled observation is defined by a
completed response in the proof model, not by a host operation. The
separate native build uses the existing fixed byte-read runtime.
Its LF framing semantics are:

| Kind | Meaning | Stored bytes |
|---|---|---|
| 0 | LF consumed | 0–16 preceding bytes |
| 1 | EOF after a partial line | 1–16 preceding bytes |
| 2 | EOF without a line | zero |
| 3 | seventeenth successful non-LF byte | first 16 bytes |
| 4 | read error | 0–16 preceding bytes |

The intended read loop consumes at most 17 completed read responses: each
non-terminal successful non-LF response appends one byte while there is
capacity, LF completes without appending, EOF and error complete without
appending, and a seventeenth non-LF byte completes as overlong rather than
writing past the prefix. A line with 16 bytes followed by LF is not
overlong. Pack bytes 0–7 in little-endian order in lo, and 8–15 in hi;
unused bytes are zero. Overlong preserves the stored prefix and length 16.
The parser's length-17 sentinel is a separate explicit transformation in
the caller, not the stored length.

## What this command checks

```sh
rable verify-line-stdio library/temperature_line_stdio_example.rb --json
```

The compiler checks the exact source prefix, removes only that prefix and
lowers its continuation to ordinary typed MIR with the four observed
values as symbolic parameters. The ordinary canonical module resolver
checks all local imports, visibility, nominal types and call names. The
ordinary verifier establishes the continuation under internally generated
preconditions: kind in 0..4, used at most 16, partial EOF implies positive
length, empty EOF implies zero length and overlong implies length 16.
No assumption about the actual byte values or zero padding is made: both
words range over all u64 values. The proof therefore overapproximates
the intended completed observations. This is a universal symbolic proof of
the source continuation's declared postconditions, assertions, ordinary
call obligations and totality, not enumeration of 256^16 lines.

The example imports the existing ordinary transport, parser and excursion
functions. It returns 50001 for empty EOF and 50002 for read error without
calling the parser; ordinary input statuses are 0..6 and parser errors
40001..40004. It explicitly proves the overlong sentinel and that only
the overlong case yields parser error 40004. These values are mathematical
return values, not process exit codes or a stdout protocol.

All lowered ordinary functions must be verified and total. Root main
itself must not assert totality of host I/O, whose read may block forever.
Root postconditions in this profile are scalar expressions over result
only, not references to projected locals. The verifier rejects refuted
and unknown obligations, and does not issue a native admission token.
No file, network, arbitrary device or foreign ABI effects are added.

## What remains unproved

This command does not prove that the real host reads actually satisfy the
framing transition contract, or that a native implementation forwards the
correct packed words into the ordinary function graph. It does not execute
the sample, generate machine code for the modeled read, or verify output.
The JSON report names this separation explicitly with
`transport_verified:false`, `admitted:false`, and
`execution_supported:false`. Ordinary verify, build, run, validate, and
the existing build-byte-stdio command reject this effect profile. The
separate `build-line-stdio` command requires an additional proved compact
exit range, independent framing evidence, exact compiler-produced call
binding, decoded reference agreement and controlled native artifact
validation [before publication](bounded-line-native-candidate.md).

## Interpreting supplied reply sequences

After the symbolic continuation proof succeeds, the independent bounded-line
reference can observe finite supplied replies and execute the exact bound
ordinary MIR graph. This is pure interpretation, not a Linux executable,
host stdin, a native proof, or a stdout protocol.

```sh
rable interpret-line-stdio library/temperature_line_stdio_example.rb \
  3931203932:eof 39312039320a7461696c:none :eof 3931203932:error
```

Each case is even-length hexadecimal followed by an explicit `eof`,
`error` or `none`. For example, `3931203932` represents the bytes
`91 92`. `none` adds no completed terminal reply; it is valid only if
the supplied bytes themselves reach an LF or overlong terminal. The
command accepts at most 2048 cases of at most 2048 supplied bytes; each
observation still consumes at most 17 completed replies.

The command verifies the source once, observes each supplied schedule with
the independent reference, checks its terminal category and physical
prefix length against the compiler's domain, then evaluates the exact
ordinary continuation with the raw `(lo, hi, used, kind)` arguments.
The ordinary evaluator checks the actual MIR preconditions, assertions,
calls and postconditions. A read-error or overlong observation is not
silently transformed into an EOF or parser sentinel by the interpreter;
the actual Rable source decides its result. The JSON lists the raw kind,
packed words, stored length, completed attempts, consumed byte count,
unobserved reply count and full mathematical u64 result. Its integers are
exact decimal JSON integers, which need a 64-bit-capable consumer. It
does not truncate to a process exit value. No result is published for a
batch containing an incomplete schedule, refuted/unknown source proof,
trapping continuation or exhausted reference fuel (100,000 per case).

The Rust `LineIoProof::interpret` API also exposes the exact completed
observation and unobserved borrowed reply suffix. The proof owns an
immutable continuation graph; callers supply replies, not trusted packed
words, function selectors or a native object. The existing native paths
remain unchanged.

The independent corpus can be checked against this actual source path:

```sh
python3 rable/tests/integration/check-bounded-line-reference.py /path/to/rable
```

This compares the imported parser result and full framing metadata with
the separate Python oracle. It is finite reference validation, not a
machine-code theorem or a statement about blocking host reads.

## Compact scalar process-result protocol

A Linux process exit carries only eight bits; the full mathematical
continuation result above cannot be observed losslessly as its exit value.
The pure verified
[`compact_line_status`](../library/temperature_line_compact.rb) mapping
therefore supplies a deliberate compact representation, with distinct
codes for all currently recognized outcomes:

| Meaning | Mathematical code | Compact code |
|---|---:|---:|
| Clear, below/above alarm and zero-based position | 0..6 | 0..6 (unchanged) |
| Malformed number | 40001 | 64 |
| Numeric value out of range | 40002 | 65 |
| Invalid sample count | 40003 | 66 |
| Overlong line | 40004 | 67 |
| Empty EOF (no line) | 50001 | 80 |
| Read error | 50002 | 81 |
| Unsupported code | Any other u64 | 255 |

The function is total on u64; its exact contracts establish both directions
of the relation, including the unknown-code category. In particular 7/8
(batch calibration errors not used by this line protocol), other integers
and u64 maximum do not silently become clear or alarms.

The separate [compact continuation](../library/temperature_line_compact_stdio.rb)
uses the same imported ordinary parser, transport and assessment as the
full mathematical continuation, then calls the verified compact helper.
Its declared `result <= 255` postcondition is proved along with the tighter
set of recognized codes, ruling out 255 for that continuation. The compact
value fits the dedicated bounded-line process exit status, not to convey
a text report or imply success to a generic shell. For example, 2 means
an above alarm at position zero, not an application failure code.

```sh
rable verify-line-stdio library/temperature_line_compact_stdio.rb --json
rable interpret-line-stdio library/temperature_line_compact_stdio.rb 3931203932:eof :eof :error
bash tests/integration/check-temperature-line-compact.sh target/debug/rable
rable build-line-stdio library/temperature_line_compact_stdio.rb -o temperature-line
printf '91 92\n' | ./temperature-line
echo $?  # 2
```

The check compares the native scalar mapping helper with an independent
literal table (including unsupported values), then compares the compact
source continuation on the supplied line-reference corpus with the
independent measurement oracle and checks all exact framing fields.
The latter is an interpretation, not a native line execution. This compact
mapping is an interim scalar output contract. Human-facing ASCII remains
a separate pure [formatter](../library/temperature_line_report.rb); no
stdout is provided. The separate [bounded native line build](bounded-line-native-candidate.md) checks the source/ABI range proofs and the generated ELF before publication; ordinary build still does not admit the effect.

### Explicit own x86-64 O0 Build (candidate)

The non-default Linux x86-64 `own-o0-original-line-build` feature provides
`build_experimental_own_line_stdio_elf` as a separate library seam. It keeps
the exact original admitted scalar LineExit proof and caller, validates the
complete 1,863-row independent byte-model corpus and missing-read cases,
then stages only the exact immutable image in a private same-parent directory.
The held image remains 0400 except while checking the original 1,838 native
regular-file/initial-read-error cases. The 25 prefix read errors remain
model-only. Each physical case checks exit, consumed bytes and absence of
stdout/stderr, with the original held descriptor and a timeout. No caller
can provide a different ELF, arguments, or an arbitrary native input schedule.
Only complete acceptance enables 0500 publication through the original held
inode and the held output directory, without replacing an existing leaf.
No default backend switch or general host I/O claim is implied.
The held input is read back before launching as well as after each case, with
exact expected offset and identity. Physical stdout/stderr probes are
nonblocking: data is rejection, silence while running is allowed, and
an open-but-empty output descriptor after exit is not accepted as EOF.
Any failed supervision path attempts to kill and reap only its own child,
refreezes the private held candidate, and cannot publish. The deadline
never authorizes abandoning a live child or accepting missing output.
