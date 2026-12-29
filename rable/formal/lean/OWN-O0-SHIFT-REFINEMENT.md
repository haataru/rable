# Checked unsigned u8 left-shift local refinement

The first theorem ties the existing source-level checked finite shift to
the result of a small x86-64 instruction packet, for every u8 input and
every u64 count. It specifically covers the current own O0 unsigned
u8 left-shift lowering, not a general x86 decoder, signed shifts, other
widths, or the whole backend.

The packet is exactly 36 bytes:

| Offset | Instruction |
| ---: | --- |
| 0 | MOV RCX,RAX |
| 3 | MOVABS RAX,8 |
| 13 | CMP RCX,RAX |
| 16 | JAE rel32 |
| 22 | MOV RAX,[RBP+disp32] |
| 29 | SHL RAX,CL |
| 32 | MOVZX RAX,AL |

The checker accepts the whole packet only if the two little-endian
displacements match the explicitly bound failure PC and private
scratch cell, including signed displacement decoding, frame bounds and
instruction lengths. The model separately computes compare carry,
guard decision, count masking and full-register arithmetic. For valid
counts, the low byte of a truncated 64-bit shift equals the source
8-bit finite shift; for invalid counts, including those whose masked
hardware count would look valid, the comparison selects the failure PC
before a shift or scratch read.

`decoded_packet_refines_source` quantifies over all canonical u8 words,
all u64 counts and any prior RCX. Its conclusion compares the full RAX
and RCX values and the failure/fallthrough PC, not an exit byte.

## Scope of the result

- A theorem about specified local x86 steps and an exact byte checker.
- The surrounding source theorem must bind the supplied u8 word to the
  actual scratch cell, the original u64 count to entry RAX, and the
  selected failure target to its authorized trap. This proof assumes
  the executable region, frame and stack provenance are valid.
- No proof of the Rust compiler or Rust x86 decoder implementation, real
  CPU implementation, surrounding programs, flags after the shift,
  other instructions, or arbitrary memory is claimed.
- The literal accepted packet and rejected mutated packets are
  diagnostic bytes, not actual output from a compiled executable. A
  future second acceptance gate should supply retained real emitted
  bytes and exact proof-derived source binding to the Lean checker
  directly, through a bounded data-only representation. Merely adding
  the theorem does not prove that the current Rust lowering always emits
  the accepted packet.

Run `bash formal/lean/check-own-o0-shift-refinement.sh` from the rable
workspace (pinned Lean 4.19.0). It is Lean-only, uses the existing
source-level bitwise model, checks the exact axiom report, and does not
run any generated program.
