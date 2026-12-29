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
- The literal diagnostics in the theorem file are separate from the
  actual retained-image bridge described below. Neither proves that
  every accepted Rust lowering always emits an admitted packet.

## Retained actual-byte bridge

The exact test
`o0::width_validate::tests::exact_original_u8_shift_packet_data_for_lean_no_launch`
verifies one original closed source, with an adjacent checked u8 left
shift of two locals (u8, u64). It retains an actual emitted ELF in memory,
validates that same image through the independent decoded model and the
original MIR interpreter, and selects the unique original source-bound
guard region. It independently derives the expected private scratch
offset from the original dense-local count and checks the actual three
adjacent operand staging instructions, the declared failure destination,
and the actual UD2 bytes there.

The test exports a single versioned line of bounded decimal data:
absolute packet/failure addresses, frame extent, original local count,
two operand local identities, original guard block/statement/check
identities, and the 36 retained bytes. It does not construct an ELF packet
for the checker, generate Lean source, or execute the ELF. The Lean binary
parser independently extracts the signed displacements from that packet,
derives the scratch location from the supplied source local count, and
requires exact admission. Lean's universal theorem
`accepted_record_refines` ties successful record admission to the local
source/machine refinement. Rust's proof binding itself is still trusted
to supply the correct source identities and surrounding frame.

The bridge script requires the single exact Rust test to pass, then
invokes the independent Lean data checker with the retained record and
eight altered records: guard opcode, full count bound, branch displacement,
scratch displacement, shift opcode, missing normalization, trap binding,
and local-count binding. Each alteration must return the explicit
rejection marker. The original source- and machine-level checks remain.
This is one real source-bound packet, not all emitted images or widths.

Run `bash formal/lean/check-own-o0-shift-bridge.sh` from the rable
workspace (pinned Rust 1.100.1 and Lean 4.19.0). Both proof and bridge
checks are required in the Lean CI job.

Run `bash formal/lean/check-own-o0-shift-refinement.sh` from the rable
workspace (pinned Lean 4.19.0). It is Lean-only, uses the existing
source-level bitwise model, checks the exact axiom report, and does not
run any generated program.
