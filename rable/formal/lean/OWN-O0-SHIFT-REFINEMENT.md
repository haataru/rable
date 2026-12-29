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

## Wider unsigned left shifts

The separate `OwnO0WideShiftRefinement.lean` checker extends the local
refinement to u16, u32 and u64, without altering the existing u8 checker.
The proof treats the actual 64-bit shift's masked count and modulo
arithmetic separately from the source width, and proves the correct
canonical whole-register result: MOVZX from AX for u16, the zero upper
32 bits after MOV EAX,EAX for u32, and no normalization instruction for
u64. The exact accepted packets are respectively 36, 34 and 32 bytes.
Count validity and trap/fallthrough PCs are independently bound.

The additional Rust gate validates three retained original ELF packets
with the same independent MIR/decoded machine-model envelope, original
local-operand staging and trap binding as the u8 gate. The Lean data
checker derives exact displacements and width-dependent suffix from the
bounded versioned record. Its universal theorem covers every operand
word and u64 count for each of those three widths, under the same local
source-binding assumptions. The script admits the three retained
records and requires rejection of nine actual byte/binding alterations
per width (27 total), including a wrong width and missing normalization,
or an unexpected extra suffix in the u64 packet.

Run `bash formal/lean/check-own-o0-wide-shift-bridge.sh` (pinned toolchain).
The original u8 gate and scope remain unchanged. No general Rust emitter,
hardware, signed/other shifts or whole-program correctness claim follows.

## Signed arithmetic right shifts

`OwnO0SignedShrRefinement.lean` covers the checked signed arithmetic
right-shift operation for i8/i16/i32/i64. The exact emitted packet is 32
bytes, ending in SAR RAX,CL. It deliberately has no MOVSX/MOVSXD suffix:
the incoming operand has the canonical sign-extended representation,
and arithmetic right shift commutes with sign extension. This is proved
via the signed interpretation of each finite bitvector, with the full
u64 count guard before x86's six-bit count masking. The conclusion
compares the whole 64-bit canonical result, the count word, and the
failure/fallthrough PC.

The dedicated Rust model-only fixture binds each signed-minimum local and
count to the original MIR shift, checks the exact canonical signed
initialization and its adjacent staging in the retained ELF, and compares
the complete result (-1, full word u64::MAX) through the existing
independent model. Lean imports the four actual data records (not
generated proof source) and checks each exact packet with its source
frame and target descriptor. Nine mutations per packet (36 total) must
be rejected, including a logical instead of arithmetic shift, bound or
width change, wrong branch/scratch binding, and an added MOVSX, MOVSXD
or NOP suffix. This proof assumes the original signed input is canonical;
it does not prove that the entire Rust emitter always ensures that
invariant, or the full x86 implementation or surrounding program.

Run `bash formal/lean/check-own-o0-signed-shr-bridge.sh` (pinned toolchain).
All earlier unsigned proof and bridge gates remain required.


## Proof-authorized unsigned checked addition

Unlike the shifts, the original checked ADD path has no runtime overflow
branch or post-result normalization. The source verifier must establish
representability of the exact mathematical sum before code generation.
`OwnO0UnsignedAddRefinement.lean` proves that, for all u8/u16/u32/u64
canonical input pairs satisfying that precondition, the full 64-bit machine
word is the exact sum. It separately proves the precise source failure
condition: outside admission the same x86 packet yields a noncanonical
narrow result or a wrapped u64, not a trap. It neither proves the Rust
source verifier sound nor offers runtime testing as a replacement for it.
The 13-byte packet independently decodes MOV RCX,RAX; MOV RAX,[RBP+disp32];
ADD RAX,RCX, with the scratch displacement and fallthrough PC bound.

The model-only Rust fixture binds four original MIR overflow proof sites,
checks the same-width canonical operands max-1 and one, exact initial stores
and adjacent staging in the retained ELF, and requires complete source/model
agreement. A separate overflowing original is rejected at source proof
admission for each width. The Lean data gate binds the width-neutral packet
to the supplied fixture operand descriptor, not to an imaginary machine
width or runtime guard, and rejects ten independent packet/binding changes
per width (40 total). The outer Rust source-proof and memory assumptions
remain explicit. No flag, CPU, global backend, or source-verifier proof
is claimed.

Run `bash formal/lean/check-own-o0-unsigned-add-bridge.sh` (pinned toolchain).
All earlier shift proof/bridge scripts remain mandatory.


## Proof-authorized unsigned checked subtraction

As with addition, the admitted SUB region has no runtime overflow guard.
The source proof must establish that rhs is at most lhs. For every
canonical unsigned input word of width 8/16/32/64, the independent local
machine model gives the exact canonical mathematical difference under
that hypothesis. The separate theorem for underflow proves source
failure and the actual wrapped full machine value (noncanonical at
narrow widths). The exact 13-byte packet differs from checked addition
at the SUB opcode and has separately bound scratch and fallthrough.

The model-only fixture binds exact original typed operands max and max-1
and their source Overflow proof, compares the full retained ELF model
result (1), and requires rejection of original 0-1 source proofs.
Independent Lean data admission checks four actual packets and ten
mutations per record, including ADD instead of SUB, changed destination,
scratch, extent and operand/width bindings. Type and proof authority come
from the original source verifier, not from the width-independent opcode.
No proof of the Rust verifier, CPU, flags, or whole program is claimed.

Run `bash formal/lean/check-own-o0-unsigned-sub-bridge.sh` (pinned toolchain).
Prior shift and checked-add proof gates remain mandatory.


## Proof-authorized signed checked addition

The same full-word ADD packet is used for signed inputs, still without
runtime overflow checking. The independent proof assumes each source
value enters as a canonical 64-bit sign extension. For all i8/i16/i32/i64
operand pairs, it proves that the machine's modulo-2^64 sum equals
encoding their mathematical signed sum. Under the original source
representability condition, that word equals the sign extension of the
exact source-width result, whose signed interpretation is the mathematical
sum. Outside admission, source failure and the machine's falling-through
modulo word are separately characterized. The source verifier soundness,
other registers, flags, CPU behavior and entire backend are not claimed.

The model-only fixture binds exact original signed minimum and maximum
operands (both initialized as canonical words) to the original Overflow
proof, and compares the full result -1 (u64::MAX) through the independent
model. Both positive and negative signed overflow examples at every
width are rejected by source verification. The Lean data gate binds the
same exact 13-byte ADD packet with the signed fixture operand descriptor,
scratch, and fallthrough. Ten independently altered records per width
(40 total) must be rejected. Neither signedness nor proof authority is
inferred from the width-neutral machine opcode.

Run `bash formal/lean/check-own-o0-signed-add-bridge.sh` (pinned toolchain).
All earlier shift and checked unsigned arithmetic proof gates remain
mandatory.


## Proof-authorized signed checked subtraction

The same full-word SUB packet serves signed inputs. For all
i8/i16/i32/i64 canonical sign-extended operands, the independent local
machine model computes the encoding of their exact mathematical signed
difference modulo 2^64. Under the original source representability
proof, the word equals the sign extension of the exact source-width
result and its signed interpretation equals the mathematical difference.
A separate theorem characterizes source failure outside that domain
alongside the actual machine fallthrough and modulo value, not a trap.

The model-only fixture binds each original Overflow proof to signed
minimum and minimum+1 operands, exact canonical initialized words and
their adjacent staging in the retained ELF. The full machine result
is -1 (u64::MAX). Positive and negative out-of-range subtraction examples
at every width must be rejected by the source verifier. Lean admits the
four resulting exact 13-byte SUB packets with their frame and operand
descriptor, and rejects ten independent mutations per packet (40 total).
The same explicit outer source-verifier and canonical-memory assumptions
remain; no proof of the Rust compiler, flags, CPU behavior or surrounding
program is claimed.

Run `bash formal/lean/check-own-o0-signed-sub-bridge.sh` (pinned toolchain).
All earlier shift and arithmetic proof gates remain mandatory.


## Unsigned logical right shifts

The checked unsigned right shift is bound across u8/u16/u32/u64 to
the original 32-byte packet ending in SHR RAX,CL. The input must be
the canonical zero-extended source word. The independent theorem proves
that zero extension commutes with logical right shift, hence the whole
machine result is already canonical without a normalization suffix.
The raw u64 count is compared to the exact source width before x86 masks
the count to six bits. The conclusion compares full result and count
words and exact failure/fallthrough PCs for every source input/count.

The Rust model-only fixture binds each original typed unsigned maximum
and count width-1 to the actual adjacent staging and exact trap; all
four retained ELF results are 1. Independent Lean data admission checks
the four packet records and rejects nine mutations per width (36 total),
including SAR substituted for SHR, changed count bound, branch or
scratch, and an unexpected added normalization or NOP. The source
and outer memory/PC assumptions are explicit; no proof of the Rust
emitter, hardware or surrounding program is claimed.

Run `bash formal/lean/check-own-o0-unsigned-shr-bridge.sh` (pinned toolchain).
All earlier shift and arithmetic proof gates remain mandatory.


## Signed finite-width left shifts

The full shift matrix is extended to the exact signed SHL packets for
i8/i16/i32/i64, with lengths 36/36/35/32 bytes. Narrow packets end in
MOVSX AL, MOVSX AX, or MOVSXD EAX; i64 needs no suffix. The independent
proof recovers the original low bits from the canonical sign-extended
input, commutes that low-bit truncation with the full 64-bit shift, and
proves that the exact width-selected sign extension equals the
canonical source result. The complete raw u64 count is compared to the
source width before x86 masks the count. The theorem covers whole result
and count words and actual failure/fallthrough PCs for all source words.

Each model-only Rust fixture binds the original -1 left operand and
count width-1 to the actual emitted staging and trap. Its complete
result is the signed minimum for that width (not merely the exit byte).
The independently admitted four retained records are each subjected to
eleven mutations (44 total), including both wrong right-shift opcodes,
missing or wrong signed normalization, guard bound, target, scratch and
width. Canonical words and exact source/outer memory and PC binding
remain assumptions, not a proof of the Rust compiler or hardware.

Run `bash formal/lean/check-own-o0-signed-shl-bridge.sh` (pinned toolchain).
All earlier shift and checked arithmetic proof gates remain mandatory.


## Proof-authorized signed and unsigned checked multiplication

The exact common 14-byte packet MOV RCX,RAX; MOV RAX,[RBP+disp32];
IMUL RAX,RCX implements the low 64 bits for either signedness.
The independent proof covers all eight integer types. Under the original
source verifier's representability hypothesis, an unsigned result
equals the exact mathematical product, or the signed canonical
result equals the sign extension of the exact source-width product.
The independent signed and unsigned source failure conditions and
the actual modulo machine fallthrough outside admission are proved
separately. No runtime overflow guard or normalization is emitted,
and the proof does not establish the soundness of the Rust verifier.

Eight model-only fixtures bind original same-typed operands to their
exact source Overflow proof and adjacent canonical initialization and
staging. Unsigned max/2 times 2 yields max-1; signed min/2 times 2
yields min. The complete result is checked against the independent
model, and twelve original sources with out-of-range products are
rejected before emission. The Lean data gate binds the actual retained
packets with width, signedness, original fixture operands, scratch and
fallthrough. Eleven independently altered records per type (88 total)
must be rejected, including a changed operation/destination, scratch,
width/signedness and operand binding. Source signedness/width/proof
authority are not inferred from the common IMUL opcode. No flags,
hardware, global compiler or surrounding-program correctness claim
is made.

Run `bash formal/lean/check-own-o0-checked-mul-bridge.sh` (pinned toolchain).
All prior shift and checked arithmetic proof gates remain mandatory.
