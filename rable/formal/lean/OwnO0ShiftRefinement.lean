import FixedBitwiseModel

/-! Universal local translation theorem for one exact own-O0 instruction
    packet: checked unsigned u8 left shift, canonical u8 lhs, u64 count.

    The byte checker recognizes this particular encoding, not general x86.
    The scratch slot's contents, executable PC/valid stack frame, and the
    original failure destination are supplied by the source/outer verifier.
    The modeled result stops at the failure PC or the next instruction.
    It does not assert equivalence of the Rust compiler, decoder or hardware;
    in particular other registers, flags after the shift and whole-program
    control flow are outside this first theorem. -/
namespace OwnO0ShiftRefinement

structure Disp32 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Disp32.bytes (d : Disp32) : List Nat := [d.a,d.b,d.c,d.d]

def Disp32.valid (d : Disp32) : Prop :=
  d.a < 256 в€§ d.b < 256 в€§ d.c < 256 в€§ d.d < 256

def Disp32.unsigned (d : Disp32) : Nat :=
  d.a + 256*d.b + 65536*d.c + 16777216*d.d

def Disp32.signed (d : Disp32) : Int :=
  if d.unsigned < 2147483648 then Int.ofNat d.unsigned
  else Int.ofNat d.unsigned - 4294967296

structure Binding where
  start : Int
  trap : Int
  scratch : Int
  frameBytes : Int
  branchDisp : Disp32
  scratchDisp : Disp32

-- JAE ends at start+22. The only memory operand subsequently reads
-- an eight-byte private frame cell at the decoded signed RBP displacement.
def Binding.valid (b : Binding) : Prop :=
  b.branchDisp.valid в€§ b.scratchDisp.valid в€§
  0 в‰¤ b.start в€§ b.start + 36 < 18446744073709551616 в€§
  0 в‰¤ b.trap в€§ b.trap < 18446744073709551616 в€§
  b.trap = b.start + 22 + b.branchDisp.signed в€§
  (b.trap < b.start в€Ё b.start + 36 в‰¤ b.trap) в€§
  b.scratch = b.scratchDisp.signed в€§
  0 в‰¤ b.frameBytes в€§ b.frameBytes в‰¤ 2048 в€§
  -b.frameBytes в‰¤ b.scratch в€§ b.scratch в‰¤ -8 в€§ b.scratch % 8 = 0

instance (b : Binding) : Decidable (b.valid) := by
  unfold Binding.valid Disp32.valid
  infer_instance

-- Intel encodings independently specified from the instruction meanings.
-- MOV RCX,RAX; MOVABS RAX,8; CMP RCX,RAX; JAE rel32;
-- MOV RAX,[RBP+disp32]; SHL RAX,CL; MOVZX RAX,AL.
-- Both displacement fields are untrusted bytes checked against the exact
-- packet; the target and scratch identities must also agree.
def packetBytes (b : Binding) : List Nat :=
  [0x48,0x89,0xc1, 0x48,0xb8,8,0,0,0,0,0,0,0,
   0x48,0x39,0xc1,0x0f,0x83] ++ b.branchDisp.bytes ++
  [0x48,0x8b,0x85] ++ b.scratchDisp.bytes ++
  [0x48,0xd3,0xe0,0x48,0x0f,0xb6,0xc0]

def decode (raw : List Nat) (b : Binding) : Option Binding :=
  if raw = packetBytes b в€§ b.valid then some b else none

theorem decode_sound (raw : List Nat) (b : Binding)
    (h : decode raw b = some b) :
    raw = packetBytes b в€§ b.valid := by
  by_cases good : raw = packetBytes b в€§ b.valid
  В· exact good
  В· simp [decode,good] at h

theorem decode_length (raw : List Nat) (b : Binding)
    (h : decode raw b = some b) : raw.length = 36 := by
  rw [(decode_sound raw b h).1]
  rfl

structure Regs where
  rax : Nat
  rcx : Nat
  deriving DecidableEq

inductive Outcome where
  | next (pc : Int) (regs : Regs)
  | branchFailure (pc : Int) (regs : Regs)
  deriving DecidableEq

def movCount (r : Regs) : Regs := { r with rcx := r.rax }
def movBound (r : Regs) : Regs := { r with rax := 8 }
-- The x86 unsigned compare sets carry iff lhs < rhs. JAE takes the
-- failure branch iff carry is clear, without truncating the count.
def cmpBorrow (r : Regs) : Prop := r.rcx < r.rax
instance (r : Regs) : Decidable (cmpBorrow r) := by
  unfold cmpBorrow
  infer_instance

-- This is the one exact, independently bound scratch-cell read; it is
-- not a memory oracle or a claim that arbitrary pointer reads are safe.
def loadScratch (r : Regs) (word : Nat) : Regs := { r with rax := word }

-- SHL r64,CL uses low 6 bits of count and truncates to 64 bits.
-- MOVZX RAX,AL zero-extends the low byte.
def shl64 (r : Regs) : Regs :=
  { r with rax := (r.rax * 2^(r.rcx % 64)) % 2^64 }
def movzxByte (r : Regs) : Regs := { r with rax := r.rax % 256 }

def runMicro (b : Binding) (count oldRcx lhsWord : Nat) : Outcome :=
  let r := movBound (movCount вџЁcount,oldRcxвџ©)
  if cmpBorrow r then
    .next (b.start+36) (movzxByte (shl64 (loadScratch r lhsWord)))
  else
    .branchFailure b.trap r

-- Source semantics is the existing checked finite-word reference, not
-- reconstructed from the machine instruction sequence.
def sourceShift (x : BitVec 8) (count : Nat) : Option Nat :=
  (FixedBitwiseModel.checkedShift BitVec.shiftLeft x (Int.ofNat count)).map
    (fun w => w.toNat)

theorem source_shift_exact (x : BitVec 8) (count : Nat) :
    sourceShift x count =
      if count < 8 then some ((x <<< count).toNat) else none := by
  by_cases h : count < 8
  В· have valid : FixedBitwiseModel.ValidCount 8 (Int.ofNat count) := by
      unfold FixedBitwiseModel.ValidCount
      omega
    simp [sourceShift,FixedBitwiseModel.checkedShift,valid,h]
  В· have invalid : В¬ FixedBitwiseModel.ValidCount 8 (Int.ofNat count) := by
      unfold FixedBitwiseModel.ValidCount
      omega
    simp [sourceShift,FixedBitwiseModel.checkedShift,invalid,h]

theorem guard_preserves_count (count : Nat) (h : count < 8) :
    count % 64 = count := by
  apply Nat.mod_eq_of_lt
  omega

theorem truncation_commutes (x count : Nat) :
    ((x * 2^count) % 2^64) % 256 = (x * 2^count) % 256 := by
  exact Nat.mod_mod_of_dvd _ (by decide : 256 в€Ј 2^64)

-- This conclusion quantifies over *every* finite u8 value, every u64
-- count, and any prior RCX; compare the whole RAX/RCX values, not exit8.
def sourceOutcome (b : Binding) (x : BitVec 8) (count : BitVec 64) : Outcome :=
  match sourceShift x count.toNat with
  | some value => .next (b.start+36) вџЁvalue,count.toNatвџ©
  | none => .branchFailure b.trap вџЁ8,count.toNatвџ©

theorem micro_refines_source (b : Binding) (x : BitVec 8) (count : BitVec 64)
    (oldRcx : Nat) :
    runMicro b count.toNat oldRcx x.toNat = sourceOutcome b x count := by
  unfold sourceOutcome
  rw [source_shift_exact]
  by_cases h : count.toNat < 8
  В· have n := guard_preserves_count count.toNat h
    simp [runMicro,movBound,movCount,cmpBorrow,loadScratch,shl64,movzxByte,
      h,n,truncation_commutes,FixedBitwiseModel.left_truncates,Nat.shiftLeft_eq]
  В· simp [runMicro,movBound,movCount,cmpBorrow,h]

def runBytes (raw : List Nat) (b : Binding) (x : BitVec 8)
    (count : BitVec 64) (oldRcx : Nat) : Option Outcome :=
  (decode raw b).map (fun d => runMicro d count.toNat oldRcx x.toNat)

theorem decoded_packet_refines_source (raw : List Nat) (b : Binding)
    (h : decode raw b = some b) (x : BitVec 8) (count : BitVec 64) (oldRcx : Nat) :
    runBytes raw b x count oldRcx = some (sourceOutcome b x count) := by
  simp [runBytes,h,micro_refines_source]

-- Concrete byte-admission diagnostics, not the universal theorem above.
def exampleBinding : Binding :=
  вџЁ4096,4134,-16,32,вџЁ16,0,0,0вџ©,вџЁ240,255,255,255вџ©вџ©

-- Separate fixed diagnostic bytes, not a byte fixture obtained by invoking
-- the checker or by compiling a program. These only exercise the decoder.
def literalPacket : List Nat :=
  [0x48,0x89,0xc1,0x48,0xb8,8,0,0,0,0,0,0,0,0x48,0x39,0xc1,
   0x0f,0x83,16,0,0,0,0x48,0x8b,0x85,240,255,255,255,
   0x48,0xd3,0xe0,0x48,0x0f,0xb6,0xc0]

-- decode's result contains a Binding; no equality instance for Binding is
-- necessary to compare the admission bit.
def admits (raw : List Nat) (b : Binding) : Bool := (decode raw b).isSome

theorem literal_packet_accepted :
    admits literalPacket exampleBinding = true := by decide

theorem wrong_guard_opcode_rejected :
    admits (literalPacket.set 17 0x82) exampleBinding = false := by decide

theorem wrong_full_count_bound_rejected :
    admits (literalPacket.set 5 16) exampleBinding = false := by decide

theorem wrong_branch_target_rejected :
    admits (literalPacket.set 18 17) exampleBinding = false := by decide

theorem wrong_scratch_offset_rejected :
    admits (literalPacket.set 25 248) exampleBinding = false := by decide

theorem wrong_shift_opcode_rejected :
    admits (literalPacket.set 31 0xe8) exampleBinding = false := by decide

theorem missing_normalization_rejected :
    admits (literalPacket.take 32) exampleBinding = false := by decide

end OwnO0ShiftRefinement

#print axioms OwnO0ShiftRefinement.decode_sound
#print axioms OwnO0ShiftRefinement.decode_length
#print axioms OwnO0ShiftRefinement.source_shift_exact
#print axioms OwnO0ShiftRefinement.guard_preserves_count
#print axioms OwnO0ShiftRefinement.truncation_commutes
#print axioms OwnO0ShiftRefinement.micro_refines_source
#print axioms OwnO0ShiftRefinement.decoded_packet_refines_source
#print axioms OwnO0ShiftRefinement.literal_packet_accepted
#print axioms OwnO0ShiftRefinement.wrong_guard_opcode_rejected
#print axioms OwnO0ShiftRefinement.wrong_full_count_bound_rejected
#print axioms OwnO0ShiftRefinement.wrong_branch_target_rejected
#print axioms OwnO0ShiftRefinement.wrong_scratch_offset_rejected
#print axioms OwnO0ShiftRefinement.wrong_shift_opcode_rejected
#print axioms OwnO0ShiftRefinement.missing_normalization_rejected
