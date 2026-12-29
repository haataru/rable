import OwnO0ShiftRefinement
/-! Local refinement for the exact checked unsigned logical right-shift
    packets across u8/u16/u32/u64. Canonical zero-extended source lhs is
    an explicit source/ABI binding assumption. No result normalization is
    emitted after SHR, because zero extension commutes with the shift.
    No general hardware, Rust implementation, or whole-program claim. -/
namespace OwnO0UnsignedShrRefinement

open OwnO0ShiftRefinement

abbrev Width := FixedBitwiseModel.Width

def bits : Width -> Nat := FixedBitwiseModel.bits

def widthOf : Nat -> Option Width
  | 8 => some .w8
  | 16 => some .w16
  | 32 => some .w32
  | 64 => some .w64
  | _ => none

def packetLength : Nat := 32

theorem width_le (w : Width) : bits w ≤ 64 := by
  cases w <;> decide

structure UnsignedBinding where
  width : Width
  start : Int
  trap : Int
  scratch : Int
  frameBytes : Int
  branchDisp : Disp32
  scratchDisp : Disp32

def UnsignedBinding.valid (b : UnsignedBinding) : Prop :=
  b.branchDisp.valid ∧ b.scratchDisp.valid ∧
  0 ≤ b.start ∧ b.start + Int.ofNat packetLength < 18446744073709551616 ∧
  0 ≤ b.trap ∧ b.trap < 18446744073709551616 ∧
  b.trap = b.start + 22 + b.branchDisp.signed ∧
  (b.trap < b.start ∨ b.start + Int.ofNat packetLength ≤ b.trap) ∧
  b.scratch = b.scratchDisp.signed ∧
  0 ≤ b.frameBytes ∧ b.frameBytes ≤ 2048 ∧
  -b.frameBytes ≤ b.scratch ∧ b.scratch ≤ -8 ∧ b.scratch % 8 = 0

instance (b : UnsignedBinding) : Decidable b.valid := by
  unfold UnsignedBinding.valid Disp32.valid
  infer_instance

-- Independently specified whole packet. SHR r64,CL consumes the
-- canonical zero-extended lhs without a MOVZX/normalization suffix.
def packetBytes (b : UnsignedBinding) : List Nat :=
  [0x48,0x89,0xc1, 0x48,0xb8,bits b.width,0,0,0,0,0,0,0,
   0x48,0x39,0xc1,0x0f,0x83] ++ b.branchDisp.bytes ++
  [0x48,0x8b,0x85] ++ b.scratchDisp.bytes ++
  [0x48,0xd3,0xe8]

def decode (raw : List Nat) (b : UnsignedBinding) : Option UnsignedBinding :=
  if raw = packetBytes b ∧ b.valid then some b else none

theorem decode_sound (raw : List Nat) (b : UnsignedBinding)
    (h : decode raw b = some b) : raw = packetBytes b ∧ b.valid := by
  by_cases good : raw = packetBytes b ∧ b.valid
  · exact good
  · simp [decode,good] at h

theorem decode_length (raw : List Nat) (b : UnsignedBinding)
    (h : decode raw b = some b) : raw.length = packetLength := by
  rw [(decode_sound raw b h).1]
  rfl

-- The canonical zero-extended word retains the exact unsigned value;
-- logical right shift commutes with zero extension for every count.
theorem width_modulus_le (w : Width) : 2^bits w ≤ (2^64 : Nat) := by
  cases w <;> decide

theorem zero_extend_word (w : Width) (x : BitVec (bits w)) :
    (x.zeroExtend 64).toNat = x.toNat := by
  have fit : x.toNat < (2^64 : Nat) := Nat.lt_of_lt_of_le x.isLt (width_modulus_le w)
  rw [BitVec.zeroExtend_eq_setWidth,BitVec.toNat_setWidth,Nat.mod_eq_of_lt fit]

theorem zero_extend_shr (w : Width) (x : BitVec (bits w)) (c : Nat) :
    (x.zeroExtend 64) >>> c = (x >>> c).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,zero_extend_word w x,zero_extend_word w (x >>> c),BitVec.toNat_ushiftRight]

-- SHR r64,CL reads the full zero-extended word, uses the low six count
-- bits, and shifts in zeros. Count is guarded before masking.
def shr64 (r : Regs) : Regs :=
  { r with rax := ((BitVec.ofNat 64 r.rax) >>> (r.rcx % 64)).toNat }

theorem shr_canonical (w : Width) (x : BitVec (bits w)) (c : Nat) :
    shr64 ⟨(x.zeroExtend 64).toNat,c⟩ =
      ⟨((x >>> (c % 64)).zeroExtend 64).toNat,c⟩ := by
  simp only [shr64,BitVec.ofNat_toNat,BitVec.setWidth_eq,zero_extend_shr]

theorem guard_preserves_count (w : Width) (c : Nat) (h : c < bits w) :
    c % 64 = c := by
  have bound := width_le w
  apply Nat.mod_eq_of_lt
  omega

def runMicro (b : UnsignedBinding) (count oldRcx lhsWord : Nat) : Outcome :=
  let a := movCount ⟨count,oldRcx⟩
  let r := { a with rax := bits b.width }
  if cmpBorrow r then
    .next (b.start+Int.ofNat packetLength)
      (shr64 (loadScratch r lhsWord))
  else
    .branchFailure b.trap r

def sourceShift (w : Width) (x : BitVec (bits w)) (count : Nat) : Option Nat :=
  (FixedBitwiseModel.checkedShift BitVec.ushiftRight x (count : Int)).map
    (fun v => (v.zeroExtend 64).toNat)

theorem source_shift_exact (w : Width) (x : BitVec (bits w)) (count : Nat) :
    sourceShift w x count =
      if count < bits w then some (((x >>> count).zeroExtend 64).toNat) else none := by
  by_cases h : count < bits w
  · have valid : FixedBitwiseModel.ValidCount (bits w) (count : Int) := by
      unfold FixedBitwiseModel.ValidCount
      omega
    simp [sourceShift,FixedBitwiseModel.checkedShift,valid,h]
  · have invalid : ¬ FixedBitwiseModel.ValidCount (bits w) (count : Int) := by
      unfold FixedBitwiseModel.ValidCount
      omega
    simp [sourceShift,FixedBitwiseModel.checkedShift,invalid,h]

def sourceOutcome (b : UnsignedBinding) (x : BitVec (bits b.width))
    (count : BitVec 64) : Outcome :=
  match sourceShift b.width x count.toNat with
  | some value =>
    .next (b.start+Int.ofNat packetLength) ⟨value,count.toNat⟩
  | none => .branchFailure b.trap ⟨bits b.width,count.toNat⟩

theorem micro_refines_source (b : UnsignedBinding) (x : BitVec (bits b.width))
    (count : BitVec 64) (oldRcx : Nat) :
    runMicro b count.toNat oldRcx (x.zeroExtend 64).toNat = sourceOutcome b x count := by
  unfold sourceOutcome
  rw [source_shift_exact]
  by_cases h : count.toNat < bits b.width
  · have n := guard_preserves_count b.width count.toNat h
    simp only [runMicro,movCount,cmpBorrow,loadScratch,h,if_pos,shr_canonical,n]
  · simp [runMicro,movCount,cmpBorrow,h]

def runBytes (raw : List Nat) (b : UnsignedBinding) (x : BitVec (bits b.width))
    (count : BitVec 64) (oldRcx : Nat) : Option Outcome :=
  if (decode raw b).isSome then some (runMicro b count.toNat oldRcx (x.zeroExtend 64).toNat)
  else none

theorem decoded_packet_refines_source (raw : List Nat) (b : UnsignedBinding)
    (h : decode raw b = some b) (x : BitVec (bits b.width))
    (count : BitVec 64) (oldRcx : Nat) :
    runBytes raw b x count oldRcx = some (sourceOutcome b x count) := by
  unfold runBytes
  rw [h]
  change some (runMicro b count.toNat oldRcx (x.zeroExtend 64).toNat) = _
  rw [micro_refines_source]

def admits (raw : List Nat) (b : UnsignedBinding) : Bool := (decode raw b).isSome

-- Exact bounded decimal data, including actual displacement bytes and
-- original local identities. Source proof binding remains in Rust.
def dispAt (raw : List Nat) (i : Nat) : Option Disp32 := do
  let a <- raw[i]?
  let b <- raw[i+1]?
  let c <- raw[i+2]?
  let d <- raw[i+3]?
  pure { a, b, c, d }

def parseRecord (input : String) : Option (List Nat × UnsignedBinding) := do
  if input.length > 512 then none else
    match input.trim.splitOn " " with
    | "OWN_O0_UNSIGNED_SHR_BRIDGE_V1" :: fields =>
      let numbers <- fields.mapM String.toNat?
      match numbers with
      | width :: start :: trap :: frame :: locals :: lhs :: rhs :: block :: statement :: checkId :: raw =>
        let w <- widthOf width
        if raw.length = packetLength ∧ start >= 0x400000 ∧ start < 0x500000 ∧
            trap >= 0x400000 ∧ trap < 0x500000 ∧
            frame ≤ 2048 ∧ frame % 16 = 0 ∧
            locals ≤ 256 ∧ lhs < locals ∧ rhs < locals ∧ lhs ≠ rhs ∧
            block < 256 ∧ statement < 16384 ∧ checkId < 4294967296 then
          let branchDisp <- dispAt raw 18
          let scratchDisp <- dispAt raw 25
          pure (raw, {
            width := w
            start := Int.ofNat start
            trap := Int.ofNat trap
            scratch := -(Int.ofNat ((locals+1)*8))
            frameBytes := Int.ofNat frame
            branchDisp
            scratchDisp
          })
        else none
      | _ => none
    | _ => none

def acceptRecord (input : String) : Bool :=
  match parseRecord input with
  | some (raw,b) => admits raw b
  | none => false

theorem accepted_record_refines (input : String) (raw : List Nat) (b : UnsignedBinding)
    (parsed : parseRecord input = some (raw,b)) (accepted : acceptRecord input = true)
    (x : BitVec (bits b.width)) (count : BitVec 64) (oldRcx : Nat) :
    runBytes raw b x count oldRcx = some (sourceOutcome b x count) := by
  have a : admits raw b = true := by simpa [acceptRecord,parsed] using accepted
  have h : decode raw b = some b := by
    by_cases good : raw = packetBytes b ∧ b.valid
    · simp [decode,good]
    · simp [admits,decode,good] at a
  exact decoded_packet_refines_source raw b h x count oldRcx

end OwnO0UnsignedShrRefinement

#print axioms OwnO0UnsignedShrRefinement.decode_sound
#print axioms OwnO0UnsignedShrRefinement.decode_length
#print axioms OwnO0UnsignedShrRefinement.width_le
#print axioms OwnO0UnsignedShrRefinement.width_modulus_le
#print axioms OwnO0UnsignedShrRefinement.zero_extend_word
#print axioms OwnO0UnsignedShrRefinement.zero_extend_shr
#print axioms OwnO0UnsignedShrRefinement.shr_canonical
#print axioms OwnO0UnsignedShrRefinement.guard_preserves_count
#print axioms OwnO0UnsignedShrRefinement.source_shift_exact
#print axioms OwnO0UnsignedShrRefinement.micro_refines_source
#print axioms OwnO0UnsignedShrRefinement.decoded_packet_refines_source
#print axioms OwnO0UnsignedShrRefinement.accepted_record_refines

def main (args : List String) : IO UInt32 := do
  match args with
  | [file] =>
    let input <- IO.FS.readFile file
    if OwnO0UnsignedShrRefinement.acceptRecord input then
      IO.println "OWN_O0_UNSIGNED_SHR_ACCEPTED"
      pure 0
    else
      IO.println "OWN_O0_UNSIGNED_SHR_REJECTED"
      pure 1
  | _ =>
    IO.println "OWN_O0_UNSIGNED_SHR_REJECTED"
    pure 1
