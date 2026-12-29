import OwnO0ShiftRefinement
/-! Local refinement for exact checked signed finite-width left shifts
    across i8/i16/i32/i64. Canonical signed input and stack/PC binding
    are outer assumptions. SHL truncates the full machine word; the
    width-specific suffix restores the canonical source-width result.
    No general hardware, Rust implementation, or whole-program claim. -/
namespace OwnO0SignedShlRefinement

open OwnO0ShiftRefinement

abbrev Width := FixedBitwiseModel.Width

def bits : Width -> Nat := FixedBitwiseModel.bits

def widthOf : Nat -> Option Width
  | 8 => some .w8
  | 16 => some .w16
  | 32 => some .w32
  | 64 => some .w64
  | _ => none

-- SHL RAX,CL followed by the exact signed-width canonicalization.
def normalizeBytes : Width -> List Nat
  | .w8 => [0x48,0x0f,0xbe,0xc0]
  | .w16 => [0x48,0x0f,0xbf,0xc0]
  | .w32 => [0x48,0x63,0xc0]
  | .w64 => []

def packetLength (w : Width) : Nat := 32 + (normalizeBytes w).length

theorem width_le (w : Width) : bits w ≤ 64 := by
  cases w <;> decide

structure SignedBinding where
  width : Width
  start : Int
  trap : Int
  scratch : Int
  frameBytes : Int
  branchDisp : Disp32
  scratchDisp : Disp32

def SignedBinding.valid (b : SignedBinding) : Prop :=
  b.branchDisp.valid ∧ b.scratchDisp.valid ∧
  0 ≤ b.start ∧ b.start + Int.ofNat (packetLength b.width) < 18446744073709551616 ∧
  0 ≤ b.trap ∧ b.trap < 18446744073709551616 ∧
  b.trap = b.start + 22 + b.branchDisp.signed ∧
  (b.trap < b.start ∨ b.start + Int.ofNat (packetLength b.width) ≤ b.trap) ∧
  b.scratch = b.scratchDisp.signed ∧
  0 ≤ b.frameBytes ∧ b.frameBytes ≤ 2048 ∧
  -b.frameBytes ≤ b.scratch ∧ b.scratch ≤ -8 ∧ b.scratch % 8 = 0

instance (b : SignedBinding) : Decidable b.valid := by
  unfold SignedBinding.valid Disp32.valid
  infer_instance

-- Independently specified whole packet, including the exact
-- width-dependent normalization and fallthrough length.
def packetBytes (b : SignedBinding) : List Nat :=
  [0x48,0x89,0xc1, 0x48,0xb8,bits b.width,0,0,0,0,0,0,0,
   0x48,0x39,0xc1,0x0f,0x83] ++ b.branchDisp.bytes ++
  [0x48,0x8b,0x85] ++ b.scratchDisp.bytes ++
  [0x48,0xd3,0xe0] ++ normalizeBytes b.width

def decode (raw : List Nat) (b : SignedBinding) : Option SignedBinding :=
  if raw = packetBytes b ∧ b.valid then some b else none

theorem decode_sound (raw : List Nat) (b : SignedBinding)
    (h : decode raw b = some b) : raw = packetBytes b ∧ b.valid := by
  by_cases good : raw = packetBytes b ∧ b.valid
  · exact good
  · simp [decode,good] at h

theorem decode_length (raw : List Nat) (b : SignedBinding)
    (h : decode raw b = some b) : raw.length = packetLength b.width := by
  rw [(decode_sound raw b h).1]
  simp [packetBytes,packetLength,Disp32.bytes] <;> omega

-- The exact low source-width bits of a canonical sign extension
-- equal the original source bitvector. Prove by individual bit.
theorem sign_extend_low_bits (w : Width) (x : BitVec (bits w)) :
    (x.signExtend 64).setWidth (bits w) = x := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hi64 := Nat.lt_of_lt_of_le hi (width_le w)
  rw [BitVec.getElem_setWidth,BitVec.getLsbD_eq_getElem hi64,BitVec.getElem_signExtend hi64]
  simp [hi]

-- Independently model the exact signed suffix, not an arbitrary cast.
-- MOVSX AL/AX and MOVSXD EAX first read the appropriate low bits and
-- sign-extend them; the 64-bit packet has no normalization instruction.
def normalizeWord (w : Width) (word : BitVec 64) : BitVec 64 :=
  match w with
  | .w8 => (word.setWidth 8).signExtend 64
  | .w16 => (word.setWidth 16).signExtend 64
  | .w32 => (word.setWidth 32).signExtend 64
  | .w64 => word

theorem normalizeWord_exact (w : Width) (word : BitVec 64) :
    normalizeWord w word = (word.setWidth (bits w)).signExtend 64 := by
  cases w <;> simp [normalizeWord,bits,FixedBitwiseModel.bits]

-- SHL first applies the full 64-bit shift with masked count; only
-- after it does the width-specific suffix restore signed canonicality.
def shlThenNormalize (w : Width) (r : Regs) : Regs :=
  { r with rax := (normalizeWord w ((BitVec.ofNat 64 r.rax) <<< (r.rcx % 64))).toNat }

theorem shl_canonical (w : Width) (x : BitVec (bits w)) (c : Nat) :
    shlThenNormalize w ⟨(x.signExtend 64).toNat,c⟩ =
      ⟨((x <<< (c % 64)).signExtend 64).toNat,c⟩ := by
  simp only [shlThenNormalize,BitVec.ofNat_toNat,BitVec.setWidth_eq,normalizeWord_exact,
    BitVec.setWidth_shiftLeft_of_le (width_le w),sign_extend_low_bits]

theorem guard_preserves_count (w : Width) (c : Nat) (h : c < bits w) :
    c % 64 = c := by
  have bound := width_le w
  apply Nat.mod_eq_of_lt
  omega

def runMicro (b : SignedBinding) (count oldRcx lhsWord : Nat) : Outcome :=
  let a := movCount ⟨count,oldRcx⟩
  let r := { a with rax := bits b.width }
  if cmpBorrow r then
    .next (b.start+Int.ofNat (packetLength b.width))
      (shlThenNormalize b.width (loadScratch r lhsWord))
  else
    .branchFailure b.trap r

def sourceShift (w : Width) (x : BitVec (bits w)) (count : Nat) : Option Nat :=
  (FixedBitwiseModel.checkedShift BitVec.shiftLeft x (count : Int)).map
    (fun v => (v.signExtend 64).toNat)

theorem source_shift_exact (w : Width) (x : BitVec (bits w)) (count : Nat) :
    sourceShift w x count =
      if count < bits w then some (((x <<< count).signExtend 64).toNat) else none := by
  by_cases h : count < bits w
  · have valid : FixedBitwiseModel.ValidCount (bits w) (count : Int) := by
      unfold FixedBitwiseModel.ValidCount
      omega
    simp [sourceShift,FixedBitwiseModel.checkedShift,valid,h]
  · have invalid : ¬ FixedBitwiseModel.ValidCount (bits w) (count : Int) := by
      unfold FixedBitwiseModel.ValidCount
      omega
    simp [sourceShift,FixedBitwiseModel.checkedShift,invalid,h]

def sourceOutcome (b : SignedBinding) (x : BitVec (bits b.width))
    (count : BitVec 64) : Outcome :=
  match sourceShift b.width x count.toNat with
  | some value =>
    .next (b.start+Int.ofNat (packetLength b.width)) ⟨value,count.toNat⟩
  | none => .branchFailure b.trap ⟨bits b.width,count.toNat⟩

theorem micro_refines_source (b : SignedBinding) (x : BitVec (bits b.width))
    (count : BitVec 64) (oldRcx : Nat) :
    runMicro b count.toNat oldRcx (x.signExtend 64).toNat = sourceOutcome b x count := by
  unfold sourceOutcome
  rw [source_shift_exact]
  by_cases h : count.toNat < bits b.width
  · have n := guard_preserves_count b.width count.toNat h
    simp only [runMicro,movCount,cmpBorrow,loadScratch,h,if_pos,shl_canonical,n]
  · simp [runMicro,movCount,cmpBorrow,h]

def runBytes (raw : List Nat) (b : SignedBinding) (x : BitVec (bits b.width))
    (count : BitVec 64) (oldRcx : Nat) : Option Outcome :=
  if (decode raw b).isSome then some (runMicro b count.toNat oldRcx (x.signExtend 64).toNat)
  else none

theorem decoded_packet_refines_source (raw : List Nat) (b : SignedBinding)
    (h : decode raw b = some b) (x : BitVec (bits b.width))
    (count : BitVec 64) (oldRcx : Nat) :
    runBytes raw b x count oldRcx = some (sourceOutcome b x count) := by
  simp [runBytes,h,micro_refines_source]

def admits (raw : List Nat) (b : SignedBinding) : Bool := (decode raw b).isSome

-- Exact bounded decimal data, including actual displacement bytes and
-- original local identities. Source proof binding remains in Rust.
def dispAt (raw : List Nat) (i : Nat) : Option Disp32 := do
  let a <- raw[i]?
  let b <- raw[i+1]?
  let c <- raw[i+2]?
  let d <- raw[i+3]?
  pure { a, b, c, d }

def parseRecord (input : String) : Option (List Nat × SignedBinding) := do
  if input.length > 512 then none else
    match input.trim.splitOn " " with
    | "OWN_O0_SIGNED_SHL_BRIDGE_V1" :: fields =>
      let numbers <- fields.mapM String.toNat?
      match numbers with
      | width :: start :: trap :: frame :: locals :: lhs :: rhs :: block :: statement :: checkId :: raw =>
        let w <- widthOf width
        if raw.length = packetLength w ∧ start >= 0x400000 ∧ start < 0x500000 ∧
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

theorem accepted_record_refines (input : String) (raw : List Nat) (b : SignedBinding)
    (parsed : parseRecord input = some (raw,b)) (accepted : acceptRecord input = true)
    (x : BitVec (bits b.width)) (count : BitVec 64) (oldRcx : Nat) :
    runBytes raw b x count oldRcx = some (sourceOutcome b x count) := by
  have a : admits raw b = true := by simpa [acceptRecord,parsed] using accepted
  have h : decode raw b = some b := by
    by_cases good : raw = packetBytes b ∧ b.valid
    · simp [decode,good]
    · simp [admits,decode,good] at a
  exact decoded_packet_refines_source raw b h x count oldRcx

end OwnO0SignedShlRefinement

#print axioms OwnO0SignedShlRefinement.decode_sound
#print axioms OwnO0SignedShlRefinement.decode_length
#print axioms OwnO0SignedShlRefinement.width_le
#print axioms OwnO0SignedShlRefinement.sign_extend_low_bits
#print axioms OwnO0SignedShlRefinement.normalizeWord_exact
#print axioms OwnO0SignedShlRefinement.shl_canonical
#print axioms OwnO0SignedShlRefinement.guard_preserves_count
#print axioms OwnO0SignedShlRefinement.source_shift_exact
#print axioms OwnO0SignedShlRefinement.micro_refines_source
#print axioms OwnO0SignedShlRefinement.decoded_packet_refines_source
#print axioms OwnO0SignedShlRefinement.accepted_record_refines

def main (args : List String) : IO UInt32 := do
  match args with
  | [file] =>
    let input <- IO.FS.readFile file
    if OwnO0SignedShlRefinement.acceptRecord input then
      IO.println "OWN_O0_SIGNED_SHL_ACCEPTED"
      pure 0
    else
      IO.println "OWN_O0_SIGNED_SHL_REJECTED"
      pure 1
  | _ =>
    IO.println "OWN_O0_SIGNED_SHL_REJECTED"
    pure 1
