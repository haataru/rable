import OwnO0ShiftRefinement

/-! Local refinement for proof-authorized signed checked addition.
    The original overflow proof is required, not established by ADD bytes.
    No dynamic failure branch is emitted. Canonical sign-extended operands, valid frame,
    and proof-to-source binding are explicit outer assumptions. -/
namespace OwnO0SignedAddRefinement
open OwnO0ShiftRefinement
abbrev Width := FixedBitwiseModel.Width
def bits : Width -> Nat := FixedBitwiseModel.bits
def widthOf : Nat -> Option Width
  | 8 => some .w8
  | 16 => some .w16
  | 32 => some .w32
  | 64 => some .w64
  | _ => none

def packetLength : Nat := 13
structure AddBinding where
  width : Width
  start : Int
  finish : Int
  scratch : Int
  frameBytes : Int
  scratchDisp : Disp32

def AddBinding.valid (b : AddBinding) : Prop :=
  b.scratchDisp.valid ∧
  0 ≤ b.start ∧ b.finish = b.start + Int.ofNat packetLength ∧
  b.finish < 18446744073709551616 ∧
  b.scratch = b.scratchDisp.signed ∧
  0 ≤ b.frameBytes ∧ b.frameBytes ≤ 2048 ∧
  -b.frameBytes ≤ b.scratch ∧ b.scratch ≤ -8 ∧ b.scratch % 8 = 0

instance (b : AddBinding) : Decidable b.valid := by
  unfold AddBinding.valid Disp32.valid
  infer_instance

-- MOV RCX,RAX; MOV RAX,[RBP+disp32]; ADD RAX,RCX.
-- Width-independent packet, no overflow branch or post-result truncation.
def packetBytes (b : AddBinding) : List Nat :=
  [0x48,0x89,0xc1,0x48,0x8b,0x85] ++ b.scratchDisp.bytes ++
  [0x48,0x01,0xc8]

def decode (raw : List Nat) (b : AddBinding) : Option AddBinding :=
  if raw = packetBytes b ∧ b.valid then some b else none

theorem decode_sound (raw : List Nat) (b : AddBinding)
    (h : decode raw b = some b) : raw = packetBytes b ∧ b.valid := by
  by_cases good : raw = packetBytes b ∧ b.valid
  · exact good
  · simp [decode,good] at h

theorem decode_length (raw : List Nat) (b : AddBinding)
    (h : decode raw b = some b) : raw.length = packetLength := by
  rw [(decode_sound raw b h).1]
  rfl

theorem width_le (w : Width) : bits w ≤ 64 := by
  cases w <;> decide

-- Canonical source input word is a sign extension, not a narrow or
-- zero-extended bit pattern.
def canonical (w : Width) (x : BitVec (bits w)) : Nat :=
  (x.signExtend 64).toNat

theorem sign_extend_of_int (w : Width) (x : BitVec (bits w)) :
    x.signExtend 64 = BitVec.ofInt 64 x.toInt := by
  calc
    x.signExtend 64 = BitVec.ofInt 64 (x.signExtend 64).toInt :=
      (BitVec.ofInt_toInt (x := x.signExtend 64)).symm
    _ = BitVec.ofInt 64 x.toInt := by rw [BitVec.toInt_signExtend_of_le (width_le w)]

-- Independently defined source check: exact signed mathematical addition.
def sourceAdd (w : Width) (x y : BitVec (bits w)) : Option Int :=
  FixedBitwiseModel.checkedSignedAdd (bits w) x.toInt y.toInt

theorem source_add_exact (w : Width) (x y : BitVec (bits w)) :
    sourceAdd w x y = if FixedBitwiseModel.FitsSigned (bits w) (x.toInt+y.toInt)
      then some (x.toInt+y.toInt) else none := by
  have hx := FixedBitwiseModel.signed_range x
  have hy := FixedBitwiseModel.signed_range y
  change FixedBitwiseModel.FitsSigned (bits w) x.toInt at hx
  change FixedBitwiseModel.FitsSigned (bits w) y.toInt at hy
  simp only [sourceAdd,FixedBitwiseModel.checkedSignedAdd,hx,hy,true_and]

theorem overflow_not_admitted (w : Width) (x y : BitVec (bits w)) :
    sourceAdd w x y = none ↔ ¬ FixedBitwiseModel.FitsSigned (bits w) (x.toInt+y.toInt) := by
  rw [source_add_exact]
  by_cases h : FixedBitwiseModel.FitsSigned (bits w) (x.toInt+y.toInt) <;> simp [h]

-- ADD r64,r64 is unsigned modulo 2^64 at the word level, regardless
-- of the source signedness or width. Flags are outside this theorem.
def add64 (r : Regs) : Regs :=
  { r with rax := (r.rax + r.rcx) % 2^64 }

def runMicro (b : AddBinding) (rhs oldRcx lhsWord : Nat) : Outcome :=
  .next b.finish (add64 (loadScratch (movCount ⟨rhs,oldRcx⟩) lhsWord))

theorem machine_add_signed_word (w : Width) (x y : BitVec (bits w)) :
    (canonical w x + canonical w y)%2^64 = (BitVec.ofInt 64 (x.toInt+y.toInt)).toNat := by
  unfold canonical
  rw [← BitVec.toNat_add,sign_extend_of_int w x,sign_extend_of_int w y,← BitVec.ofInt_add]

theorem machine_exact (b : AddBinding) (x y : BitVec (bits b.width)) (oldRcx : Nat) :
    runMicro b (canonical b.width y) oldRcx (canonical b.width x) =
      .next b.finish ⟨(BitVec.ofInt 64 (x.toInt+y.toInt)).toNat,canonical b.width y⟩ := by
  change Outcome.next b.finish (Regs.mk ((canonical b.width x+canonical b.width y)%2^64) (canonical b.width y)) = _
  rw [machine_add_signed_word b.width x y]

-- A representable mathematical sum encodes to a canonical source-width
-- word; extending that word to the machine width gives the same bits
-- as directly encoding the mathematical sum in 64 bits.
theorem admitted_word (w : Width) (v : Int) (h : FixedBitwiseModel.FitsSigned (bits w) v) :
    (BitVec.ofInt (bits w) v).toInt = v ∧
    canonical w (BitVec.ofInt (bits w) v) = (BitVec.ofInt 64 v).toNat := by
  have rt := FixedBitwiseModel.signed_value_roundtrip w v h
  change (BitVec.ofInt (bits w) v).toInt = v at rt
  constructor
  · exact rt
  · unfold canonical
    rw [sign_extend_of_int w (BitVec.ofInt (bits w) v),rt]

theorem admitted_refines (b : AddBinding) (x y : BitVec (bits b.width)) (oldRcx : Nat)
    (h : FixedBitwiseModel.FitsSigned (bits b.width) (x.toInt+y.toInt)) :
    sourceAdd b.width x y = some (x.toInt+y.toInt) ∧
    runMicro b (canonical b.width y) oldRcx (canonical b.width x) =
      .next b.finish ⟨canonical b.width (BitVec.ofInt (bits b.width) (x.toInt+y.toInt)),canonical b.width y⟩ := by
  have word := admitted_word b.width (x.toInt+y.toInt) h
  constructor
  · simp [source_add_exact,h]
  · rw [machine_exact,word.2]

-- Outside the source proof's admitted domain, ADD still falls through.
-- The result is exact Euclidean modulo 2^64, not a failure branch.
theorem overflow_machine_wrap (b : AddBinding) (x y : BitVec (bits b.width)) (oldRcx : Nat)
    (h : ¬ FixedBitwiseModel.FitsSigned (bits b.width) (x.toInt+y.toInt)) :
    sourceAdd b.width x y = none ∧
    runMicro b (canonical b.width y) oldRcx (canonical b.width x) =
      .next b.finish ⟨((x.toInt+y.toInt) % (2^64 : Nat)).toNat,canonical b.width y⟩ := by
  exact ⟨(overflow_not_admitted b.width x y).2 h,by rw [machine_exact,BitVec.toNat_ofInt]⟩

def runBytes (raw : List Nat) (b : AddBinding) (x y : BitVec (bits b.width)) (oldRcx : Nat) : Option Outcome :=
  if (decode raw b).isSome then some (runMicro b (canonical b.width y) oldRcx (canonical b.width x)) else none

theorem decoded_packet_refines_source (raw : List Nat) (b : AddBinding)
    (decoded : decode raw b = some b) (x y : BitVec (bits b.width)) (oldRcx : Nat)
    (admitted : FixedBitwiseModel.FitsSigned (bits b.width) (x.toInt+y.toInt)) :
    sourceAdd b.width x y = some (x.toInt+y.toInt) ∧
    runBytes raw b x y oldRcx =
      some (.next b.finish ⟨canonical b.width (BitVec.ofInt (bits b.width) (x.toInt+y.toInt)),canonical b.width y⟩) := by
  have localProof := admitted_refines b x y oldRcx admitted
  exact ⟨localProof.1,by simp [runBytes,decoded,localProof.2]⟩

def dispAt (raw : List Nat) (i : Nat) : Option Disp32 := do
  let a <- raw[i]?
  let b <- raw[i+1]?
  let c <- raw[i+2]?
  let d <- raw[i+3]?
  pure { a, b, c, d }

-- Fixture data carries the exact typed source-bound operands sign-extended minimum
-- and maximum. Signedness is not encoded by ADD itself, and original proof authority
-- is checked by Rust, not inferred from arbitrary metadata.
def parseRecord (input : String) : Option (List Nat × AddBinding) := do
  if input.length > 512 then none else
    match input.trim.splitOn " " with
    | "OWN_O0_SIGNED_ADD_BRIDGE_V1" :: fields =>
      let numbers <- fields.mapM String.toNat?
      match numbers with
      | width :: start :: finish :: frame :: locals :: lhs :: rhs :: block :: statement :: checkId :: leftWord :: rightWord :: raw =>
        let w <- widthOf width
        if raw.length = packetLength ∧ start >= 0x400000 ∧ finish < 0x500000 ∧
            frame ≤ 2048 ∧ frame % 16 = 0 ∧
            locals ≤ 256 ∧ lhs < locals ∧ rhs < locals ∧ lhs ≠ rhs ∧
            block < 256 ∧ statement < 16384 ∧ checkId < 4294967296 ∧
            leftWord+2^(bits w-1) = 2^64 ∧ rightWord+1 = 2^(bits w-1) then
          let scratchDisp <- dispAt raw 6
          pure (raw, {
            width := w
            start := Int.ofNat start
            finish := Int.ofNat finish
            scratch := -(Int.ofNat ((locals+1)*8))
            frameBytes := Int.ofNat frame
            scratchDisp
          })
        else none
      | _ => none
    | _ => none

def acceptRecord (input : String) : Bool :=
  match parseRecord input with
  | some (raw,b) => (decode raw b).isSome
  | none => false

theorem accepted_record_refines (input : String) (raw : List Nat) (b : AddBinding)
    (parsed : parseRecord input = some (raw,b)) (accepted : acceptRecord input = true)
    (x y : BitVec (bits b.width)) (oldRcx : Nat)
    (admitted : FixedBitwiseModel.FitsSigned (bits b.width) (x.toInt+y.toInt)) :
    sourceAdd b.width x y = some (x.toInt+y.toInt) ∧
    runBytes raw b x y oldRcx = some (.next b.finish ⟨canonical b.width (BitVec.ofInt (bits b.width) (x.toInt+y.toInt)),canonical b.width y⟩) := by
  have a : (decode raw b).isSome = true := by simpa [acceptRecord,parsed] using accepted
  have h : decode raw b = some b := by
    by_cases good : raw = packetBytes b ∧ b.valid
    · simp [decode,good]
    · simp [decode,good] at a
  exact decoded_packet_refines_source raw b h x y oldRcx admitted

end OwnO0SignedAddRefinement

#print axioms OwnO0SignedAddRefinement.decode_sound
#print axioms OwnO0SignedAddRefinement.decode_length
#print axioms OwnO0SignedAddRefinement.width_le
#print axioms OwnO0SignedAddRefinement.sign_extend_of_int
#print axioms OwnO0SignedAddRefinement.source_add_exact
#print axioms OwnO0SignedAddRefinement.overflow_not_admitted
#print axioms OwnO0SignedAddRefinement.machine_add_signed_word
#print axioms OwnO0SignedAddRefinement.machine_exact
#print axioms OwnO0SignedAddRefinement.admitted_word
#print axioms OwnO0SignedAddRefinement.admitted_refines
#print axioms OwnO0SignedAddRefinement.overflow_machine_wrap
#print axioms OwnO0SignedAddRefinement.decoded_packet_refines_source
#print axioms OwnO0SignedAddRefinement.accepted_record_refines
def main (args : List String) : IO UInt32 := do
  match args with
  | [file] =>
    let input <- IO.FS.readFile file
    if OwnO0SignedAddRefinement.acceptRecord input then
      IO.println "OWN_O0_SIGNED_ADD_ACCEPTED"
      pure 0
    else
      IO.println "OWN_O0_SIGNED_ADD_REJECTED"
      pure 1
  | _ =>
    IO.println "OWN_O0_SIGNED_ADD_REJECTED"
    pure 1
