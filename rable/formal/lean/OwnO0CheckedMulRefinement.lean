import OwnO0ShiftRefinement

/-! Local refinement for proof-authorized signed and unsigned checked multiplication.
    The original overflow proof is required, not established by IMUL bytes.
    No dynamic failure branch is emitted. Canonical source-typed operands, valid frame,
    and proof-to-source binding are explicit outer assumptions. -/
namespace OwnO0CheckedMulRefinement
open OwnO0ShiftRefinement
abbrev Width := FixedBitwiseModel.Width
def bits : Width -> Nat := FixedBitwiseModel.bits
def widthOf : Nat -> Option Width
  | 8 => some .w8
  | 16 => some .w16
  | 32 => some .w32
  | 64 => some .w64
  | _ => none

def packetLength : Nat := 14
structure MulBinding where
  width : Width
  signed : Bool
  start : Int
  finish : Int
  scratch : Int
  frameBytes : Int
  scratchDisp : Disp32

def MulBinding.valid (b : MulBinding) : Prop :=
  b.scratchDisp.valid ∧
  0 ≤ b.start ∧ b.finish = b.start + Int.ofNat packetLength ∧
  b.finish < 18446744073709551616 ∧
  b.scratch = b.scratchDisp.signed ∧
  0 ≤ b.frameBytes ∧ b.frameBytes ≤ 2048 ∧
  -b.frameBytes ≤ b.scratch ∧ b.scratch ≤ -8 ∧ b.scratch % 8 = 0

instance (b : MulBinding) : Decidable b.valid := by
  unfold MulBinding.valid Disp32.valid
  infer_instance

-- MOV RCX,RAX; MOV RAX,[RBP+disp32]; IMUL RAX,RCX.
-- Width-independent packet, no overflow branch or post-result truncation.
def packetBytes (b : MulBinding) : List Nat :=
  [0x48,0x89,0xc1,0x48,0x8b,0x85] ++ b.scratchDisp.bytes ++
  [0x48,0x0f,0xaf,0xc1]

def decode (raw : List Nat) (b : MulBinding) : Option MulBinding :=
  if raw = packetBytes b ∧ b.valid then some b else none

theorem decode_sound (raw : List Nat) (b : MulBinding)
    (h : decode raw b = some b) : raw = packetBytes b ∧ b.valid := by
  by_cases good : raw = packetBytes b ∧ b.valid
  · exact good
  · simp [decode,good] at h

theorem decode_length (raw : List Nat) (b : MulBinding)
    (h : decode raw b = some b) : raw.length = packetLength := by
  rw [(decode_sound raw b h).1]
  rfl

theorem width_le (w : Width) : bits w ≤ 64 := by
  cases w <;> decide

theorem width_modulus_le (w : Width) : 2^bits w ≤ (2^64 : Nat) := by
  cases w <;> decide

-- Independent exact checked mathematical source products. The unsigned
-- natural product is the same mathematical integer product; no narrow
-- modular multiply is used in the source precondition.
def sourceUnsigned (w : Width) (x y : BitVec (bits w)) : Option Int :=
  let v : Int := (x.toNat*y.toNat : Nat)
  if FixedBitwiseModel.FitsUnsigned (bits w) (x.toNat : Int) ∧
      FixedBitwiseModel.FitsUnsigned (bits w) (y.toNat : Int) ∧
      FixedBitwiseModel.FitsUnsigned (bits w) v then some v else none

def sourceSigned (w : Width) (x y : BitVec (bits w)) : Option Int :=
  let v := x.toInt*y.toInt
  if FixedBitwiseModel.FitsSigned (bits w) x.toInt ∧
      FixedBitwiseModel.FitsSigned (bits w) y.toInt ∧
      FixedBitwiseModel.FitsSigned (bits w) v then some v else none

theorem unsigned_product_int (w : Width) (x y : BitVec (bits w)) :
    ((x.toNat*y.toNat : Nat) : Int) = (x.toNat : Int)*(y.toNat : Int) :=
  Int.natCast_mul _ _

theorem source_unsigned_exact (w : Width) (x y : BitVec (bits w)) :
    sourceUnsigned w x y = if x.toNat*y.toNat < 2^bits w
      then some ((x.toNat*y.toNat : Nat) : Int) else none := by
  have hx := FixedBitwiseModel.unsigned_range x
  have hy := FixedBitwiseModel.unsigned_range y
  change FixedBitwiseModel.FitsUnsigned (bits w) (x.toNat : Int) at hx
  change FixedBitwiseModel.FitsUnsigned (bits w) (y.toNat : Int) at hy
  have hs : FixedBitwiseModel.FitsUnsigned (bits w) ((x.toNat*y.toNat : Nat) : Int) ↔
      x.toNat*y.toNat < 2^bits w := by
    unfold FixedBitwiseModel.FitsUnsigned
    omega
  simp only [sourceUnsigned,hx,hy,hs,true_and]

theorem source_signed_exact (w : Width) (x y : BitVec (bits w)) :
    sourceSigned w x y = if FixedBitwiseModel.FitsSigned (bits w) (x.toInt*y.toInt)
      then some (x.toInt*y.toInt) else none := by
  have hx := FixedBitwiseModel.signed_range x
  have hy := FixedBitwiseModel.signed_range y
  change FixedBitwiseModel.FitsSigned (bits w) x.toInt at hx
  change FixedBitwiseModel.FitsSigned (bits w) y.toInt at hy
  simp only [sourceSigned,hx,hy,true_and]

theorem unsigned_overflow_not_admitted (w : Width) (x y : BitVec (bits w)) :
    sourceUnsigned w x y = none ↔ 2^bits w ≤ x.toNat*y.toNat := by
  rw [source_unsigned_exact]
  by_cases h : x.toNat*y.toNat < 2^bits w <;> simp [h] <;> omega

theorem signed_overflow_not_admitted (w : Width) (x y : BitVec (bits w)) :
    sourceSigned w x y = none ↔ ¬ FixedBitwiseModel.FitsSigned (bits w) (x.toInt*y.toInt) := by
  rw [source_signed_exact]
  by_cases h : FixedBitwiseModel.FitsSigned (bits w) (x.toInt*y.toInt) <;> simp [h]

-- IMUL r64,r64 writes the low 64 bits for either signedness.
-- Independently model that modulo product, not flags or a source guard.
def imul64 (r : Regs) : Regs :=
  { r with rax := (r.rax*r.rcx)%2^64 }

def runMicro (b : MulBinding) (rhs oldRcx lhsWord : Nat) : Outcome :=
  .next b.finish (imul64 (loadScratch (movCount ⟨rhs,oldRcx⟩) lhsWord))

theorem unsigned_machine_exact (b : MulBinding) (x y : BitVec (bits b.width)) (oldRcx : Nat) :
    runMicro b y.toNat oldRcx x.toNat =
      .next b.finish ⟨(x.toNat*y.toNat)%2^64,y.toNat⟩ := by
  rfl

theorem unsigned_admitted (b : MulBinding) (x y : BitVec (bits b.width)) (oldRcx : Nat)
    (h : x.toNat*y.toNat < 2^bits b.width) :
    sourceUnsigned b.width x y = some ((x.toNat*y.toNat : Nat) : Int) ∧
    runMicro b y.toNat oldRcx x.toNat =
      .next b.finish ⟨x.toNat*y.toNat,y.toNat⟩ := by
  have fit : x.toNat*y.toNat < (2^64 : Nat) := Nat.lt_of_lt_of_le h (width_modulus_le b.width)
  constructor
  · simp [source_unsigned_exact,h]
  · rw [unsigned_machine_exact,Nat.mod_eq_of_lt fit]

theorem unsigned_overflow_wrap (b : MulBinding) (x y : BitVec (bits b.width)) (oldRcx : Nat)
    (h : 2^bits b.width ≤ x.toNat*y.toNat) :
    sourceUnsigned b.width x y = none ∧
    runMicro b y.toNat oldRcx x.toNat =
      .next b.finish ⟨(x.toNat*y.toNat)%2^64,y.toNat⟩ := by
  exact ⟨(unsigned_overflow_not_admitted b.width x y).2 h,unsigned_machine_exact b x y oldRcx⟩

-- Signed canonical input word. The full machine product is the encoding
-- of the mathematical signed product, modulo 2^64.
def canonical (w : Width) (x : BitVec (bits w)) : Nat := (x.signExtend 64).toNat

theorem sign_extend_of_int (w : Width) (x : BitVec (bits w)) :
    x.signExtend 64 = BitVec.ofInt 64 x.toInt := by
  calc
    x.signExtend 64 = BitVec.ofInt 64 (x.signExtend 64).toInt :=
      (BitVec.ofInt_toInt (x := x.signExtend 64)).symm
    _ = BitVec.ofInt 64 x.toInt := by rw [BitVec.toInt_signExtend_of_le (width_le w)]

theorem signed_machine_word (w : Width) (x y : BitVec (bits w)) :
    (canonical w x * canonical w y)%2^64 = (BitVec.ofInt 64 (x.toInt*y.toInt)).toNat := by
  unfold canonical
  rw [← BitVec.toNat_mul,sign_extend_of_int w x,sign_extend_of_int w y,← BitVec.ofInt_mul]

theorem signed_machine_exact (b : MulBinding) (x y : BitVec (bits b.width)) (oldRcx : Nat) :
    runMicro b (canonical b.width y) oldRcx (canonical b.width x) =
      .next b.finish ⟨(BitVec.ofInt 64 (x.toInt*y.toInt)).toNat,canonical b.width y⟩ := by
  change Outcome.next b.finish (Regs.mk ((canonical b.width x*canonical b.width y)%2^64) (canonical b.width y)) = _
  rw [signed_machine_word b.width x y]

theorem signed_admitted_word (w : Width) (v : Int) (h : FixedBitwiseModel.FitsSigned (bits w) v) :
    (BitVec.ofInt (bits w) v).toInt = v ∧
    canonical w (BitVec.ofInt (bits w) v) = (BitVec.ofInt 64 v).toNat := by
  have rt := FixedBitwiseModel.signed_value_roundtrip w v h
  change (BitVec.ofInt (bits w) v).toInt = v at rt
  constructor
  · exact rt
  · unfold canonical
    rw [sign_extend_of_int w (BitVec.ofInt (bits w) v),rt]

theorem signed_admitted (b : MulBinding) (x y : BitVec (bits b.width)) (oldRcx : Nat)
    (h : FixedBitwiseModel.FitsSigned (bits b.width) (x.toInt*y.toInt)) :
    sourceSigned b.width x y = some (x.toInt*y.toInt) ∧
    runMicro b (canonical b.width y) oldRcx (canonical b.width x) =
      .next b.finish ⟨canonical b.width (BitVec.ofInt (bits b.width) (x.toInt*y.toInt)),canonical b.width y⟩ := by
  have word := signed_admitted_word b.width (x.toInt*y.toInt) h
  constructor
  · simp [source_signed_exact,h]
  · rw [signed_machine_exact,word.2]

theorem signed_overflow_wrap (b : MulBinding) (x y : BitVec (bits b.width)) (oldRcx : Nat)
    (h : ¬ FixedBitwiseModel.FitsSigned (bits b.width) (x.toInt*y.toInt)) :
    sourceSigned b.width x y = none ∧
    runMicro b (canonical b.width y) oldRcx (canonical b.width x) =
      .next b.finish ⟨((x.toInt*y.toInt) % (2^64 : Nat)).toNat,canonical b.width y⟩ := by
  exact ⟨(signed_overflow_not_admitted b.width x y).2 h,by rw [signed_machine_exact,BitVec.toNat_ofInt]⟩

def runBytes (raw : List Nat) (b : MulBinding) (rhs oldRcx lhs : Nat) : Option Outcome :=
  if (decode raw b).isSome then some (runMicro b rhs oldRcx lhs) else none

theorem decoded_unsigned_refines (raw : List Nat) (b : MulBinding)
    (decoded : decode raw b = some b) (x y : BitVec (bits b.width)) (oldRcx : Nat)
    (admitted : x.toNat*y.toNat < 2^bits b.width) :
    sourceUnsigned b.width x y = some ((x.toNat*y.toNat : Nat) : Int) ∧
    runBytes raw b y.toNat oldRcx x.toNat = some (.next b.finish ⟨x.toNat*y.toNat,y.toNat⟩) := by
  have localProof := unsigned_admitted b x y oldRcx admitted
  exact ⟨localProof.1,by simp [runBytes,decoded,localProof.2]⟩

theorem decoded_signed_refines (raw : List Nat) (b : MulBinding)
    (decoded : decode raw b = some b) (x y : BitVec (bits b.width)) (oldRcx : Nat)
    (admitted : FixedBitwiseModel.FitsSigned (bits b.width) (x.toInt*y.toInt)) :
    sourceSigned b.width x y = some (x.toInt*y.toInt) ∧
    runBytes raw b (canonical b.width y) oldRcx (canonical b.width x) =
      some (.next b.finish ⟨canonical b.width (BitVec.ofInt (bits b.width) (x.toInt*y.toInt)),canonical b.width y⟩) := by
  have localProof := signed_admitted b x y oldRcx admitted
  exact ⟨localProof.1,by simp [runBytes,decoded,localProof.2]⟩

def dispAt (raw : List Nat) (i : Nat) : Option Disp32 := do
  let a <- raw[i]?
  let b <- raw[i+1]?
  let c <- raw[i+2]?
  let d <- raw[i+3]?
  pure { a, b, c, d }

-- Fixture data carries the exact typed source-bound operands max/2 or
-- signed min/2, and two. Signedness is not encoded by IMUL, and original proof authority
-- is checked by Rust, not inferred from arbitrary metadata.
def parseRecord (input : String) : Option (List Nat × MulBinding) := do
  if input.length > 512 then none else
    match input.trim.splitOn " " with
    | "OWN_O0_CHECKED_MUL_BRIDGE_V1" :: fields =>
      let numbers <- fields.mapM String.toNat?
      match numbers with
      | width :: sign :: start :: finish :: frame :: locals :: lhs :: rhs :: block :: statement :: checkId :: leftWord :: rightWord :: raw =>
        let w <- widthOf width
        if raw.length = packetLength ∧ start >= 0x400000 ∧ finish < 0x500000 ∧
            frame ≤ 2048 ∧ frame % 16 = 0 ∧
            locals ≤ 256 ∧ lhs < locals ∧ rhs < locals ∧ lhs ≠ rhs ∧
            block < 256 ∧ statement < 16384 ∧ checkId < 4294967296 ∧
            ((sign = 0 ∧ leftWord*2+2 = 2^bits w) ∨
             (sign = 1 ∧ leftWord+2^(bits w-2) = 2^64)) ∧ rightWord = 2 then
          let scratchDisp <- dispAt raw 6
          pure (raw, {
            width := w
            signed := sign == 1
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

theorem accepted_record_decodes (input : String) (raw : List Nat) (b : MulBinding)
    (parsed : parseRecord input = some (raw,b)) (accepted : acceptRecord input = true) :
    decode raw b = some b := by
  have a : (decode raw b).isSome = true := by simpa [acceptRecord,parsed] using accepted
  by_cases good : raw = packetBytes b ∧ b.valid
  · simp [decode,good]
  · simp [decode,good] at a

theorem accepted_record_unsigned_refines (input : String) (raw : List Nat) (b : MulBinding)
    (parsed : parseRecord input = some (raw,b)) (accepted : acceptRecord input = true)
    (unsigned : b.signed = false) (x y : BitVec (bits b.width)) (oldRcx : Nat)
    (admitted : x.toNat*y.toNat < 2^bits b.width) :
    b.signed = false ∧ sourceUnsigned b.width x y = some ((x.toNat*y.toNat : Nat) : Int) ∧
    runBytes raw b y.toNat oldRcx x.toNat = some (.next b.finish ⟨x.toNat*y.toNat,y.toNat⟩) := by
  exact ⟨unsigned,decoded_unsigned_refines raw b (accepted_record_decodes input raw b parsed accepted) x y oldRcx admitted⟩

theorem accepted_record_signed_refines (input : String) (raw : List Nat) (b : MulBinding)
    (parsed : parseRecord input = some (raw,b)) (accepted : acceptRecord input = true)
    (signed : b.signed = true) (x y : BitVec (bits b.width)) (oldRcx : Nat)
    (admitted : FixedBitwiseModel.FitsSigned (bits b.width) (x.toInt*y.toInt)) :
    b.signed = true ∧ sourceSigned b.width x y = some (x.toInt*y.toInt) ∧
    runBytes raw b (canonical b.width y) oldRcx (canonical b.width x) =
      some (.next b.finish ⟨canonical b.width (BitVec.ofInt (bits b.width) (x.toInt*y.toInt)),canonical b.width y⟩) := by
  exact ⟨signed,decoded_signed_refines raw b (accepted_record_decodes input raw b parsed accepted) x y oldRcx admitted⟩

end OwnO0CheckedMulRefinement

#print axioms OwnO0CheckedMulRefinement.decode_sound
#print axioms OwnO0CheckedMulRefinement.decode_length
#print axioms OwnO0CheckedMulRefinement.width_le
#print axioms OwnO0CheckedMulRefinement.width_modulus_le
#print axioms OwnO0CheckedMulRefinement.unsigned_product_int
#print axioms OwnO0CheckedMulRefinement.source_unsigned_exact
#print axioms OwnO0CheckedMulRefinement.source_signed_exact
#print axioms OwnO0CheckedMulRefinement.unsigned_overflow_not_admitted
#print axioms OwnO0CheckedMulRefinement.signed_overflow_not_admitted
#print axioms OwnO0CheckedMulRefinement.unsigned_machine_exact
#print axioms OwnO0CheckedMulRefinement.unsigned_admitted
#print axioms OwnO0CheckedMulRefinement.unsigned_overflow_wrap
#print axioms OwnO0CheckedMulRefinement.sign_extend_of_int
#print axioms OwnO0CheckedMulRefinement.signed_machine_word
#print axioms OwnO0CheckedMulRefinement.signed_machine_exact
#print axioms OwnO0CheckedMulRefinement.signed_admitted_word
#print axioms OwnO0CheckedMulRefinement.signed_admitted
#print axioms OwnO0CheckedMulRefinement.signed_overflow_wrap
#print axioms OwnO0CheckedMulRefinement.decoded_unsigned_refines
#print axioms OwnO0CheckedMulRefinement.decoded_signed_refines
#print axioms OwnO0CheckedMulRefinement.accepted_record_decodes
#print axioms OwnO0CheckedMulRefinement.accepted_record_unsigned_refines
#print axioms OwnO0CheckedMulRefinement.accepted_record_signed_refines
def main (args : List String) : IO UInt32 := do
  match args with
  | [file] =>
    let input <- IO.FS.readFile file
    if OwnO0CheckedMulRefinement.acceptRecord input then
      IO.println "OWN_O0_CHECKED_MUL_ACCEPTED"
      pure 0
    else
      IO.println "OWN_O0_CHECKED_MUL_REJECTED"
      pure 1
  | _ =>
    IO.println "OWN_O0_CHECKED_MUL_REJECTED"
    pure 1
