import OwnO0ShiftRefinement

/-! Local refinement for proof-authorized unsigned checked subtraction.
    The original overflow proof is required, not established by SUB bytes.
    No dynamic failure branch is emitted. Canonical operands, valid frame,
    and proof-to-source binding are explicit outer assumptions. -/
namespace OwnO0UnsignedSubRefinement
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
structure SubBinding where
  width : Width
  start : Int
  finish : Int
  scratch : Int
  frameBytes : Int
  scratchDisp : Disp32

def SubBinding.valid (b : SubBinding) : Prop :=
  b.scratchDisp.valid ∧
  0 ≤ b.start ∧ b.finish = b.start + Int.ofNat packetLength ∧
  b.finish < 18446744073709551616 ∧
  b.scratch = b.scratchDisp.signed ∧
  0 ≤ b.frameBytes ∧ b.frameBytes ≤ 2048 ∧
  -b.frameBytes ≤ b.scratch ∧ b.scratch ≤ -8 ∧ b.scratch % 8 = 0

instance (b : SubBinding) : Decidable b.valid := by
  unfold SubBinding.valid Disp32.valid
  infer_instance

-- MOV RCX,RAX; MOV RAX,[RBP+disp32]; SUB RAX,RCX.
-- Width-independent packet, no overflow branch or post-result truncation.
def packetBytes (b : SubBinding) : List Nat :=
  [0x48,0x89,0xc1,0x48,0x8b,0x85] ++ b.scratchDisp.bytes ++
  [0x48,0x29,0xc8]

def decode (raw : List Nat) (b : SubBinding) : Option SubBinding :=
  if raw = packetBytes b ∧ b.valid then some b else none

theorem decode_sound (raw : List Nat) (b : SubBinding)
    (h : decode raw b = some b) : raw = packetBytes b ∧ b.valid := by
  by_cases good : raw = packetBytes b ∧ b.valid
  · exact good
  · simp [decode,good] at h

theorem decode_length (raw : List Nat) (b : SubBinding)
    (h : decode raw b = some b) : raw.length = packetLength := by
  rw [(decode_sound raw b h).1]
  rfl

theorem width_modulus_le (w : Width) : 2^bits w ≤ (2^64 : Nat) := by
  cases w <;> decide

theorem narrow_modulus_le (w : Width) (narrow : bits w < 64) :
    2^bits w ≤ (2^32 : Nat) := by
  cases w <;> simp [bits,FixedBitwiseModel.bits] at narrow ⊢ <;> decide

-- Independent exact mathematical checked source operation: both
-- operands and the mathematical (not truncated) difference must fit.
def sourceSub (w : Width) (x y : BitVec (bits w)) : Option Int :=
  let a : Int := x.toNat
  let b : Int := y.toNat
  if FixedBitwiseModel.FitsUnsigned (bits w) a ∧
      FixedBitwiseModel.FitsUnsigned (bits w) b ∧
      FixedBitwiseModel.FitsUnsigned (bits w) (a-b) then some (a-b) else none

theorem source_sub_exact (w : Width) (x y : BitVec (bits w)) :
    sourceSub w x y =
      if y.toNat ≤ x.toNat then some ((x.toNat : Int)-(y.toNat : Int)) else none := by
  have hx := FixedBitwiseModel.unsigned_range x
  have hy := FixedBitwiseModel.unsigned_range y
  have hxb := x.isLt
  have hs : FixedBitwiseModel.FitsUnsigned (bits w) ((x.toNat : Int) - (y.toNat : Int)) ↔
      y.toNat ≤ x.toNat := by
    unfold FixedBitwiseModel.FitsUnsigned
    omega
  change FixedBitwiseModel.FitsUnsigned (bits w) (x.toNat : Int) at hx
  change FixedBitwiseModel.FitsUnsigned (bits w) (y.toNat : Int) at hy
  simp only [sourceSub,hx,hy,hs,true_and]

theorem underflow_not_admitted (w : Width) (x y : BitVec (bits w)) :
    sourceSub w x y = none ↔ x.toNat < y.toNat := by
  rw [source_sub_exact]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

-- Independent model of SUB r64,r64, the low 64 bits of a
-- two's-complement mathematical difference. Operands are canonical.
-- Flags and subsequent control flow are outside the local theorem.
def sub64 (r : Regs) : Regs :=
  { r with rax := (2^64 + r.rax - r.rcx) % 2^64 }

def runMicro (b : SubBinding) (rhs oldRcx lhsWord : Nat) : Outcome :=
  .next b.finish (sub64 (loadScratch (movCount ⟨rhs,oldRcx⟩) lhsWord))

theorem machine_exact (b : SubBinding) (x y : BitVec (bits b.width)) (oldRcx : Nat) :
    runMicro b y.toNat oldRcx x.toNat =
      .next b.finish ⟨(2^64+x.toNat-y.toNat)%2^64,y.toNat⟩ := by
  rfl

-- The exact source proof must imply representability (rhs <= lhs).
-- Then the emitted full-word SUB gives the exact canonical difference.
theorem admitted_refines (b : SubBinding) (x y : BitVec (bits b.width)) (oldRcx : Nat)
    (h : y.toNat ≤ x.toNat) :
    sourceSub b.width x y = some ((x.toNat-y.toNat : Nat) : Int) ∧
    runMicro b y.toNat oldRcx x.toNat =
      .next b.finish ⟨x.toNat-y.toNat,y.toNat⟩ := by
  have bound := width_modulus_le b.width
  have hx := x.isLt
  have h64 : x.toNat-y.toNat < (2^64 : Nat) := by omega
  have lift : 2^64+x.toNat-y.toNat = (x.toNat-y.toNat)+2^64 := by omega
  constructor
  · rw [source_sub_exact,if_pos h,Int.ofNat_sub h]
  · rw [machine_exact,lift,Nat.add_mod_right,Nat.mod_eq_of_lt h64]

-- Underflow is SOURCE failure; SUB itself always produces a word,
-- namely 2^64 minus the positive mathematical underflow magnitude.
theorem underflow_wrap (b : SubBinding) (x y : BitVec (bits b.width)) (oldRcx : Nat)
    (h : x.toNat < y.toNat) :
    sourceSub b.width x y = none ∧
    runMicro b y.toNat oldRcx x.toNat =
      .next b.finish ⟨2^64-(y.toNat-x.toNat),y.toNat⟩ := by
  have bound := width_modulus_le b.width
  have hy := y.isLt
  have lift : 2^64+x.toNat-y.toNat = 2^64-(y.toNat-x.toNat) := by omega
  have low : 2^64-(y.toNat-x.toNat) < (2^64 : Nat) := by omega
  exact ⟨(underflow_not_admitted b.width x y).2 h,by rw [machine_exact,lift,Nat.mod_eq_of_lt low]⟩

-- For narrow words that wrapped value is additionally noncanonical.
theorem narrow_underflow_noncanonical (b : SubBinding) (x y : BitVec (bits b.width))
    (narrow : bits b.width < 64) (h : x.toNat < y.toNat) :
    2^bits b.width ≤ 2^64-(y.toNat-x.toNat) := by
  have bound := narrow_modulus_le b.width narrow
  have hy := y.isLt
  omega

def runBytes (raw : List Nat) (b : SubBinding) (x y : BitVec (bits b.width)) (oldRcx : Nat) : Option Outcome :=
  if (decode raw b).isSome then some (runMicro b y.toNat oldRcx x.toNat) else none

theorem decoded_packet_refines_source (raw : List Nat) (b : SubBinding)
    (decoded : decode raw b = some b) (x y : BitVec (bits b.width)) (oldRcx : Nat)
    (admitted : y.toNat ≤ x.toNat) :
    sourceSub b.width x y = some (((x.toNat-y.toNat : Nat) : Int)) ∧
    runBytes raw b x y oldRcx = some (.next b.finish ⟨x.toNat-y.toNat,y.toNat⟩) := by
  have localProof := admitted_refines b x y oldRcx admitted
  exact ⟨localProof.1,by simp [runBytes,decoded,localProof.2]⟩

def dispAt (raw : List Nat) (i : Nat) : Option Disp32 := do
  let a <- raw[i]?
  let b <- raw[i+1]?
  let c <- raw[i+2]?
  let d <- raw[i+3]?
  pure { a, b, c, d }

-- Fixture data carries the exact typed source-bound operands max and
-- max-1. Type is not encoded by SUB itself, and original proof authority
-- is checked by Rust, not inferred from arbitrary metadata.
def parseRecord (input : String) : Option (List Nat × SubBinding) := do
  if input.length > 512 then none else
    match input.trim.splitOn " " with
    | "OWN_O0_UNSIGNED_SUB_BRIDGE_V1" :: fields =>
      let numbers <- fields.mapM String.toNat?
      match numbers with
      | width :: start :: finish :: frame :: locals :: lhs :: rhs :: block :: statement :: checkId :: leftWord :: rightWord :: raw =>
        let w <- widthOf width
        if raw.length = packetLength ∧ start >= 0x400000 ∧ finish < 0x500000 ∧
            frame ≤ 2048 ∧ frame % 16 = 0 ∧
            locals ≤ 256 ∧ lhs < locals ∧ rhs < locals ∧ lhs ≠ rhs ∧
            block < 256 ∧ statement < 16384 ∧ checkId < 4294967296 ∧
            leftWord+1 = 2^bits w ∧ rightWord+1 = leftWord then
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

theorem accepted_record_refines (input : String) (raw : List Nat) (b : SubBinding)
    (parsed : parseRecord input = some (raw,b)) (accepted : acceptRecord input = true)
    (x y : BitVec (bits b.width)) (oldRcx : Nat)
    (admitted : y.toNat ≤ x.toNat) :
    sourceSub b.width x y = some (((x.toNat-y.toNat : Nat) : Int)) ∧
    runBytes raw b x y oldRcx = some (.next b.finish ⟨x.toNat-y.toNat,y.toNat⟩) := by
  have a : (decode raw b).isSome = true := by simpa [acceptRecord,parsed] using accepted
  have h : decode raw b = some b := by
    by_cases good : raw = packetBytes b ∧ b.valid
    · simp [decode,good]
    · simp [decode,good] at a
  exact decoded_packet_refines_source raw b h x y oldRcx admitted

end OwnO0UnsignedSubRefinement

#print axioms OwnO0UnsignedSubRefinement.decode_sound
#print axioms OwnO0UnsignedSubRefinement.decode_length
#print axioms OwnO0UnsignedSubRefinement.width_modulus_le
#print axioms OwnO0UnsignedSubRefinement.narrow_modulus_le
#print axioms OwnO0UnsignedSubRefinement.source_sub_exact
#print axioms OwnO0UnsignedSubRefinement.underflow_not_admitted
#print axioms OwnO0UnsignedSubRefinement.machine_exact
#print axioms OwnO0UnsignedSubRefinement.admitted_refines
#print axioms OwnO0UnsignedSubRefinement.underflow_wrap
#print axioms OwnO0UnsignedSubRefinement.narrow_underflow_noncanonical
#print axioms OwnO0UnsignedSubRefinement.decoded_packet_refines_source
#print axioms OwnO0UnsignedSubRefinement.accepted_record_refines
def main (args : List String) : IO UInt32 := do
  match args with
  | [file] =>
    let input <- IO.FS.readFile file
    if OwnO0UnsignedSubRefinement.acceptRecord input then
      IO.println "OWN_O0_UNSIGNED_SUB_ACCEPTED"
      pure 0
    else
      IO.println "OWN_O0_UNSIGNED_SUB_REJECTED"
      pure 1
  | _ =>
    IO.println "OWN_O0_UNSIGNED_SUB_REJECTED"
    pure 1
