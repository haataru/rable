import OwnO0ShiftRefinement

/-! Local refinement for proof-authorized unsigned checked addition.
    The original overflow proof is required, not established by ADD bytes.
    No dynamic failure branch is emitted. Canonical operands, valid frame,
    and proof-to-source binding are explicit outer assumptions. -/
namespace OwnO0UnsignedAddRefinement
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

theorem width_modulus_le (w : Width) : 2^bits w ≤ (2^64 : Nat) := by
  cases w <;> decide

-- Independent exact mathematical checked source operation.
def sourceAdd (w : Width) (x y : BitVec (bits w)) : Option Int :=
  FixedBitwiseModel.checkedUnsignedAdd (bits w) ((x.toNat : Int)) ((y.toNat : Int))

theorem narrow_modulus_le (w : Width) (narrow : bits w < 64) :
    2^bits w ≤ (2^32 : Nat) := by
  cases w <;> simp [bits,FixedBitwiseModel.bits] at narrow ⊢ <;> decide

theorem source_add_exact (w : Width) (x y : BitVec (bits w)) :
    sourceAdd w x y =
      if x.toNat+y.toNat < 2^bits w then some (((x.toNat+y.toNat : Nat) : Int)) else none := by
  have hx := FixedBitwiseModel.unsigned_range x
  have hy := FixedBitwiseModel.unsigned_range y
  have hs : FixedBitwiseModel.FitsUnsigned (bits w) ((x.toNat : Int) + (y.toNat : Int)) ↔
      x.toNat+y.toNat < 2^bits w := by
    unfold FixedBitwiseModel.FitsUnsigned
    omega
  change FixedBitwiseModel.FitsUnsigned (bits w) ((x.toNat : Int)) at hx
  change FixedBitwiseModel.FitsUnsigned (bits w) ((y.toNat : Int)) at hy
  simp only [sourceAdd,FixedBitwiseModel.checkedUnsignedAdd,hx,hy,hs,Int.natCast_add,true_and]

theorem overflow_not_admitted (w : Width) (x y : BitVec (bits w)) :
    sourceAdd w x y = none ↔ 2^bits w ≤ x.toNat+y.toNat := by
  rw [source_add_exact]
  by_cases h : x.toNat+y.toNat < 2^bits w
  · simp [h] <;> omega
  · simp [h] <;> omega

-- ADD r64,r64 returns the low 64 bits, regardless of source width.
-- No flags, other registers, or subsequent control flow are claimed.
def add64 (r : Regs) : Regs :=
  { r with rax := (r.rax + r.rcx) % 2^64 }

def runMicro (b : AddBinding) (rhs oldRcx lhsWord : Nat) : Outcome :=
  .next b.finish (add64 (loadScratch (movCount ⟨rhs,oldRcx⟩) lhsWord))

theorem machine_exact (b : AddBinding) (x y : BitVec (bits b.width)) (oldRcx : Nat) :
    runMicro b y.toNat oldRcx x.toNat =
      .next b.finish ⟨(x.toNat+y.toNat)%2^64,y.toNat⟩ := by
  rfl

-- The exact source proof must imply representability. In that case the
-- full machine word is the exact sum, with no truncation/repair needed.
theorem admitted_refines (b : AddBinding) (x y : BitVec (bits b.width)) (oldRcx : Nat)
    (h : x.toNat+y.toNat < 2^bits b.width) :
    sourceAdd b.width x y = some (((x.toNat+y.toNat : Nat) : Int)) ∧
    runMicro b y.toNat oldRcx x.toNat =
      .next b.finish ⟨x.toNat+y.toNat,y.toNat⟩ := by
  have bound := width_modulus_le b.width
  have h64 : x.toNat+y.toNat < (2^64 : Nat) := Nat.lt_of_lt_of_le h bound
  constructor
  · simp [source_add_exact,h]
  · rw [machine_exact,Nat.mod_eq_of_lt h64]

-- Overflow is a SOURCE failure, not a machine branch. For narrow words,
-- the unrestricted machine result can even be noncanonical.
theorem narrow_overflow_noncanonical (b : AddBinding) (x y : BitVec (bits b.width))
    (oldRcx : Nat) (narrow : bits b.width < 64)
    (h : 2^bits b.width ≤ x.toNat+y.toNat) :
    sourceAdd b.width x y = none ∧
    runMicro b y.toNat oldRcx x.toNat = .next b.finish ⟨x.toNat+y.toNat,y.toNat⟩ := by
  have hx := x.isLt
  have hy := y.isLt
  have bound := narrow_modulus_le b.width narrow
  have h64 : x.toNat+y.toNat < (2^64 : Nat) := by omega
  exact ⟨(overflow_not_admitted b.width x y).2 h, by rw [machine_exact,Nat.mod_eq_of_lt h64]⟩

-- At width 64, overflow wraps modulo 2^64 rather than trapping.
theorem full_overflow_wrap (b : AddBinding) (x y : BitVec (bits b.width))
    (oldRcx : Nat) (full : bits b.width = 64)
    (h : 2^bits b.width ≤ x.toNat+y.toNat) :
    sourceAdd b.width x y = none ∧
    runMicro b y.toNat oldRcx x.toNat =
      .next b.finish ⟨x.toNat+y.toNat-2^64,y.toNat⟩ := by
  have hx := x.isLt
  have hy := y.isLt
  have bound : 2^bits b.width = (2^64 : Nat) := congrArg (fun n : Nat => 2^n) full
  have upper : x.toNat+y.toNat-2^64 < 2^64 := by omega
  have sum : x.toNat+y.toNat = (x.toNat+y.toNat-2^64)+2^64 := by omega
  constructor
  · apply (overflow_not_admitted b.width x y).2
    exact h
  · have wrap : (x.toNat+y.toNat)%2^64 = x.toNat+y.toNat-2^64 := by
      calc
        (x.toNat+y.toNat)%2^64 = ((x.toNat+y.toNat-2^64)+2^64)%2^64 := congrArg (fun n => n%2^64) sum
        _ = x.toNat+y.toNat-2^64 := by rw [Nat.add_mod_right,Nat.mod_eq_of_lt upper]
    rw [machine_exact,wrap]

def runBytes (raw : List Nat) (b : AddBinding) (x y : BitVec (bits b.width)) (oldRcx : Nat) : Option Outcome :=
  if (decode raw b).isSome then some (runMicro b y.toNat oldRcx x.toNat) else none

theorem decoded_packet_refines_source (raw : List Nat) (b : AddBinding)
    (decoded : decode raw b = some b) (x y : BitVec (bits b.width)) (oldRcx : Nat)
    (admitted : x.toNat+y.toNat < 2^bits b.width) :
    sourceAdd b.width x y = some (((x.toNat+y.toNat : Nat) : Int)) ∧
    runBytes raw b x y oldRcx = some (.next b.finish ⟨x.toNat+y.toNat,y.toNat⟩) := by
  have localProof := admitted_refines b x y oldRcx admitted
  exact ⟨localProof.1,by simp [runBytes,decoded,localProof.2]⟩

def dispAt (raw : List Nat) (i : Nat) : Option Disp32 := do
  let a <- raw[i]?
  let b <- raw[i+1]?
  let c <- raw[i+2]?
  let d <- raw[i+3]?
  pure { a, b, c, d }

-- Fixture data carries the exact typed source-bound operands max-1 and
-- one. Type is not encoded by ADD itself, and original proof authority
-- is checked by Rust, not inferred from arbitrary metadata.
def parseRecord (input : String) : Option (List Nat × AddBinding) := do
  if input.length > 512 then none else
    match input.trim.splitOn " " with
    | "OWN_O0_UNSIGNED_ADD_BRIDGE_V1" :: fields =>
      let numbers <- fields.mapM String.toNat?
      match numbers with
      | width :: start :: finish :: frame :: locals :: lhs :: rhs :: block :: statement :: checkId :: leftWord :: rightWord :: raw =>
        let w <- widthOf width
        if raw.length = packetLength ∧ start >= 0x400000 ∧ finish < 0x500000 ∧
            frame ≤ 2048 ∧ frame % 16 = 0 ∧
            locals ≤ 256 ∧ lhs < locals ∧ rhs < locals ∧ lhs ≠ rhs ∧
            block < 256 ∧ statement < 16384 ∧ checkId < 4294967296 ∧
            leftWord+2 = 2^bits w ∧ rightWord = 1 then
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
    (admitted : x.toNat+y.toNat < 2^bits b.width) :
    sourceAdd b.width x y = some (((x.toNat+y.toNat : Nat) : Int)) ∧
    runBytes raw b x y oldRcx = some (.next b.finish ⟨x.toNat+y.toNat,y.toNat⟩) := by
  have a : (decode raw b).isSome = true := by simpa [acceptRecord,parsed] using accepted
  have h : decode raw b = some b := by
    by_cases good : raw = packetBytes b ∧ b.valid
    · simp [decode,good]
    · simp [decode,good] at a
  exact decoded_packet_refines_source raw b h x y oldRcx admitted

end OwnO0UnsignedAddRefinement

#print axioms OwnO0UnsignedAddRefinement.decode_sound
#print axioms OwnO0UnsignedAddRefinement.decode_length
#print axioms OwnO0UnsignedAddRefinement.width_modulus_le
#print axioms OwnO0UnsignedAddRefinement.narrow_modulus_le
#print axioms OwnO0UnsignedAddRefinement.source_add_exact
#print axioms OwnO0UnsignedAddRefinement.overflow_not_admitted
#print axioms OwnO0UnsignedAddRefinement.machine_exact
#print axioms OwnO0UnsignedAddRefinement.admitted_refines
#print axioms OwnO0UnsignedAddRefinement.narrow_overflow_noncanonical
#print axioms OwnO0UnsignedAddRefinement.full_overflow_wrap
#print axioms OwnO0UnsignedAddRefinement.decoded_packet_refines_source
#print axioms OwnO0UnsignedAddRefinement.accepted_record_refines

def main (args : List String) : IO UInt32 := do
  match args with
  | [file] =>
    let input <- IO.FS.readFile file
    if OwnO0UnsignedAddRefinement.acceptRecord input then
      IO.println "OWN_O0_UNSIGNED_ADD_ACCEPTED"
      pure 0
    else
      IO.println "OWN_O0_UNSIGNED_ADD_REJECTED"
      pure 1
  | _ =>
    IO.println "OWN_O0_UNSIGNED_ADD_REJECTED"
    pure 1
