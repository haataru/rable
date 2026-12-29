import OwnO0ShiftRefinement
/-! Width-compositional extension of the accepted u8 SHL refinement.
    Exactly the unsigned u16/u32/u64 O0 packets. No whole-program, Rust
    implementation or hardware refinement claim. -/
namespace OwnO0WideShiftRefinement

open OwnO0ShiftRefinement

inductive Width where
  | w16 | w32 | w64

def bits : Width -> Nat
  | .w16 => 16
  | .w32 => 32
  | .w64 => 64

def widthOf : Nat -> Option Width
  | 16 => some .w16
  | 32 => some .w32
  | 64 => some .w64
  | _ => none

-- SHL RAX,CL followed by zero extension of AX/EAX; a 64-bit shift
-- is already a canonical full word and has no suffix.
def normalizeBytes : Width -> List Nat
  | .w16 => [0x48,0x0f,0xb7,0xc0]
  | .w32 => [0x89,0xc0]
  | .w64 => []

def packetLength (w : Width) : Nat := 32 + (normalizeBytes w).length

structure WideBinding where
  width : Width
  start : Int
  trap : Int
  scratch : Int
  frameBytes : Int
  branchDisp : Disp32
  scratchDisp : Disp32

def WideBinding.valid (b : WideBinding) : Prop :=
  b.branchDisp.valid ∧ b.scratchDisp.valid ∧
  0 ≤ b.start ∧ b.start + Int.ofNat (packetLength b.width) < 18446744073709551616 ∧
  0 ≤ b.trap ∧ b.trap < 18446744073709551616 ∧
  b.trap = b.start + 22 + b.branchDisp.signed ∧
  (b.trap < b.start ∨ b.start + Int.ofNat (packetLength b.width) ≤ b.trap) ∧
  b.scratch = b.scratchDisp.signed ∧
  0 ≤ b.frameBytes ∧ b.frameBytes ≤ 2048 ∧
  -b.frameBytes ≤ b.scratch ∧ b.scratch ≤ -8 ∧ b.scratch % 8 = 0

instance (b : WideBinding) : Decidable b.valid := by
  unfold WideBinding.valid Disp32.valid
  infer_instance

-- Independently specified whole packet. Unlike the u8 packet, the
-- exact suffix and fallthrough length vary with the source width.
def packetBytes (b : WideBinding) : List Nat :=
  [0x48,0x89,0xc1, 0x48,0xb8,bits b.width,0,0,0,0,0,0,0,
   0x48,0x39,0xc1,0x0f,0x83] ++ b.branchDisp.bytes ++
  [0x48,0x8b,0x85] ++ b.scratchDisp.bytes ++
  [0x48,0xd3,0xe0] ++ normalizeBytes b.width

def decode (raw : List Nat) (b : WideBinding) : Option WideBinding :=
  if raw = packetBytes b ∧ b.valid then some b else none

theorem decode_sound (raw : List Nat) (b : WideBinding)
    (h : decode raw b = some b) : raw = packetBytes b ∧ b.valid := by
  by_cases good : raw = packetBytes b ∧ b.valid
  · exact good
  · simp [decode,good] at h

theorem decode_length (raw : List Nat) (b : WideBinding)
    (h : decode raw b = some b) : raw.length = packetLength b.width := by
  rw [(decode_sound raw b h).1]
  simp [packetBytes,packetLength,Disp32.bytes] <;> omega

def normalize (w : Width) (r : Regs) : Regs :=
  match w with
  | .w16 => {r with rax := r.rax % 65536}
  | .w32 => {r with rax := r.rax % 4294967296}
  | .w64 => r

theorem normalize_shl (w : Width) (x c : Nat) :
    normalize w (shl64 ⟨x,c⟩) =
      ⟨(x * 2^(c % 64)) % 2^(bits w), c⟩ := by
  cases w with
  | w16 =>
    exact congrArg (fun v => Regs.mk v c)
      (Nat.mod_mod_of_dvd _ (by decide : 65536 ∣ 2^64))
  | w32 =>
    exact congrArg (fun v => Regs.mk v c)
      (Nat.mod_mod_of_dvd _ (by decide : 4294967296 ∣ 2^64))
  | w64 => rfl

theorem guard_preserves_count (w : Width) (c : Nat) (h : c < bits w) :
    c % 64 = c := by
  have bound : bits w ≤ 64 := by cases w <;> decide
  apply Nat.mod_eq_of_lt
  omega

def runMicro (b : WideBinding) (count oldRcx lhsWord : Nat) : Outcome :=
  let a := movCount ⟨count,oldRcx⟩
  let r := { a with rax := bits b.width }
  if cmpBorrow r then
    .next (b.start+Int.ofNat (packetLength b.width))
      (normalize b.width (shl64 (loadScratch r lhsWord)))
  else
    .branchFailure b.trap r

def sourceShift (w : Width) (x : BitVec (bits w)) (count : Nat) : Option Nat :=
  (FixedBitwiseModel.checkedShift BitVec.shiftLeft x (count : Int)).map
    (fun v => v.toNat)

theorem source_shift_exact (w : Width) (x : BitVec (bits w)) (count : Nat) :
    sourceShift w x count =
      if count < bits w then some ((x <<< count).toNat) else none := by
  by_cases h : count < bits w
  · have valid : FixedBitwiseModel.ValidCount (bits w) (count : Int) := by
      unfold FixedBitwiseModel.ValidCount
      omega
    simp [sourceShift,FixedBitwiseModel.checkedShift,valid,h]
  · have invalid : ¬ FixedBitwiseModel.ValidCount (bits w) (count : Int) := by
      unfold FixedBitwiseModel.ValidCount
      omega
    simp [sourceShift,FixedBitwiseModel.checkedShift,invalid,h]

def sourceOutcome (b : WideBinding) (x : BitVec (bits b.width))
    (count : BitVec 64) : Outcome :=
  match sourceShift b.width x count.toNat with
  | some value =>
    .next (b.start+Int.ofNat (packetLength b.width)) ⟨value,count.toNat⟩
  | none => .branchFailure b.trap ⟨bits b.width,count.toNat⟩

theorem micro_refines_source (b : WideBinding) (x : BitVec (bits b.width))
    (count : BitVec 64) (oldRcx : Nat) :
    runMicro b count.toNat oldRcx x.toNat = sourceOutcome b x count := by
  unfold sourceOutcome
  rw [source_shift_exact]
  by_cases h : count.toNat < bits b.width
  · have n := guard_preserves_count b.width count.toNat h
    simp [runMicro,movCount,cmpBorrow,loadScratch,h,normalize_shl,n,
      FixedBitwiseModel.left_truncates,Nat.shiftLeft_eq]
  · simp [runMicro,movCount,cmpBorrow,h]

def runBytes (raw : List Nat) (b : WideBinding) (x : BitVec (bits b.width))
    (count : BitVec 64) (oldRcx : Nat) : Option Outcome :=
  if (decode raw b).isSome then some (runMicro b count.toNat oldRcx x.toNat)
  else none

theorem decoded_packet_refines_source (raw : List Nat) (b : WideBinding)
    (h : decode raw b = some b) (x : BitVec (bits b.width))
    (count : BitVec 64) (oldRcx : Nat) :
    runBytes raw b x count oldRcx = some (sourceOutcome b x count) := by
  simp [runBytes,h,micro_refines_source]

def admits (raw : List Nat) (b : WideBinding) : Bool := (decode raw b).isSome

-- Exact bounded decimal data, including actual displacement bytes and
-- original local identities. Source proof binding remains in Rust.
def dispAt (raw : List Nat) (i : Nat) : Option Disp32 := do
  let a <- raw[i]?
  let b <- raw[i+1]?
  let c <- raw[i+2]?
  let d <- raw[i+3]?
  pure { a, b, c, d }

def parseRecord (input : String) : Option (List Nat × WideBinding) := do
  if input.length > 512 then none else
    match input.trim.splitOn " " with
    | "OWN_O0_WIDE_SHIFT_BRIDGE_V1" :: fields =>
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

theorem accepted_record_refines (input : String) (raw : List Nat) (b : WideBinding)
    (parsed : parseRecord input = some (raw,b)) (accepted : acceptRecord input = true)
    (x : BitVec (bits b.width)) (count : BitVec 64) (oldRcx : Nat) :
    runBytes raw b x count oldRcx = some (sourceOutcome b x count) := by
  have a : admits raw b = true := by simpa [acceptRecord,parsed] using accepted
  have h : decode raw b = some b := by
    by_cases good : raw = packetBytes b ∧ b.valid
    · simp [decode,good]
    · simp [admits,decode,good] at a
  exact decoded_packet_refines_source raw b h x count oldRcx

end OwnO0WideShiftRefinement

#print axioms OwnO0WideShiftRefinement.decode_sound
#print axioms OwnO0WideShiftRefinement.decode_length
#print axioms OwnO0WideShiftRefinement.normalize_shl
#print axioms OwnO0WideShiftRefinement.guard_preserves_count
#print axioms OwnO0WideShiftRefinement.source_shift_exact
#print axioms OwnO0WideShiftRefinement.micro_refines_source
#print axioms OwnO0WideShiftRefinement.decoded_packet_refines_source
#print axioms OwnO0WideShiftRefinement.accepted_record_refines

def main (args : List String) : IO UInt32 := do
  match args with
  | [file] =>
    let input <- IO.FS.readFile file
    if OwnO0WideShiftRefinement.acceptRecord input then
      IO.println "OWN_O0_WIDE_SHIFT_ACCEPTED"
      pure 0
    else
      IO.println "OWN_O0_WIDE_SHIFT_REJECTED"
      pure 1
  | _ =>
    IO.println "OWN_O0_WIDE_SHIFT_REJECTED"
    pure 1
