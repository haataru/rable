import OwnO0ShiftRefinement

/-! Independent data-only replay of one actual retained packet. The Rust
    source proof reader binds the original local operands and guard site.
    This parser does not verify its Rust implementation. It reconstructs
    signed displacements from actual bytes, requires the supplied source
    binding, and then invokes the theorem-backed exact local checker. -/
namespace OwnO0ShiftPacketCheck

open OwnO0ShiftRefinement

def dispAt (raw : List Nat) (i : Nat) : Option Disp32 := do
  let a <- raw[i]?
  let b <- raw[i+1]?
  let c <- raw[i+2]?
  let d <- raw[i+3]?
  pure { a, b, c, d }

-- Only this versioned record is accepted. Integers and bytes are decimal
-- data. All counts/fields are bounded before any packet access; distinct
-- source locals and a separate scratch cell are required.
def parseRecord (input : String) : Option (List Nat × Binding) := do
  if input.length > 512 then none else
    match input.trim.splitOn " " with
    | "OWN_O0_SHIFT_BRIDGE_V1" :: fields =>
      let numbers <- fields.mapM String.toNat?
      match numbers with
      | start :: trap :: frame :: locals :: lhs :: rhs :: block :: statement :: checkId :: raw =>
        if raw.length = 36 ∧ start >= 0x400000 ∧ start < 0x500000 ∧
            trap >= 0x400000 ∧ trap < 0x500000 ∧
            frame <= 2048 ∧ frame % 16 = 0 ∧
            locals <= 256 ∧ lhs < locals ∧ rhs < locals ∧ lhs ≠ rhs ∧
            block < 256 ∧ statement < 16384 ∧ checkId < 4294967296 then
          let branchDisp <- dispAt raw 18
          let scratchDisp <- dispAt raw 25
          pure (raw, {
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

-- This exact executable admission bit is connected to the universal
-- theorem, rather than a second unrelated result checker.
def acceptRecord (input : String) : Bool :=
  match parseRecord input with
  | some (raw,b) => admits raw b
  | none => false

theorem accepted_record_refines (input : String) (raw : List Nat) (b : Binding)
    (parsed : parseRecord input = some (raw,b)) (accepted : acceptRecord input = true)
    (x : BitVec 8) (count : BitVec 64) (oldRcx : Nat) :
    runBytes raw b x count oldRcx = some (sourceOutcome b x count) := by
  have a : admits raw b = true := by simpa [acceptRecord,parsed] using accepted
  have h : decode raw b = some b := by
    by_cases good : raw = packetBytes b ∧ b.valid
    · simp [decode,good]
    · simp [admits,decode,good] at a
  exact decoded_packet_refines_source raw b h x count oldRcx

end OwnO0ShiftPacketCheck

#print axioms OwnO0ShiftPacketCheck.accepted_record_refines

def main (args : List String) : IO UInt32 := do
  match args with
  | [file] =>
    -- The caller creates a private, bounded data file from the exact test.
    let input <- IO.FS.readFile file
    if OwnO0ShiftPacketCheck.acceptRecord input then
      IO.println "OWN_O0_SHIFT_BRIDGE_ACCEPTED"
      pure 0
    else
      IO.println "OWN_O0_SHIFT_BRIDGE_REJECTED"
      pure 1
  | _ =>
    IO.println "OWN_O0_SHIFT_BRIDGE_REJECTED"
    pure 1
