import Lean

/-! Independent model of a closed, scalar computation entry. It does not
    define an ELF object, linker, ABI stack, processor, or boot protocol. -/
namespace FreestandingModel

inductive ReturnShape where
  | integer | boolean | unit | aggregate
  deriving DecidableEq

structure EntryMetadata where
  verified : Bool
  total : Bool
  parameterCount : Nat
  result : ReturnShape
  literalTrueOnly : Bool

-- Metadata describes only the boundary gate; a true annotation does not
-- itself establish the referenced function's proof or termination.
def Eligible (e : EntryMetadata) : Prop :=
  e.verified = true ∧ e.total = true ∧ e.parameterCount = 0 ∧
  e.result ≠ .aggregate ∧ e.literalTrueOnly = true

instance (e : EntryMetadata) : Decidable (Eligible e) := by
  unfold Eligible
  infer_instance

theorem closed_entry_allowed : Eligible ⟨true,true,0,.integer,true⟩ := by decide

theorem parameterized_entry_rejected (e : EntryMetadata) (h : e.parameterCount ≠ 0) :
    ¬ Eligible e := fun eligible => h eligible.2.2.1

theorem aggregate_entry_rejected (e : EntryMetadata) (h : e.result = .aggregate) :
    ¬ Eligible e := fun eligible => eligible.2.2.2.1 h

theorem conditional_entry_rejected (e : EntryMetadata) (h : e.literalTrueOnly = false) :
    ¬ Eligible e := by
  intro eligible
  have ht := eligible.2.2.2.2
  rw [h] at ht
  cases ht

theorem unverified_entry_rejected (e : EntryMetadata) (h : e.verified = false) :
    ¬ Eligible e := by
  intro eligible
  have ht := eligible.1
  rw [h] at ht
  cases ht

theorem nontotal_entry_rejected (e : EntryMetadata) (h : e.total = false) :
    ¬ Eligible e := by
  intro eligible
  have ht := eligible.2.1
  rw [h] at ht
  cases ht

-- Unit is the sole source-level input to an entry with no parameters.
def ClosedVerified {A : Type} (body : Unit → Option A) (post : A → Prop) : Prop :=
  ∀ input, ∃ value, body input = some value ∧ post value

theorem closed_input_unique {A : Type} (body : Unit → Option A) (a b : Unit) :
    body a = body b := by
  cases a
  cases b
  rfl

theorem closed_admission_postcondition {A : Type} (body : Unit → Option A)
    (post : A → Prop) (verified : ClosedVerified body post)
    (input : Unit) (value : A) (observed : body input = some value) :
    post value := by
  obtain ⟨w, hw, hp⟩ := verified input
  have eq : w = value := Option.some.inj (hw.symm.trans observed)
  exact eq ▸ hp

def signed64 (n : Int) : Prop :=
  -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807

instance (n : Int) : Decidable (signed64 n) := by
  unfold signed64
  infer_instance

def checkedDouble (x : Int) : Option Int :=
  if signed64 x ∧ signed64 (x+x) then some (x+x) else none

theorem checked_double_contract (x : Int) (h : 0 ≤ x ∧ x ≤ 100) :
    checkedDouble x = some (2*x) ∧ signed64 (2*x) := by
  have safe : signed64 x ∧ signed64 (x+x) := by
    unfold signed64
    omega
  constructor
  · unfold checkedDouble
    rw [if_pos safe]
    congr 1
    omega
  · unfold signed64
    omega

def bootEntry (_ : Unit) : Option Int := checkedDouble 21

theorem boot_entry_observation : bootEntry () = some 42 := by decide

theorem boot_entry_verified :
    ClosedVerified bootEntry (fun x => x = 42 ∧ signed64 x) := by
  intro input
  cases input
  exact ⟨42,boot_entry_observation,by decide⟩

theorem boot_entry_false_postcondition :
    ¬ ClosedVerified bootEntry (fun x => x = 43) := by
  intro falseProof
  have bad := closed_admission_postcondition bootEntry (fun x => x=43)
    falseProof () 42 boot_entry_observation
  omega

def boolEntry (_ : Unit) : Option Bool := some true

theorem bool_entry_verified : ClosedVerified boolEntry (fun b => b = true) :=
  fun _ => ⟨true,rfl,rfl⟩

def unitEntry (_ : Unit) : Option Unit := some ()

theorem unit_entry_verified : ClosedVerified unitEntry (fun _ => True) :=
  fun _ => ⟨(),rfl,True.intro⟩

#print axioms closed_entry_allowed
#print axioms parameterized_entry_rejected
#print axioms aggregate_entry_rejected
#print axioms conditional_entry_rejected
#print axioms unverified_entry_rejected
#print axioms nontotal_entry_rejected
#print axioms closed_input_unique
#print axioms closed_admission_postcondition
#print axioms checked_double_contract
#print axioms boot_entry_observation
#print axioms boot_entry_verified
#print axioms boot_entry_false_postcondition
#print axioms bool_entry_verified
#print axioms unit_entry_verified

end FreestandingModel
