import Lean

/-! Independent product-value model corresponding to Rable's flat scalar records.
The model does not specify the Rust lowering, ABI representation or machine code. -/
namespace RableRecordModel

structure Interval where
  lower : Int
  upper : Int
  active : Bool

def contains (box : Interval) (x : Int) : Bool :=
  box.active && decide (box.lower ≤ x ∧ x ≤ box.upper)

theorem contains_exact (box : Interval) (x : Int) :
    contains box x = true ↔ box.active = true ∧ box.lower ≤ x ∧ x ≤ box.upper := by
  simp [contains]

theorem inactive (box : Interval) (x : Int) (h : box.active = false) : contains box x = false := by
  simp [contains, h]

theorem contains_endpoint (box : Interval) (h : box.active = true) (order : box.lower ≤ box.upper) :
    contains box box.upper = true := by
  apply (contains_exact box box.upper).mpr
  exact ⟨h, order, Int.le_refl _⟩

structure Sample where
  id : Int
  magnitude : Int
  valid : Bool

def replacement (p : Sample) (id : Int) : Sample :=
  ⟨id, p.magnitude, p.valid⟩

theorem replacement_fields (p : Sample) (id : Int) :
    (replacement p id).id = id ∧ (replacement p id).magnitude = p.magnitude ∧
    (replacement p id).valid = p.valid := by simp [replacement]

theorem copy_source_unchanged (p : Sample) (id : Int) :
    let source := p
    let copy := replacement source id
    source.id = p.id ∧ copy.id = id ∧ source.magnitude = copy.magnitude := by
  simp [replacement]

theorem concrete_copy :
    let p : Sample := ⟨7, -13, true⟩
    let q := replacement p 99
    p.id + q.id + p.magnitude = 93 := by decide

structure SevenWords where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Bool
  f : Int
  g : Int

def mixedSum (p : SevenWords) : Int :=
  if p.e then p.a + p.b + p.c + p.d + p.f + p.g else 0

theorem mixedSum_exact (p : SevenWords) (h : p.e = true) :
    mixedSum p = p.a + p.b + p.c + p.d + p.f + p.g := by simp [mixedSum, h]

theorem mixedSum_concrete : mixedSum ⟨1,2,3,4,true,5,6⟩ = 21 := by decide

theorem false_field_contract :
    ∃ p : Sample, p.id = 7 ∧ p.magnitude ≠ p.id := by
  exact ⟨⟨7, 0, true⟩, by decide, by decide⟩

end RableRecordModel
#print axioms RableRecordModel.contains_exact
#print axioms RableRecordModel.inactive
#print axioms RableRecordModel.contains_endpoint
#print axioms RableRecordModel.replacement_fields
#print axioms RableRecordModel.copy_source_unchanged
#print axioms RableRecordModel.concrete_copy
#print axioms RableRecordModel.mixedSum_exact
#print axioms RableRecordModel.mixedSum_concrete
#print axioms RableRecordModel.false_field_contract
