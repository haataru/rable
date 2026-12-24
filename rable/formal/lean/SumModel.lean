import Lean

/-! Independent mathematical sum model for a heterogeneous flat payload enum.
The model establishes tag/payload separation and canonical inactive slots,
not the Rust implementation or native representation. -/
namespace RableSumModel

inductive Reply where
  | none
  | fail (code : Int)
  | ok (count : Int) (valid : Bool)
  deriving DecidableEq

structure Layout where
  tag : Nat
  code : Int
  count : Int
  valid : Bool
  deriving DecidableEq

def encode : Reply → Layout
  | .none => ⟨0, 0, 0, false⟩
  | .fail c => ⟨1, c, 0, false⟩
  | .ok n b => ⟨2, 0, n, b⟩

def decode (l : Layout) : Option Reply :=
  match l.tag with
  | 0 => if l.code = 0 ∧ l.count = 0 ∧ l.valid = false then some .none else .none
  | 1 => if l.count = 0 ∧ l.valid = false then some (.fail l.code) else .none
  | 2 => if l.code = 0 then some (.ok l.count l.valid) else .none
  | _ => .none

theorem roundtrip (r : Reply) : decode (encode r) = some r := by cases r <;> simp [encode, decode]

theorem tag_range (r : Reply) : (encode r).tag < 3 := by cases r <;> simp [encode]

theorem encode_injective (r s : Reply) (h : encode r = encode s) : r = s := by
  have d := congrArg decode h
  rw [roundtrip, roundtrip] at d
  exact Option.some.inj d

theorem fail_inactive (c : Int) : (encode (.fail c)).count = 0 ∧ (encode (.fail c)).valid = false := by simp [encode]

theorem ok_inactive (n : Int) (b : Bool) : (encode (.ok n b)).code = 0 := rfl

theorem bad_inactive_rejected : decode ⟨2, 7, 42, true⟩ = none := by decide

theorem bad_tag_rejected : decode ⟨3, 0, 0, false⟩ = none := by decide

def okCount (r : Reply) : Option Int :=
  match r with
  | .ok n _ => some n
  | _ => none

theorem ok_payload (n : Int) (b : Bool) : okCount (.ok n b) = some n := rfl

theorem fail_payload_not_ok (c : Int) : okCount (.fail c) = none := rfl

theorem unit_payload_not_ok : okCount .none = none := rfl

def score : Reply → Int
  | .none => 0
  | .fail c => c
  | .ok n valid => if valid then n else 0

theorem score_exact (r : Reply) : score r = 0 ∨ (∃ c, r = .fail c ∧ score r = c) ∨ (∃ n, r = .ok n true ∧ score r = n) := by
  cases r with
  | none => exact Or.inl rfl
  | fail c => exact Or.inr (Or.inl ⟨c, rfl, rfl⟩)
  | ok n b => cases b <;> simp [score]

theorem score_ok : score (.ok 42 true) = 42 := rfl

theorem score_fail : score (.fail 7) = 7 := rfl

theorem false_payload_contract : ∃ r : Reply, (encode r).tag = 2 ∧ okCount r ≠ some 0 := by
  exact ⟨.ok 42 true, by decide, by decide⟩

end RableSumModel
#print axioms RableSumModel.roundtrip
#print axioms RableSumModel.tag_range
#print axioms RableSumModel.encode_injective
#print axioms RableSumModel.fail_inactive
#print axioms RableSumModel.ok_inactive
#print axioms RableSumModel.bad_inactive_rejected
#print axioms RableSumModel.bad_tag_rejected
#print axioms RableSumModel.ok_payload
#print axioms RableSumModel.fail_payload_not_ok
#print axioms RableSumModel.unit_payload_not_ok
#print axioms RableSumModel.score_exact
#print axioms RableSumModel.score_ok
#print axioms RableSumModel.score_fail
#print axioms RableSumModel.false_payload_contract
