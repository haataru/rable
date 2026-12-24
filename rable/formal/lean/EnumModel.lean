import Lean

/-! Independent finite-state sum model for unit enumerations.
It checks mathematical coverage and transitions, not Rust lowering. -/
namespace RableEnumModel

inductive State where
  | idle
  | ready
  | done
  deriving DecidableEq

def tag : State → Nat
  | .idle => 0
  | .ready => 1
  | .done => 2

def decode : Nat → Option State
  | 0 => some .idle
  | 1 => some .ready
  | 2 => some .done
  | _ => none

theorem tag_range (s : State) : tag s < 3 := by cases s <;> decide

theorem decode_tag (s : State) : decode (tag s) = some s := by cases s <;> rfl

theorem tag_injective (s t : State) (h : tag s = tag t) : s = t := by
  have d := congrArg decode h
  rw [decode_tag, decode_tag] at d
  exact Option.some.inj d

theorem tag_exhaustive (s : State) : s = .idle ∨ s = .ready ∨ s = .done := by
  cases s <;> simp

theorem decode_invalid (n : Nat) (h : 3 ≤ n) : decode n = none := by
  match n with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | n+3 => rfl

def step : State → State
  | .idle => .ready
  | .ready => .done
  | .done => .done

def score : State → Int
  | .idle => 0
  | .ready => 7
  | .done => 42

theorem step_not_idle (s : State) : step s ≠ .idle := by cases s <;> decide

theorem step_idle : step .idle = .ready := rfl

theorem step_ready : step .ready = .done := rfl

theorem step_done : step .done = .done := rfl

theorem two_steps_done (s : State) : step (step s) = .done := by cases s <;> rfl

theorem score_exact (s : State) : score s = 0 ∨ score s = 7 ∨ score s = 42 := by cases s <;> decide

theorem score_two_steps (s : State) : score (step (step s)) = 42 := by rw [two_steps_done]; rfl

theorem false_contract : ∃ s : State, step s ≠ s := ⟨.idle, by decide⟩

end RableEnumModel
#print axioms RableEnumModel.tag_range
#print axioms RableEnumModel.decode_tag
#print axioms RableEnumModel.tag_injective
#print axioms RableEnumModel.tag_exhaustive
#print axioms RableEnumModel.decode_invalid
#print axioms RableEnumModel.step_not_idle
#print axioms RableEnumModel.step_idle
#print axioms RableEnumModel.step_ready
#print axioms RableEnumModel.step_done
#print axioms RableEnumModel.two_steps_done
#print axioms RableEnumModel.score_exact
#print axioms RableEnumModel.score_two_steps
#print axioms RableEnumModel.false_contract
