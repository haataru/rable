import Lean

/-! Independent mathematics of finite positive weighted linear inequality
    contradictions. The Rust query parser, DNF translator, i128 resource
    checks, multiplier search, and VC generator are not formalized here. -/
namespace RableLinearModel

def dot (coeff val : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => dot coeff val n + coeff n * val n

theorem dot_add (a b v : Nat → Int) (n : Nat) :
    dot (fun i => a i + b i) v n = dot a v n + dot b v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dot, Int.add_mul, ih]
    omega

theorem dot_scale (a v : Nat → Int) (w : Int) (n : Nat) :
    dot (fun i => w * a i) v n = w * dot a v n := by
  induction n with
  | zero => simp [dot]
  | succ n ih => simp only [dot, ih, Int.mul_add, Int.mul_assoc]

theorem dot_zero (a v : Nat → Int) (n : Nat)
    (cancel : ∀ i, i < n → a i = 0) : dot a v n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dot, cancel n (by omega), Int.zero_mul, Int.add_zero]
    exact ih (fun i hi => cancel i (by omega))

structure WeightedRow where
  coeff : Nat → Int
  rhs : Int
  weight : Int

def sumCoeff : List WeightedRow → Nat → Int
  | [], _ => 0
  | r :: rs, i => r.weight * r.coeff i + sumCoeff rs i

def sumRhs : List WeightedRow → Int
  | [] => 0
  | r :: rs => r.weight * r.rhs + sumRhs rs

def sumLhs (v : Nat → Int) (n : Nat) : List WeightedRow → Int
  | [] => 0
  | r :: rs => r.weight * dot r.coeff v n + sumLhs v n rs

def Valid (v : Nat → Int) (n : Nat) : List WeightedRow → Prop
  | [] => True
  | r :: rs => 0 ≤ r.weight ∧ dot r.coeff v n ≤ r.rhs ∧ Valid v n rs

theorem sumLhs_coeff (v : Nat → Int) (n : Nat) (rs : List WeightedRow) :
    sumLhs v n rs = dot (sumCoeff rs) v n := by
  induction rs with
  | nil =>
    simp only [sumLhs]
    symm
    exact dot_zero _ _ _ (by intro i _; rfl)
  | cons r rs ih =>
    simp only [sumLhs, ih]
    change r.weight * dot r.coeff v n + dot (sumCoeff rs) v n =
      dot (fun i => r.weight * r.coeff i + sumCoeff rs i) v n
    rw [dot_add, dot_scale]

theorem weighted_inequality (v : Nat → Int) (n : Nat) (rs : List WeightedRow)
    (valid : Valid v n rs) : sumLhs v n rs ≤ sumRhs rs := by
  induction rs with
  | nil => simp [sumLhs, sumRhs]
  | cons r rs ih =>
    obtain ⟨hw, hr, hrest⟩ := valid
    have h := Int.mul_le_mul_of_nonneg_left hr hw
    have ht := ih hrest
    simp only [sumLhs, sumRhs]
    omega

/-- Exact cancellation and strictly negative right side forbid an assignment. -/
theorem weighted_contradiction (v : Nat → Int) (n : Nat) (rs : List WeightedRow)
    (cancel : ∀ i, i < n → sumCoeff rs i = 0)
    (negative : sumRhs rs < 0) : ¬ Valid v n rs := by
  intro valid
  have bound := weighted_inequality v n rs valid
  rw [sumLhs_coeff, dot_zero _ _ _ cancel] at bound
  omega

/-- A DNF satisfying assignment must satisfy some branch; independently
    contradictory branches cannot produce such an assignment. -/
theorem branch_contradiction (v : Nat → Int) (n : Nat) (branches : List (List WeightedRow))
    (each : ∀ rs, rs ∈ branches →
      (∀ i, i < n → sumCoeff rs i = 0) ∧ sumRhs rs < 0) :
    ¬ ∃ rs, rs ∈ branches ∧ Valid v n rs := by
  intro ⟨rs, hmem, valid⟩
  obtain ⟨cancel, negative⟩ := each rs hmem
  exact weighted_contradiction v n rs cancel negative valid

theorem int_strict (a b : Int) : a < b ↔ a ≤ b-1 := by omega
theorem int_complement_le (a b : Int) : ¬ a ≤ b ↔ b+1 ≤ a := by omega
theorem int_complement_lt (a b : Int) : ¬ a < b ↔ b ≤ a := by omega
theorem int_equality (a b : Int) : a = b ↔ a ≤ b ∧ b ≤ a := by omega
theorem int_disequality (a b : Int) : a ≠ b ↔ a ≤ b-1 ∨ b ≤ a-1 := by omega
theorem int_disequality_disjoint (a b : Int) : ¬ (a ≤ b-1 ∧ b ≤ a-1) := by omega

def boolInt (b : Bool) : Int := if b then 1 else 0
theorem bool_true (b : Bool) : b = true ↔ boolInt b ≤ 1 ∧ 1 ≤ boolInt b := by
  cases b <;> decide
theorem bool_false (b : Bool) : b = false ↔ boolInt b ≤ 0 ∧ 0 ≤ boolInt b := by
  cases b <;> decide

-- Concrete raw-query cross-check: a>0, b>0 and 2*a+3*b<=1.
-- The certificate weights for rows (-a<=-1),(-b<=-1),(2*a+3*b<=1)
-- are 2,3,1 respectively, giving 0<=-4.
theorem concrete_weighted (a b : Int)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : 2*a + 3*b ≤ 1) : False := by
  let v : Nat → Int := fun i => if i = 0 then a else b
  let rs : List WeightedRow := [
    ⟨fun i => if i = 0 then 2 else 3, 1, 1⟩,
    ⟨fun i => if i = 0 then -1 else 0, -1, 2⟩,
    ⟨fun i => if i = 0 then 0 else -1, -1, 3⟩]
  have cancel : ∀ i, i < 2 → sumCoeff rs i = 0 := by
    intro i hi
    have choices : i = 0 ∨ i = 1 := by omega
    rcases choices with h0 | h1
    · subst i; decide
    · subst i; decide
  have neg : sumRhs rs < 0 := by decide
  apply weighted_contradiction v 2 rs cancel neg
  simp [Valid, dot, rs, v] <;> omega

theorem concrete_dnf (x y : Int) :
    ¬ ((x ≤ 0 ∧ 1 ≤ x) ∨ (y < 0 ∧ 0 ≤ y)) := by omega

-- Pair ordinary Rable fixture statements with independent mathematics.
theorem bounded_increment (x : Int) (h : 0 ≤ x ∧ x < 100) :
    0 ≤ x+1 ∧ x+1 ≤ 100 := by omega
theorem bounded_narrow (x : Int) (h : 0 ≤ x ∧ x ≤ 255) :
    0 ≤ x ∧ x ≤ 255 := h
theorem guarded_disjunction (x : Int) (h : x = 0 ∨ x = 1) : x ≤ 1 := by omega
theorem false_contract_witness : ∃ x : Int, 0 ≤ x ∧ x < 100 ∧ ¬ x+1 < 100 :=
  ⟨99, by decide⟩

#print axioms dot_add
#print axioms dot_scale
#print axioms dot_zero
#print axioms sumLhs_coeff
#print axioms weighted_inequality
#print axioms weighted_contradiction
#print axioms branch_contradiction
#print axioms int_strict
#print axioms int_complement_le
#print axioms int_complement_lt
#print axioms int_equality
#print axioms int_disequality
#print axioms int_disequality_disjoint
#print axioms bool_true
#print axioms bool_false
#print axioms concrete_weighted
#print axioms concrete_dnf
#print axioms bounded_increment
#print axioms bounded_narrow
#print axioms guarded_disjunction
#print axioms false_contract_witness

end RableLinearModel
