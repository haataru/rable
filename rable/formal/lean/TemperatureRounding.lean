import Lean

/-! Integer model of signed nearest rounding in tenths of a degree. The
half-width k determines the positive odd denominator d = 2*k+1. The source
algorithm divides only nonnegative magnitudes, so it does not depend on the
rounding convention of signed negative division. -/
namespace TemperatureRounding

def denominator (k : Int) : Int := 2*k+1

def quotient (n k : Int) : Int :=
  if n < 0 then -((k-n) / denominator k)
  else (n+k) / denominator k

def residual (n k : Int) : Int :=
  n - denominator k * quotient n k

theorem positive_denominator (k : Int) (hk : 0 ≤ k) :
    0 < denominator k := by
  unfold denominator
  omega

theorem reconstruction (n k : Int) :
    denominator k * quotient n k + residual n k = n := by
  unfold residual
  omega

theorem residual_bounds (n k : Int) (hk : 0 ≤ k) :
    -k ≤ residual n k ∧ residual n k ≤ k := by
  have hd := positive_denominator k hk
  unfold residual quotient
  split
  · have h₀ := Int.emod_nonneg (k-n) (by omega : denominator k ≠ 0)
    have h₁ := Int.emod_lt_of_pos (k-n) hd
    have h₂ := Int.ediv_add_emod (k-n) (denominator k)
    rw [Int.mul_neg]
    have hd' : denominator k = 2*k+1 := rfl
    omega
  · have h₀ := Int.emod_nonneg (n+k) (by omega : denominator k ≠ 0)
    have h₁ := Int.emod_lt_of_pos (n+k) hd
    have h₂ := Int.ediv_add_emod (n+k) (denominator k)
    have hd' : denominator k = 2*k+1 := rfl
    omega

-- Any other integer is at least one full denominator away from the rounded
-- value, so its numerator error is strictly greater than k. State both
-- comparisons directly to avoid requiring rational or absolute-value tactics.
theorem distinct_candidate_outside (n k other : Int) (hk : 0 ≤ k)
    (hne : other ≠ quotient n k) :
    n - denominator k * other < -k ∨ k < n - denominator k * other := by
  have hd := positive_denominator k hk
  have hr := residual_bounds n k hk
  unfold residual at hr
  have hgap : denominator k = 2*k+1 := rfl
  rcases Int.lt_or_gt_of_ne hne with hlt | hgt
  · right
    have hle : other + 1 ≤ quotient n k := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hle (by omega : 0 ≤ denominator k)
    rw [Int.mul_add, Int.mul_one] at hm
    omega
  · left
    have hle : quotient n k + 1 ≤ other := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hle (by omega : 0 ≤ denominator k)
    rw [Int.mul_add, Int.mul_one] at hm
    omega

-- Strict comparison of absolute rational errors, after multiplication
-- by their common positive denominator.
theorem strictly_nearest (n k other : Int) (hk : 0 ≤ k)
    (hne : other ≠ quotient n k) :
    (residual n k).natAbs < (n - denominator k * other).natAbs := by
  let e := residual n k
  let e' := n - denominator k * other
  have he : -k ≤ e ∧ e ≤ k := residual_bounds n k hk
  have hg : e' < -k ∨ k < e' := distinct_candidate_outside n k other hk hne
  have ha : (e.natAbs : Int) ≤ k := by
    by_cases h : 0 ≤ e
    · rw [Int.natAbs_of_nonneg h]
      omega
    · have h' := Int.natAbs_of_nonneg (by omega : 0 ≤ -e)
      rw [Int.natAbs_neg] at h'
      omega
  have hb : k < (e'.natAbs : Int) := by
    rcases hg with h | h
    · have h' := Int.natAbs_of_nonneg (by omega : 0 ≤ -e')
      rw [Int.natAbs_neg] at h'
      omega
    · rw [Int.natAbs_of_nonneg (by omega : 0 ≤ e')]
      omega
  change e.natAbs < e'.natAbs
  omega

theorem nearest_unique (n k other e : Int) (hk : 0 ≤ k)
    (he : -k ≤ e ∧ e ≤ k)
    (eqn : denominator k * other + e = n) :
    other = quotient n k ∧ e = residual n k := by
  have eq : other = quotient n k := by
    by_cases ne : other = quotient n k
    · exact ne
    · have h := distinct_candidate_outside n k other hk ne
      omega
  subst other
  exact ⟨rfl, by have h := reconstruction n k; omega⟩

theorem quotient_symmetry (n k : Int) (hk : 0 ≤ k) :
    quotient (-n) k = -quotient n k := by
  have h := reconstruction n k
  have hr := residual_bounds n k hk
  have hn : denominator k * (-quotient n k) + (-residual n k) = -n := by
    rw [Int.mul_neg]
    omega
  have h' := nearest_unique (-n) k (-quotient n k) (-residual n k) hk
    (by omega) hn
  exact h'.1.symm

theorem residual_symmetry (n k : Int) (hk : 0 ≤ k) :
    residual (-n) k = -residual n k := by
  unfold residual
  rw [quotient_symmetry n k hk, Int.mul_neg]
  omega

theorem selected_dividend_nonnegative (n k : Int) (hk : 0 ≤ k) :
    (if n < 0 then 0 ≤ k-n else 0 ≤ n+k) := by
  split <;> omega

def celsiusNumerator (c : Int) : Int := 9*c+1600

def fahrenheitNumerator (f : Int) : Int := 5*(f-320)

-- Bounds on all arithmetic intermediates of the branch-based rounding for
-- both concrete conversions. The result is deliberately widened to i32,
-- while the input has only i16 range.
theorem celsius_numerator_bounds (c : Int) (hc : -32768 ≤ c ∧ c ≤ 32767) :
    -293312 ≤ celsiusNumerator c ∧ celsiusNumerator c ≤ 296503 := by
  unfold celsiusNumerator
  omega

theorem fahrenheit_numerator_bounds (f : Int) (hf : -32768 ≤ f ∧ f ≤ 32767) :
    -165440 ≤ fahrenheitNumerator f ∧ fahrenheitNumerator f ≤ 162235 := by
  unfold fahrenheitNumerator
  omega

def fitsI32 (v : Int) : Prop := -2147483648 ≤ v ∧ v ≤ 2147483647

theorem affine_intermediates_fit (c f : Int)
    (hc : -32768 ≤ c ∧ c ≤ 32767) (hf : -32768 ≤ f ∧ f ≤ 32767) :
    fitsI32 c ∧ fitsI32 f ∧ fitsI32 (9*c) ∧ fitsI32 (f-320) ∧
    fitsI32 (celsiusNumerator c) ∧ fitsI32 (fahrenheitNumerator f) := by
  unfold fitsI32 celsiusNumerator fahrenheitNumerator
  omega

-- This single bounded arithmetic lemma covers both conversions: n is the
-- computed numerator; all intermediates in the signed rounding branch fit.
-- Some expressions are only evaluated in the appropriate sign branch.
theorem safe_widened_rounding (n k : Int) (hn : -300000 ≤ n ∧ n ≤ 300000)
    (hk : k = 2 ∨ k = 4) :
    fitsI32 (n+k) ∧ fitsI32 (k-n) ∧
    fitsI32 ((n+k) / denominator k) ∧
    fitsI32 ((k-n) / denominator k) ∧
    fitsI32 (-((k-n) / denominator k)) ∧
    fitsI32 (quotient n k) ∧
    fitsI32 (denominator k * quotient n k) ∧
    fitsI32 (residual n k) := by
  rcases hk with h | h <;> subst k <;>
    unfold fitsI32 residual quotient denominator <;>
    split <;> omega

end TemperatureRounding

#print axioms TemperatureRounding.positive_denominator
#print axioms TemperatureRounding.reconstruction
#print axioms TemperatureRounding.residual_bounds
#print axioms TemperatureRounding.distinct_candidate_outside
#print axioms TemperatureRounding.nearest_unique
#print axioms TemperatureRounding.quotient_symmetry
#print axioms TemperatureRounding.celsius_numerator_bounds
#print axioms TemperatureRounding.fahrenheit_numerator_bounds
#print axioms TemperatureRounding.safe_widened_rounding
#print axioms TemperatureRounding.strictly_nearest
#print axioms TemperatureRounding.residual_symmetry
#print axioms TemperatureRounding.selected_dividend_nonnegative
#print axioms TemperatureRounding.affine_intermediates_fit
