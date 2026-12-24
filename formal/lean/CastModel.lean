import Lean

/-! Independent mathematical model of explicit checked conversions. The
source's mathematical integer is unchanged. This is not a compiler proof. -/
namespace RableCastModel

def cast (lo hi x : Int) : Option Int :=
  if lo ≤ x ∧ x ≤ hi then some x else none

theorem cast_preserves {lo hi x y : Int} (h : cast lo hi x = some y) : y = x := by
  unfold cast at h
  split at h <;> simp_all [eq_comm]

theorem cast_defined {lo hi x : Int} : cast lo hi x = some x ↔ lo ≤ x ∧ x ≤ hi := by
  unfold cast
  by_cases h : lo ≤ x ∧ x ≤ hi <;> simp [h]

theorem widening {slo shi dlo dhi x : Int}
    (lower : dlo ≤ slo) (upper : shi ≤ dhi) (source : slo ≤ x ∧ x ≤ shi) :
    cast dlo dhi x = some x := by
  apply cast_defined.mpr; omega

theorem narrowing {lo hi x : Int} (outside : x < lo ∨ hi < x) :
    cast lo hi x = none := by
  unfold cast
  have h : ¬ (lo ≤ x ∧ x ≤ hi) := by omega
  simp [h]

theorem i8_to_i64 (x : Int) (h : -128 ≤ x ∧ x ≤ 127) :
    cast (-9223372036854775808) 9223372036854775807 x = some x := by
  apply cast_defined.mpr; omega

theorem u8_to_i16 (x : Int) (h : 0 ≤ x ∧ x ≤ 255) :
    cast (-32768) 32767 x = some x := by
  apply cast_defined.mpr; omega

theorem guarded_i64_to_u8 (x : Int) (h : 0 ≤ x ∧ x ≤ 255) :
    cast 0 255 x = some x := cast_defined.mpr h

theorem negative_to_unsigned : cast 0 255 (-1) = none := by decide

theorem high_u8_to_i8 : cast (-128) 127 255 = none := by decide

theorem u64_max_to_i64 : cast (-9223372036854775808) 9223372036854775807 18446744073709551615 = none := by decide

theorem i64_high_to_u32 : cast 0 4294967295 4294967296 = none := by decide

theorem contract_math_can_widen : cast (-9223372036854775808) 9223372036854775807 (127 + 1) = some 128 := by decide

theorem executable_source_must_fit : cast (-128) 127 (127 + 1) = none := by decide

theorem preserved_negative_pattern : (-128 : Int) % 18446744073709551616 = 18446744073709551488 := by decide

end RableCastModel
#print axioms RableCastModel.cast_preserves
#print axioms RableCastModel.cast_defined
#print axioms RableCastModel.widening
#print axioms RableCastModel.narrowing
#print axioms RableCastModel.i8_to_i64
#print axioms RableCastModel.u8_to_i16
#print axioms RableCastModel.guarded_i64_to_u8
#print axioms RableCastModel.negative_to_unsigned
#print axioms RableCastModel.high_u8_to_i8
#print axioms RableCastModel.u64_max_to_i64
#print axioms RableCastModel.i64_high_to_u32
#print axioms RableCastModel.contract_math_can_widen
#print axioms RableCastModel.executable_source_must_fit
#print axioms RableCastModel.preserved_negative_pattern
