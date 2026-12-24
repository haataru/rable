import Lean

/-! Independent mathematical model of fixed-width checked arithmetic.
This does not prove Cranelift lowering or the Rust implementation. Bounds are
explicit; canonical storage for signed values is modelled modulo 2^64. -/
namespace RableWidthModel

def fits (lo hi x : Int) : Prop := lo ≤ x ∧ x ≤ hi

def checked (lo hi x : Int) : Option Int :=
  if lo ≤ x ∧ x ≤ hi then some x else none

theorem checked_exact {lo hi x y : Int} :
    checked lo hi x = some y ↔ fits lo hi x ∧ y = x := by
  unfold checked fits
  by_cases h : lo ≤ x ∧ x ≤ hi
  · simp [h, eq_comm]
  · simp [h]

theorem checked_reject {lo hi x : Int} :
    checked lo hi x = none ↔ ¬ fits lo hi x := by
  unfold checked fits
  by_cases h : lo ≤ x ∧ x ≤ hi <;> simp [h]

theorem i8_add_guard (x : Int) (h : -128 ≤ x ∧ x ≤ 126) :
    checked (-128) 127 (x + 1) = some (x + 1) := by
  apply checked_exact.mpr
  constructor
  · unfold fits; omega
  · rfl

theorem i8_add_overflow : checked (-128) 127 (127 + 1) = none := by decide

theorem i8_neg_min_overflow : checked (-128) 127 (-(-128)) = none := by decide

theorem i16_sub_guard (x : Int) (h : -32767 ≤ x ∧ x ≤ 32767) :
    checked (-32768) 32767 (x - 1) = some (x - 1) := by
  apply checked_exact.mpr
  constructor
  · unfold fits; omega
  · rfl

theorem i16_sub_underflow : checked (-32768) 32767 (-32768 - 1) = none := by decide

theorem u8_add_guard (x : Int) (h : 0 ≤ x ∧ x ≤ 254) :
    checked 0 255 (x + 1) = some (x + 1) := by
  apply checked_exact.mpr
  constructor
  · unfold fits; omega
  · rfl

theorem u8_sub_underflow : checked 0 255 (0 - 1) = none := by decide

theorem u16_mul_guard (x : Int) (h : 0 ≤ x ∧ x ≤ 255) :
    checked 0 65535 (x * 257) = some (x * 257) := by
  apply checked_exact.mpr
  constructor
  · unfold fits; omega
  · rfl

theorem u16_mul_overflow : checked 0 65535 (256 * 257) = none := by decide

theorem i32_signed_add : checked (-2147483648) 2147483647 (-123456 + 456) = some (-123000) := by decide

theorem u32_max_guard (x : Int) (h : 0 ≤ x ∧ x ≤ 4294967294) :
    checked 0 4294967295 (x + 1) = some (x + 1) := by
  apply checked_exact.mpr
  constructor
  · unfold fits; omega
  · rfl

theorem u32_overflow : checked 0 4294967295 (4294967295 + 1) = none := by decide

-- The hardware signed minimum divided by -1 overflows its own width;
-- Rable's remainder shares this definedness condition even though the
-- mathematical remainder alone would be zero.
def divDefined (lo lhs rhs : Int) : Prop := rhs ≠ 0 ∧ ¬ (lhs = lo ∧ rhs = -1)

theorem i8_div_min_not_defined : ¬ divDefined (-128) (-128) (-1) := by
  unfold divDefined; omega

theorem i32_div_min_not_defined : ¬ divDefined (-2147483648) (-2147483648) (-1) := by
  unfold divDefined; omega

theorem i16_div_defined : divDefined (-32768) (-17) 3 := by
  unfold divDefined; omega

def full64 (x : Int) : Int := x % 18446744073709551616

def low8 (x : Int) : Int := x % 256

theorem sign_extended_minus_one : full64 (-1) = 18446744073709551615 := by decide

theorem low8_signed_negative : low8 (-123000) = 136 := by decide

theorem low8_unsigned_max : low8 4294967295 = 255 := by decide

end RableWidthModel
#print axioms RableWidthModel.checked_exact
#print axioms RableWidthModel.checked_reject
#print axioms RableWidthModel.i8_add_guard
#print axioms RableWidthModel.i8_add_overflow
#print axioms RableWidthModel.i8_neg_min_overflow
#print axioms RableWidthModel.i16_sub_guard
#print axioms RableWidthModel.i16_sub_underflow
#print axioms RableWidthModel.u8_add_guard
#print axioms RableWidthModel.u8_sub_underflow
#print axioms RableWidthModel.u16_mul_guard
#print axioms RableWidthModel.u16_mul_overflow
#print axioms RableWidthModel.i32_signed_add
#print axioms RableWidthModel.u32_max_guard
#print axioms RableWidthModel.u32_overflow
#print axioms RableWidthModel.i8_div_min_not_defined
#print axioms RableWidthModel.i32_div_min_not_defined
#print axioms RableWidthModel.i16_div_defined
#print axioms RableWidthModel.sign_extended_minus_one
#print axioms RableWidthModel.low8_signed_negative
#print axioms RableWidthModel.low8_unsigned_max
