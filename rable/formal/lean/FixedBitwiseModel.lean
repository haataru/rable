import Lean

/-! Independent finite-word model using Lean's mathematical BitVec.
    No Rust compiler, SMT translation or native instructions are asserted. -/
namespace FixedBitwiseModel

inductive Width where
  | w8 | w16 | w32 | w64
  deriving DecidableEq

def bits : Width → Nat
  | .w8 => 8
  | .w16 => 16
  | .w32 => 32
  | .w64 => 64

def FitsUnsigned (w : Nat) (x : Int) : Prop := 0 ≤ x ∧ x < ↑(2^w : Nat)
def FitsSigned (w : Nat) (x : Int) : Prop :=
  -(2^(w-1) : Int) ≤ x ∧ x < 2^(w-1)

instance (w : Nat) (x : Int) : Decidable (FitsUnsigned w x) := by
  unfold FitsUnsigned
  infer_instance

instance (w : Nat) (x : Int) : Decidable (FitsSigned w x) := by
  unfold FitsSigned
  infer_instance

def unsigned {w : Nat} (x : BitVec w) : Int := x.toNat
def signed {w : Nat} (x : BitVec w) : Int := x.toInt

theorem unsigned_range {w : Nat} (x : BitVec w) : FitsUnsigned w (unsigned x) := by
  unfold FitsUnsigned unsigned
  exact ⟨by omega,by exact_mod_cast x.isLt⟩

theorem signed_range {w : Nat} (x : BitVec w) : FitsSigned w (signed x) := by
  exact ⟨BitVec.le_toInt x,BitVec.toInt_lt⟩

theorem signed_interpretation {w : Nat} (x : BitVec w) :
    signed x = if 2*x.toNat < 2^w then unsigned x else unsigned x - ↑(2^w : Nat) := rfl

theorem signed_word_roundtrip {w : Nat} (x : BitVec w) :
    BitVec.ofInt w (signed x) = x := BitVec.ofInt_toInt

theorem unsigned_word_roundtrip {w : Nat} (x : BitVec w) :
    BitVec.ofInt w (unsigned x) = x := by
  rw [unsigned,BitVec.ofInt_natCast,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem unsigned_value_roundtrip (w : Width) (x : Int) (h : FitsUnsigned (bits w) x) :
    unsigned (BitVec.ofInt (bits w) x) = x := by
  unfold unsigned
  rw [BitVec.toNat_ofInt,Int.emod_eq_of_lt h.1 h.2,Int.toNat_of_nonneg h.1]

theorem signed_value_roundtrip (w : Width) (x : Int) (h : FitsSigned (bits w) x) :
    signed (BitVec.ofInt (bits w) x) = x := by
  rw [signed,BitVec.toInt_ofInt]
  cases w <;> simp [bits,FitsSigned,Int.bmod] at h ⊢ <;> split <;> omega

theorem and_identity {w : Nat} (x : BitVec w) : x &&& x = x := BitVec.and_self

theorem and_zero {w : Nat} (x : BitVec w) : x &&& 0#w = 0#w := BitVec.and_zero

theorem or_zero {w : Nat} (x : BitVec w) : x ||| 0#w = x := BitVec.or_zero

theorem xor_self {w : Nat} (x : BitVec w) : x ^^^ x = 0#w := BitVec.xor_self

theorem complement_involutive {w : Nat} (x : BitVec w) : ~~~(~~~x) = x :=
  BitVec.not_not

theorem complement_mask {w : Nat} (x : BitVec w) :
    (~~~x).toNat = 2^w-1-x.toNat := BitVec.toNat_not

theorem mask_cannot_set_outside {w : Nat} (x mask : BitVec w) :
    (x &&& mask).toNat ≤ mask.toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_right

theorem complement_disjoint {w : Nat} (x : BitVec w) : x &&& ~~~x = 0 :=
  BitVec.and_not_self x

theorem left_truncates {w : Nat} (x : BitVec w) (i : Nat) :
    (x <<< i).toNat = x.toNat * 2^i % 2^w := by
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]

theorem logical_right_divides {w : Nat} (x : BitVec w) (i : Nat) :
    (x >>> i).toNat = x.toNat / 2^i := by rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem signed_right_arithmetic {w : Nat} (x : BitVec w) (i : Nat) :
    (x.sshiftRight i).toInt = x.toInt / ↑(2^i : Nat) := by
  rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow]

-- Counts are mathematical integers here: the guard rejects every negative
-- or over-width count before the conversion to a natural shift count.
def ValidCount (w : Nat) (i : Int) : Prop := 0 ≤ i ∧ i < ↑w

instance (w : Nat) (i : Int) : Decidable (ValidCount w i) := by
  unfold ValidCount
  infer_instance

def checkedShift {w : Nat} (op : BitVec w → Nat → BitVec w) (x : BitVec w) (i : Int) :
    Option (BitVec w) :=
  if ValidCount w i then some (op x i.toNat) else none

theorem checked_shift_exact {w : Nat} (op : BitVec w → Nat → BitVec w) (x : BitVec w) (i : Int) :
    checkedShift op x i = some (op x i.toNat) ↔ ValidCount w i := by
  by_cases h : ValidCount w i <;> simp [checkedShift,h]

theorem checked_shift_reject {w : Nat} (op : BitVec w → Nat → BitVec w) (x : BitVec w) (i : Int) :
    checkedShift op x i = none ↔ ¬ ValidCount w i := by
  by_cases h : ValidCount w i <;> simp [checkedShift,h]

theorem invalid_negative_count (w : Width) (x : BitVec (bits w)) :
    checkedShift BitVec.shiftLeft x (-1) = none := by simp [checkedShift,ValidCount]

theorem invalid_width_count (w : Width) (x : BitVec (bits w)) :
    checkedShift BitVec.shiftLeft x (bits w : Int) = none := by simp [checkedShift,ValidCount]

theorem valid_max_count (w : Width) : ValidCount (bits w) ((bits w : Int)-1) := by
  cases w <;> decide

theorem valid_count_fits_u64 (w : Width) (i : Int) (h : ValidCount (bits w) i) :
    FitsUnsigned 64 i := by
  cases w <;> simp [bits,ValidCount,FitsUnsigned] at h ⊢ <;> omega

theorem shift_zero_identity (w : Width) (x : BitVec (bits w)) :
    checkedShift BitVec.shiftLeft x 0 = some x ∧
    checkedShift BitVec.ushiftRight x 0 = some x ∧
    checkedShift BitVec.sshiftRight x 0 = some x := by
  have h : ValidCount (bits w) 0 := by cases w <;> decide
  simp [checkedShift,h,BitVec.shiftLeft_zero,BitVec.ushiftRight_zero,BitVec.sshiftRight_zero]

theorem checked_shift_output_range {w : Nat} (x y : BitVec w) (i : Int)
    (h : checkedShift BitVec.shiftLeft x i = some y) :
    FitsUnsigned w (unsigned y) ∧ FitsSigned w (signed y) ∧ ValidCount w i := by
  refine ⟨unsigned_range y,signed_range y,?_⟩
  by_cases valid : ValidCount w i
  · exact valid
  · have reject := (checked_shift_reject BitVec.shiftLeft x i).mpr valid
    rw [reject] at h
    contradiction

-- Mathematical specification operands must remain representable before any
-- finite-word operation, rather than silently truncating at the conversion.
def FitsWord (w : Width) (isSigned : Bool) (x : Int) : Prop :=
  if isSigned then FitsSigned (bits w) x else FitsUnsigned (bits w) x

instance (w : Width) (isSigned : Bool) (x : Int) : Decidable (FitsWord w isSigned x) := by
  unfold FitsWord
  infer_instance

def decodeWord {w : Nat} (isSigned : Bool) (x : BitVec w) : Int :=
  if isSigned then signed x else unsigned x

def checkedWord (w : Width) (isSigned : Bool) (x : Int) : Option (BitVec (bits w)) :=
  if FitsWord w isSigned x then some (BitVec.ofInt (bits w) x) else none

theorem checked_word_reject (w : Width) (isSigned : Bool) (x : Int) :
    checkedWord w isSigned x = none ↔ ¬ FitsWord w isSigned x := by
  by_cases h : FitsWord w isSigned x <;> simp [checkedWord,h]

theorem checked_word_exact (w : Width) (isSigned : Bool) (x : Int)
    (h : FitsWord w isSigned x) :
    (checkedWord w isSigned x).map (decodeWord isSigned) = some x := by
  cases isSigned
  · have fit : FitsUnsigned (bits w) x := h
    simp [checkedWord,h,decodeWord,unsigned_value_roundtrip w x fit]
  · have fit : FitsSigned (bits w) x := h
    simp [checkedWord,h,decodeWord,signed_value_roundtrip w x fit]

def checkedBinary (w : Width) (isSigned : Bool)
    (op : BitVec (bits w) → BitVec (bits w) → BitVec (bits w))
    (x y : Int) : Option Int := do
  let a ← checkedWord w isSigned x
  let b ← checkedWord w isSigned y
  pure (decodeWord isSigned (op a b))

theorem checked_binary_exact (w : Width) (isSigned : Bool)
    (op : BitVec (bits w) → BitVec (bits w) → BitVec (bits w))
    (x y : Int) (hx : FitsWord w isSigned x) (hy : FitsWord w isSigned y) :
    checkedBinary w isSigned op x y =
      some (decodeWord isSigned (op (BitVec.ofInt (bits w) x) (BitVec.ofInt (bits w) y))) := by
  simp [checkedBinary,checkedWord,hx,hy]

theorem mathematical_operand_range_fixture :
    checkedBinary .w8 false (fun a b => a &&& b) (255+1) 255 = none := by decide

def lazyOr (left : Bool) (right : Unit → Option Bool) : Option Bool :=
  if left then some true else right ()

theorem lazy_math_definedness (right : Unit → Option Bool) :
    lazyOr true right = some true := rfl

-- Ordinary checked arithmetic is deliberately not a finite-word operation.
def checkedUnsignedAdd (w : Nat) (x y : Int) : Option Int :=
  if FitsUnsigned w x ∧ FitsUnsigned w y ∧ FitsUnsigned w (x+y) then some (x+y) else none

def checkedSignedAdd (w : Nat) (x y : Int) : Option Int :=
  if FitsSigned w x ∧ FitsSigned w y ∧ FitsSigned w (x+y) then some (x+y) else none

theorem unsigned_arithmetic_not_shift_wrap :
    checkedUnsignedAdd 8 255 255 = none ∧ (255#8 <<< 1).toNat = 254 := by decide

theorem signed_arithmetic_not_shift_wrap :
    checkedSignedAdd 8 127 127 = none ∧ (127#8 <<< 1).toInt = -2 := by decide

theorem all_width_edge_examples :
    (255#8 <<< 1).toNat = 254 ∧ ((BitVec.ofInt 8 (-128)).sshiftRight 7).toInt = -1 ∧
    (32768#16 >>> 15).toNat = 1 ∧ ((BitVec.ofInt 16 (-32768)).sshiftRight 15).toInt = -1 ∧
    (4294967295#32 ^^^ 4294967295#32).toNat = 0 ∧ (1073741824#32 <<< 1).toInt = -2147483648 ∧
    (9223372036854775808#64 >>> 63).toNat = 1 ∧
    ((BitVec.ofInt 64 (-9223372036854775808)).sshiftRight 63).toInt = -1 := by decide

theorem complement_width_examples :
    (~~~0#8).toNat=255 ∧ (~~~0#16).toNat=65535 ∧
    (~~~0#32).toNat=4294967295 ∧ (~~~0#64).toNat=18446744073709551615 ∧
    (~~~0#8).toInt= -1 ∧ (~~~0#16).toInt= -1 ∧
    (~~~0#32).toInt= -1 ∧ (~~~0#64).toInt= -1 := by decide

theorem metadata_mask_fixture :
    let word : BitVec 16 := (3#16 <<< 8) ||| 5#16
    (word &&& 255#16).toNat = 5 ∧ (word >>> 8).toNat = 3 := by decide

#print axioms unsigned_range
#print axioms signed_range
#print axioms signed_interpretation
#print axioms signed_word_roundtrip
#print axioms unsigned_word_roundtrip
#print axioms unsigned_value_roundtrip
#print axioms signed_value_roundtrip
#print axioms and_identity
#print axioms and_zero
#print axioms or_zero
#print axioms xor_self
#print axioms complement_involutive
#print axioms complement_mask
#print axioms mask_cannot_set_outside
#print axioms complement_disjoint
#print axioms left_truncates
#print axioms logical_right_divides
#print axioms signed_right_arithmetic
#print axioms checked_shift_exact
#print axioms checked_shift_reject
#print axioms invalid_negative_count
#print axioms invalid_width_count
#print axioms valid_max_count
#print axioms valid_count_fits_u64
#print axioms shift_zero_identity
#print axioms checked_shift_output_range
#print axioms checked_word_reject
#print axioms checked_word_exact
#print axioms checked_binary_exact
#print axioms mathematical_operand_range_fixture
#print axioms lazy_math_definedness
#print axioms unsigned_arithmetic_not_shift_wrap
#print axioms signed_arithmetic_not_shift_wrap
#print axioms all_width_edge_examples
#print axioms complement_width_examples
#print axioms metadata_mask_fixture

end FixedBitwiseModel
