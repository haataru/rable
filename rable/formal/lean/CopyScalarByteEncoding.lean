import BoundedLineBytePacking

/-! Independent fixed-width little-endian scalar byte encoding for dense
Copy-element layout. Reuses the general base-256 packing inverses.
The four widths are bytes, not ABI register widths. Signed words use
two's-complement at their own width; no padding or sign extension.
No compiler implementation, native instruction or allocator is modeled. -/
namespace CopyScalarByteEncoding
open BoundedLineBytePacking

inductive Width where
  | one | two | four | eight
  deriving DecidableEq

def bytes : Width → Nat
  | .one => 1
  | .two => 2
  | .four => 4
  | .eight => 8

def modulus (w : Width) : Nat := 256 ^ bytes w

def signBit (w : Width) : Nat := modulus w / 2

def FitsSigned (w : Width) (v : Int) : Prop :=
  -(signBit w : Int) ≤ v ∧ v < (signBit w : Int)

def Canonical (w : Width) (xs : List Nat) : Prop :=
  xs.length = bytes w ∧ Octets xs

theorem width_positive (w : Width) : 0 < bytes w := by cases w <;> decide

theorem word_geometry (w : Width) :
    0 < signBit w ∧ modulus w = 2 * signBit w := by
  cases w <;> decide

def encodeUnsigned (w : Width) (v : Nat) : List Nat := unpack (bytes w) v

def decodeUnsigned (xs : List Nat) : Nat := pack xs

theorem unsigned_encoding_canonical (w : Width) (v : Nat) :
    Canonical w (encodeUnsigned w v) := by
  exact ⟨unpack_length _ _, unpack_octets _ _⟩

theorem unsigned_decoding_bound (w : Width) (xs : List Nat) (h : Canonical w xs) :
    decodeUnsigned xs < modulus w := by
  have b := pack_bound xs h.2
  simpa [decodeUnsigned, modulus, h.1] using b

theorem unsigned_roundtrip (w : Width) (v : Nat) (fits : v < modulus w) :
    decodeUnsigned (encodeUnsigned w v) = v := by
  exact pack_unpack (bytes w) v fits

theorem unsigned_inverse (w : Width) (xs : List Nat) (h : Canonical w xs) :
    encodeUnsigned w (decodeUnsigned xs) = xs := by
  simpa [encodeUnsigned, decodeUnsigned, h.1] using unpack_pack xs h.2

theorem unsigned_unique (w : Width) (x y : Nat)
    (hx : x < modulus w) (hy : y < modulus w)
    (same : encodeUnsigned w x = encodeUnsigned w y) : x = y := by
  have eq := congrArg decodeUnsigned same
  rwa [unsigned_roundtrip w x hx, unsigned_roundtrip w y hy] at eq

-- Mathematical domain conversion. Out-of-domain inputs are *not*
-- claimed to round trip; the layout uses only representable values.
def signedWord (w : Width) (v : Int) : Nat :=
  (if v < 0 then v + (modulus w : Int) else v).toNat

def signedValue (w : Width) (word : Nat) : Int :=
  if signBit w ≤ word then (word : Int) - (modulus w : Int) else (word : Int)

theorem signed_word_cast (w : Width) (v : Int) (fits : FitsSigned w v) :
    (signedWord w v : Int) = if v < 0 then v + (modulus w : Int) else v := by
  have g := word_geometry w
  unfold FitsSigned at fits
  unfold signedWord
  apply Int.toNat_of_nonneg
  split <;> omega

theorem signed_word_bound (w : Width) (v : Int) (fits : FitsSigned w v) :
    signedWord w v < modulus w := by
  have h := signed_word_cast w v fits
  have g := word_geometry w
  unfold FitsSigned at fits
  split at h <;> omega

theorem signed_value_range (w : Width) (word : Nat) (h : word < modulus w) :
    FitsSigned w (signedValue w word) := by
  have g := word_geometry w
  unfold FitsSigned signedValue
  split <;> omega

theorem signed_value_roundtrip (w : Width) (v : Int) (fits : FitsSigned w v) :
    signedValue w (signedWord w v) = v := by
  have h := signed_word_cast w v fits
  have g := word_geometry w
  unfold FitsSigned at fits
  by_cases neg : v < 0
  · simp only [if_pos neg] at h
    have msb : signBit w ≤ signedWord w v := by omega
    simp [signedValue, msb, h]
  · simp only [if_neg neg] at h
    have msb : ¬ signBit w ≤ signedWord w v := by omega
    simp [signedValue, msb, h]

theorem signed_word_roundtrip (w : Width) (word : Nat) (h : word < modulus w) :
    signedWord w (signedValue w word) = word := by
  have fit := signed_value_range w word h
  have enc := signed_word_cast w (signedValue w word) fit
  by_cases msb : signBit w ≤ word
  · have neg : signedValue w word < 0 := by simp [signedValue, msb]; omega
    simp only [if_pos neg] at enc
    simp only [signedValue, if_pos msb] at enc ⊢
    omega
  · have nonneg : ¬ signedValue w word < 0 := by simp [signedValue, msb]
    simp only [if_neg nonneg] at enc
    simp only [signedValue, if_neg msb] at enc ⊢
    omega

def encodeSigned (w : Width) (v : Int) : List Nat := encodeUnsigned w (signedWord w v)

def decodeSigned (w : Width) (xs : List Nat) : Int := signedValue w (decodeUnsigned xs)

theorem signed_encoding_canonical (w : Width) (v : Int) :
    Canonical w (encodeSigned w v) := by
  exact unsigned_encoding_canonical _ _

theorem signed_decoding_range (w : Width) (xs : List Nat) (h : Canonical w xs) :
    FitsSigned w (decodeSigned w xs) := by
  exact signed_value_range w _ (unsigned_decoding_bound w xs h)

theorem signed_roundtrip (w : Width) (v : Int) (fits : FitsSigned w v) :
    decodeSigned w (encodeSigned w v) = v := by
  unfold decodeSigned encodeSigned
  rw [unsigned_roundtrip w _ (signed_word_bound w v fits)]
  exact signed_value_roundtrip w v fits

theorem signed_inverse (w : Width) (xs : List Nat) (h : Canonical w xs) :
    encodeSigned w (decodeSigned w xs) = xs := by
  unfold encodeSigned decodeSigned
  rw [signed_word_roundtrip w _ (unsigned_decoding_bound w xs h)]
  exact unsigned_inverse w xs h

theorem signed_unique (w : Width) (x y : Int)
    (hx : FitsSigned w x) (hy : FitsSigned w y)
    (same : encodeSigned w x = encodeSigned w y) : x = y := by
  have eq := congrArg (decodeSigned w) same
  rwa [signed_roundtrip w x hx, signed_roundtrip w y hy] at eq

-- A Bool is exactly one canonical payload octet, never any nonzero byte.
def encodeBool (b : Bool) : List Nat := if b then [1] else [0]

def decodeBool (xs : List Nat) : Option Bool :=
  if xs = [0] then some false else if xs = [1] then some true else none

theorem bool_encoding_canonical (b : Bool) : Canonical .one (encodeBool b) := by
  cases b <;> simp [Canonical, bytes, Octets, encodeBool]

theorem bool_roundtrip (b : Bool) : decodeBool (encodeBool b) = some b := by
  cases b <;> decide

theorem bool_decode_exact (xs : List Nat) (b : Bool) :
    decodeBool xs = some b ↔ xs = encodeBool b := by
  by_cases zero : xs = [0]
  · subst xs
    cases b <;> decide
  · by_cases one : xs = [1]
    · subst xs
      cases b <;> decide
    · cases b <;> simp [decodeBool, encodeBool, zero, one]

theorem bool_reject (xs : List Nat) :
    decodeBool xs = none ↔ xs ≠ [0] ∧ xs ≠ [1] := by
  by_cases zero : xs = [0]
  · simp [decodeBool, zero]
  · by_cases one : xs = [1] <;> simp [decodeBool, zero, one]

-- Concrete word-shape checks complement the general proofs, not an
-- enumeration of possible scalar values.
theorem byte_order_fixture : encodeUnsigned .four 16909060 = [4,3,2,1] := by decide

theorem signed_minimum_fixture : encodeSigned .two (-32768) = [0,128] := by decide

theorem signed_negative_fixture : encodeSigned .eight (-2) =
    [254,255,255,255,255,255,255,255] := by decide

end CopyScalarByteEncoding

#print axioms CopyScalarByteEncoding.width_positive
#print axioms CopyScalarByteEncoding.word_geometry
#print axioms CopyScalarByteEncoding.unsigned_encoding_canonical
#print axioms CopyScalarByteEncoding.unsigned_decoding_bound
#print axioms CopyScalarByteEncoding.unsigned_roundtrip
#print axioms CopyScalarByteEncoding.unsigned_inverse
#print axioms CopyScalarByteEncoding.unsigned_unique
#print axioms CopyScalarByteEncoding.signed_word_cast
#print axioms CopyScalarByteEncoding.signed_word_bound
#print axioms CopyScalarByteEncoding.signed_value_range
#print axioms CopyScalarByteEncoding.signed_value_roundtrip
#print axioms CopyScalarByteEncoding.signed_word_roundtrip
#print axioms CopyScalarByteEncoding.signed_encoding_canonical
#print axioms CopyScalarByteEncoding.signed_decoding_range
#print axioms CopyScalarByteEncoding.signed_roundtrip
#print axioms CopyScalarByteEncoding.signed_inverse
#print axioms CopyScalarByteEncoding.signed_unique
#print axioms CopyScalarByteEncoding.bool_encoding_canonical
#print axioms CopyScalarByteEncoding.bool_roundtrip
#print axioms CopyScalarByteEncoding.bool_decode_exact
#print axioms CopyScalarByteEncoding.bool_reject
#print axioms CopyScalarByteEncoding.byte_order_fixture
#print axioms CopyScalarByteEncoding.signed_minimum_fixture
#print axioms CopyScalarByteEncoding.signed_negative_fixture
