import Lean

/-! Independent mathematical transport model. A word is an integer in the
    unsigned 64-bit range. No native register, stack, compiler or machine
    semantics are modeled; the "called" field below is a ghost observation. -/
namespace ScalarAbiModel

def modulus : Int := 18446744073709551616
def signBit : Int := 9223372036854775808

inductive Scalar where
  | i8 | i16 | i32 | i64 | u8 | u16 | u32 | u64 | bool
  deriving DecidableEq

def signed : Scalar → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | _ => false

def low : Scalar → Int
  | .i8 => -128
  | .i16 => -32768
  | .i32 => -2147483648
  | .i64 => -9223372036854775808
  | _ => 0

def high : Scalar → Int
  | .i8 => 127
  | .i16 => 32767
  | .i32 => 2147483647
  | .i64 => 9223372036854775807
  | .u8 => 255
  | .u16 => 65535
  | .u32 => 4294967295
  | .u64 => 18446744073709551615
  | .bool => 1

def Fits (k : Scalar) (x : Int) : Prop := low k ≤ x ∧ x ≤ high k
def Word (w : Int) : Prop := 0 ≤ w ∧ w < modulus

instance (k : Scalar) (x : Int) : Decidable (Fits k x) := by
  unfold Fits
  infer_instance

instance (w : Int) : Decidable (Word w) := by
  unfold Word
  infer_instance

def encode (k : Scalar) (x : Int) : Int :=
  if signed k = true ∧ x < 0 then x + modulus else x

def interpret (k : Scalar) (w : Int) : Int :=
  if signed k = true ∧ signBit ≤ w then w - modulus else w

def decode (k : Scalar) (w : Int) : Option Int :=
  if Word w ∧ Fits k (interpret k w) then some (interpret k w) else none

theorem signed_domain (k : Scalar) (x : Int) (s : signed k = true) (h : Fits k x) :
    -signBit ≤ x ∧ x < signBit := by
  cases k <;> simp [signed,Fits,low,high,signBit] at * <;> omega

theorem unsigned_domain (k : Scalar) (x : Int) (s : signed k = false) (h : Fits k x) :
    0 ≤ x ∧ x < modulus := by
  cases k <;> simp [signed,Fits,low,high,modulus] at * <;> omega

theorem encode_word (k : Scalar) (x : Int) (h : Fits k x) : Word (encode k x) := by
  cases hsign : signed k
  · have ranges := unsigned_domain k x hsign h
    simpa [encode,hsign,Word] using ranges
  · have ranges := signed_domain k x hsign h
    unfold Word encode
    by_cases negative : x < 0
    · simp [hsign,negative]
      simp [signBit,modulus] at ranges ⊢
      omega
    · simp [hsign,negative]
      simp [signBit,modulus] at ranges ⊢
      omega

theorem interpret_encode (k : Scalar) (x : Int) (h : Fits k x) :
    interpret k (encode k x) = x := by
  cases hsign : signed k
  · simp [interpret,encode,hsign]
  · have ranges := signed_domain k x hsign h
    by_cases negative : x < 0
    · have bit : signBit ≤ x + modulus := by
        simp [signBit,modulus] at ranges ⊢
        omega
      simp [interpret,encode,hsign,negative,bit]
    · have bit : ¬ signBit ≤ x := by omega
      simp [interpret,encode,hsign,negative,bit]

theorem encode_interpret (k : Scalar) (w : Int) (h : Word w) :
    encode k (interpret k w) = w := by
  cases hsign : signed k
  · simp [interpret,encode,hsign]
  · by_cases bit : signBit ≤ w
    · have negative : w - modulus < 0 := by
        unfold Word at h
        omega
      simp [interpret,encode,hsign,bit,negative]
    · have nonneg : ¬ w < 0 := by
        unfold Word at h
        omega
      simp [interpret,encode,hsign,bit,nonneg]

theorem decode_encode (k : Scalar) (x : Int) (h : Fits k x) :
    decode k (encode k x) = some x := by
  simp [decode,encode_word k x h,interpret_encode k x h,h]

theorem decode_exact (k : Scalar) (w x : Int) :
    decode k w = some x ↔ Word w ∧ Fits k x ∧ encode k x = w := by
  constructor
  · intro h
    unfold decode at h
    split at h
    · rename_i valid
      have eq := Option.some.inj h
      rw [← eq]
      exact ⟨valid.1,valid.2,encode_interpret k w valid.1⟩
    · contradiction
  · intro h
    rw [← h.2.2]
    exact decode_encode k x h.2.1

theorem decode_reject (k : Scalar) (w : Int) :
    decode k w = none ↔ ¬ (Word w ∧ Fits k (interpret k w)) := by
  by_cases h : Word w ∧ Fits k (interpret k w) <;> simp [decode,h]

theorem bool_canonical (w : Int) :
    decode .bool w = some w ↔ w = 0 ∨ w = 1 := by
  simp [decode_exact, Word,Fits, low,high,encode,signed,modulus]
  omega

theorem i64_all_words (w : Int) (h : Word w) :
    decode .i64 w = some (interpret .i64 w) := by
  have fit : Fits .i64 (interpret .i64 w) := by
    unfold Fits interpret Word at *
    simp [signed,low,high]
    split <;> simp [signBit,modulus] at * <;> omega
  simp [decode,h,fit]

theorem u64_all_words (w : Int) (h : Word w) : decode .u64 w = some w := by
  have fit : Fits .u64 w := by
    simp [Fits,low,high,Word,modulus] at *
    omega
  simp [decode,h,interpret,signed,fit]

-- Ordered argument transport; vector length mismatch is rejected, not padded.
def decodeArgs : List Scalar → List Int → Option (List Int)
  | [], [] => some []
  | k::ks, w::ws => do
      let x ← decode k w
      let xs ← decodeArgs ks ws
      pure (x::xs)
  | _, _ => none

inductive Encodes : List Scalar → List Int → List Int → Prop
  | empty : Encodes [] [] []
  | cons {k w x ks ws xs}
      (head : Word w ∧ Fits k x ∧ encode k x = w)
      (tail : Encodes ks ws xs) : Encodes (k::ks) (w::ws) (x::xs)

theorem args_roundtrip {ks ws xs} (h : Encodes ks ws xs) :
    decodeArgs ks ws = some xs := by
  induction h with
  | empty => rfl
  | cons head tail ih =>
      rw [decodeArgs,(decode_exact _ _ _).mpr head,ih]
      rfl

theorem args_exact {ks ws xs} (h : decodeArgs ks ws = some xs) :
    Encodes ks ws xs := by
  induction ks generalizing ws xs with
  | nil =>
      cases ws with
      | nil =>
          simp [decodeArgs] at h
          subst xs
          exact .empty
      | cons w ws => simp [decodeArgs] at h
  | cons k ks ih =>
      cases ws with
      | nil => simp [decodeArgs] at h
      | cons w ws =>
          cases hd : decode k w with
          | none => simp [decodeArgs,hd] at h
          | some x =>
              cases ht : decodeArgs ks ws with
              | none => simp [decodeArgs,hd,ht] at h
              | some xt =>
                  simp [decodeArgs,hd,ht] at h
                  subst xs
                  exact .cons ((decode_exact _ _ _).mp hd) (ih ht)

theorem args_arity {ks ws xs} (h : Encodes ks ws xs) :
    ks.length = ws.length ∧ ws.length = xs.length := by
  induction h with
  | empty => simp
  | cons head tail ih => simp [ih]

theorem args_bad_head (k : Scalar) (w : Int) (ks : List Scalar) (ws : List Int)
    (h : decode k w = none) : decodeArgs (k::ks) (w::ws) = none := by
  simp [decodeArgs,h]

theorem args_bad_tail (k : Scalar) (w : Int) (ks : List Scalar) (ws : List Int)
    (h : decodeArgs ks ws = none) : decodeArgs (k::ks) (w::ws) = none := by
  cases hd : decode k w <;> simp [decodeArgs,hd,h]

theorem args_wrong_arity (ks : List Scalar) (ws : List Int)
    (different : ks.length ≠ ws.length) : decodeArgs ks ws = none := by
  cases h : decodeArgs ks ws with
  | none => rfl
  | some xs => exact (different (args_arity (args_exact h)).1).elim

-- None result kind denotes unit: its transport is always zero.
def encodeResult (kind : Option Scalar) (value : Int) : Int :=
  match kind with
  | none => 0
  | some k => encode k value

structure Observation where
  status : Nat
  value : Int
  called : Bool
  deriving DecidableEq

def invoke (ks : List Scalar) (kind : Option Scalar) (body : List Int → Int)
    (words : List Int) : Observation :=
  match decodeArgs ks words with
  | none => ⟨1,0,false⟩
  | some actuals => ⟨0,encodeResult kind (body actuals),true⟩

theorem reject_before_call (ks : List Scalar) (kind : Option Scalar)
    (body : List Int → Int) (ws : List Int) (h : decodeArgs ks ws = none) :
    invoke ks kind body ws = ⟨1,0,false⟩ := by simp [invoke,h]

theorem accepted_exact (ks : List Scalar) (kind : Option Scalar)
    (body : List Int → Int) (ws xs : List Int) (h : Encodes ks ws xs) :
    invoke ks kind body ws = ⟨0,encodeResult kind (body xs),true⟩ := by
  simp [invoke,args_roundtrip h]

theorem accepted_scalar_canonical (ks : List Scalar) (k : Scalar)
    (body : List Int → Int) (ws xs : List Int) (h : Encodes ks ws xs)
    (admitted : Fits k (body xs)) :
    decode k (invoke ks (some k) body ws).value = some (body xs) := by
  rw [accepted_exact ks (some k) body ws xs h]
  exact decode_encode k (body xs) admitted

theorem accepted_unit_zero (ks : List Scalar) (body : List Int → Int)
    (ws xs : List Int) (h : Encodes ks ws xs) :
    invoke ks none body ws = ⟨0,0,true⟩ :=
  accepted_exact ks none body ws xs h

theorem status_success_iff (ks : List Scalar) (kind : Option Scalar)
    (body : List Int → Int) (ws : List Int) :
    (invoke ks kind body ws).status = 0 ↔ ∃ xs, Encodes ks ws xs := by
  cases h : decodeArgs ks ws with
  | none =>
      simp [invoke,h]
      intro xs hx
      have ok := args_roundtrip hx
      rw [h] at ok
      contradiction
  | some xs =>
      simp [invoke,h]
      exact ⟨xs,args_exact h⟩

theorem status_failure_is_empty (ks : List Scalar) (kind : Option Scalar)
    (body : List Int → Int) (ws : List Int)
    (h : (invoke ks kind body ws).status = 1) :
    invoke ks kind body ws = ⟨1,0,false⟩ := by
  cases decoded : decodeArgs ks ws with
  | none => exact reject_before_call ks kind body ws decoded
  | some xs => simp [invoke,decoded] at h

theorem all_width_extrema :
    decode .i8 18446744073709551488 = some (-128) ∧ decode .i8 127 = some 127 ∧
    decode .i16 18446744073709518848 = some (-32768) ∧ decode .i16 32767 = some 32767 ∧
    decode .i32 18446744071562067968 = some (-2147483648) ∧ decode .i32 2147483647 = some 2147483647 ∧
    decode .i64 9223372036854775808 = some (-9223372036854775808) ∧ decode .i64 9223372036854775807 = some 9223372036854775807 ∧
    decode .u8 255 = some 255 ∧ decode .u16 65535 = some 65535 ∧
    decode .u32 4294967295 = some 4294967295 ∧ decode .u64 18446744073709551615 = some 18446744073709551615 ∧
    decode .bool 0 = some 0 ∧ decode .bool 1 = some 1 := by decide

theorem narrow_noncanonical_examples :
    decode .i8 255 = none ∧ decode .i8 128 = none ∧
    decode .i16 65535 = none ∧ decode .i32 4294967295 = none ∧
    decode .u8 256 = none ∧ decode .u16 65536 = none ∧
    decode .u32 4294967296 = none ∧ decode .bool 2 = none := by decide

theorem eight_words_fixture :
    decodeArgs [.i8,.u8,.i16,.u16,.i32,.u32,.bool,.u64]
      [18446744073709551488,255,18446744073709518848,65535,18446744071562067968,4294967295,1,18446744073709551615]
      = some [-128,255,-32768,65535,-2147483648,4294967295,1,18446744073709551615] := by decide

theorem late_invalid_fixture :
    invoke [.i8,.u8,.i16,.u16,.i32,.u32,.bool,.u64] (some .u64)
      (fun _ => 123)
      [18446744073709551488,255,18446744073709518848,65535,18446744071562067968,4294967295,2,18446744073709551615]
      = ⟨1,0,false⟩ := by decide

#print axioms signed_domain
#print axioms unsigned_domain
#print axioms encode_word
#print axioms interpret_encode
#print axioms encode_interpret
#print axioms decode_encode
#print axioms decode_exact
#print axioms decode_reject
#print axioms bool_canonical
#print axioms i64_all_words
#print axioms u64_all_words
#print axioms args_roundtrip
#print axioms args_exact
#print axioms args_arity
#print axioms args_bad_head
#print axioms args_bad_tail
#print axioms args_wrong_arity
#print axioms reject_before_call
#print axioms accepted_exact
#print axioms accepted_scalar_canonical
#print axioms accepted_unit_zero
#print axioms status_success_iff
#print axioms status_failure_is_empty
#print axioms all_width_extrema
#print axioms narrow_noncanonical_examples
#print axioms eight_words_fixture
#print axioms late_invalid_fixture

end ScalarAbiModel
