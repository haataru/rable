import GenericOwnedSequence
import OwnedBufferFootprint

/-! Independent positive-width Copy element layout and initialized byte
prefix. The representation is a mathematical encoding of a closed value,
not a Rust layout oracle, raw pointer, hardware model, allocation theorem or
native admission. Padding/endianness must be chosen by the encoding; no
assumption that arbitrary bytes are valid values is made. -/
namespace BoundedCopyElementLayout

open GenericOwnedSequence (Sequence Growth)
open OwnedBufferFootprint (Span Contains Separate)
abbrev Byte := Fin 256

structure Layout (α : Type) where
  size : Nat
  align : Nat
  sizePositive : 0 < size
  alignPositive : 0 < align
  alignedSize : align ∣ size
  encode : α → List Byte
  exactWidth : ∀ x, (encode x).length = size

structure Buffer (α : Type) where
  origin : Nat
  base : Nat
  seq : Sequence α

def maxWord : Nat := 2^64 - 1

def allocation (l : Layout α) (base cap : Nat) : Span :=
  ⟨base, base + cap * l.size⟩

def element (l : Layout α) (base i : Nat) : Span :=
  ⟨base + i * l.size, base + (i+1) * l.size⟩

def Fits (l : Layout α) (limit base cap : Nat) : Prop :=
  l.align ∣ base ∧ base + cap * l.size ≤ limit

instance (l : Layout α) (limit base cap : Nat) : Decidable (Fits l limit base cap) := by
  unfold Fits
  infer_instance

def Valid (l : Layout α) (limit : Nat) (b : Buffer α) : Prop :=
  GenericOwnedSequence.Valid b.seq ∧ Fits l limit b.base b.seq.capacity

theorem allocation_order (l : Layout α) (base cap : Nat) :
    (allocation l base cap).lo ≤ (allocation l base cap).hi := by
  simp [allocation]

theorem bounded_total_bytes (l : Layout α) (limit : Nat) (b : Buffer α)
    (valid : Valid l limit b) (wordLimit : limit ≤ maxWord) :
    b.seq.capacity * l.size ≤ maxWord ∧ (allocation l b.base b.seq.capacity).hi ≤ maxWord := by
  have h := valid.2.2
  simp only [allocation]
  omega

theorem element_width (l : Layout α) (base i : Nat) :
    (element l base i).hi = (element l base i).lo + l.size := by
  simp [element, Nat.add_mul, Nat.add_assoc]

theorem element_nonempty (l : Layout α) (base i : Nat) :
    (element l base i).lo < (element l base i).hi := by
  rw [element_width]
  have := l.sizePositive
  omega

theorem element_aligned (l : Layout α) (base i : Nat) (aligned : l.align ∣ base) :
    l.align ∣ (element l base i).lo := by
  obtain ⟨k, hk⟩ := aligned
  obtain ⟨m, hm⟩ := l.alignedSize
  refine ⟨k+i*m, ?_⟩
  change base + i * l.size = l.align * (k + i*m)
  rw [hk, hm, Nat.mul_add]
  ac_rfl

theorem element_order (l : Layout α) (base i j : Nat) (h : i < j) :
    (element l base i).hi ≤ (element l base j).lo := by
  exact Nat.add_le_add_left (Nat.mul_le_mul_right l.size (by omega : i+1 ≤ j)) base

theorem element_separate (l : Layout α) (base i j : Nat) (ne : i ≠ j) :
    Separate (element l base i) (element l base j) := by
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact Or.inr (Or.inr (Or.inl (element_order l base i j lt)))
  · exact Or.inr (Or.inr (Or.inr (element_order l base j i gt)))

theorem element_in_allocation (l : Layout α) (base cap i : Nat) (inside : i < cap) :
    (allocation l base cap).lo ≤ (element l base i).lo ∧
    (element l base i).hi ≤ (allocation l base cap).hi := by
  constructor
  · simp [element, allocation]
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right l.size (by omega : i+1 ≤ cap)) base

theorem initialized_element_bounded (l : Layout α) (limit : Nat) (b : Buffer α)
    (valid : Valid l limit b) (i : Nat) (inside : i < b.seq.initialized.length) :
    b.base ≤ (element l b.base i).lo ∧ (element l b.base i).hi ≤ limit := by
  have h := valid.1
  unfold GenericOwnedSequence.Valid at h
  have bound := element_in_allocation l b.base b.seq.capacity i (by omega)
  exact ⟨bound.1, Nat.le_trans bound.2 valid.2.2⟩

-- Only this encoded active prefix is defined. Inactive storage may have
-- arbitrary physical bytes, but gives no initialized element value here.
def pack (l : Layout α) : List α → List Byte
  | [] => []
  | x :: xs => l.encode x ++ pack l xs

theorem pack_append (l : Layout α) (xs ys : List α) :
    pack l (xs ++ ys) = pack l xs ++ pack l ys := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih => simp [pack, ih, List.append_assoc]

theorem pack_length (l : Layout α) (xs : List α) :
    (pack l xs).length = xs.length * l.size := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih => simp [pack, l.exactWidth, ih, Nat.add_mul, Nat.add_comm]

def initializedBytes (l : Layout α) (b : Buffer α) : List Byte :=
  pack l b.seq.initialized

theorem prefix_bounded (l : Layout α) (limit : Nat) (b : Buffer α) (valid : Valid l limit b) :
    (initializedBytes l b).length ≤ b.seq.capacity * l.size := by
  simp only [initializedBytes, pack_length]
  exact Nat.mul_le_mul_right l.size valid.1

-- A lane observation is only defined for an initialized element and an
-- in-element byte index. This is a relative byte index, never a pointer.
def cellByte (l : Layout α) (b : Buffer α) (i lane : Nat) : Option Byte := do
  let value ← GenericOwnedSequence.read b.seq i
  (l.encode value)[lane]?

theorem cell_missing_element (l : Layout α) (b : Buffer α) (i lane : Nat)
    (outside : b.seq.initialized.length ≤ i) : cellByte l b i lane = none := by
  simp [cellByte, (GenericOwnedSequence.read_none_iff b.seq i).mpr outside]

theorem cell_missing_lane (l : Layout α) (b : Buffer α) (i lane : Nat)
    (outside : l.size ≤ lane) : cellByte l b i lane = none := by
  unfold cellByte
  cases h : GenericOwnedSequence.read b.seq i with
  | none => simp
  | some v =>
    have he : (l.encode v)[lane]? = none := List.getElem?_eq_none_iff.mpr (by rw [l.exactWidth]; exact outside)
    simp [he]

theorem cell_relative_offset (l : Layout α) (base i lane : Nat) (inside : lane < l.size) :
    Contains (element l base i) (base+i*l.size+lane) := by
  unfold Contains
  rw [element_width]
  simp [element] <;> omega

-- The exact segment equation for an existing element, without assuming all
-- byte patterns are encodings of a value. The before/after lists frame the
-- chosen element's byte extent exactly.
theorem pack_element_split (l : Layout α) (xs : List α) (i : Nat) (x : α)
    (present : xs[i]? = some x) :
    pack l xs = pack l (xs.take i) ++ l.encode x ++ pack l (xs.drop (i+1)) := by
  induction xs generalizing i with
  | nil => simp at present
  | cons y ys ih =>
    cases i with
    | zero =>
      simp at present
      subst x
      simp [pack]
    | succ i =>
      have tail : ys[i]? = some x := by simpa using present
      simp [pack, ih i tail, List.append_assoc]

theorem pack_replace_split (l : Layout α) (xs : List α) (i : Nat) (x : α)
    (inside : i < xs.length) :
    pack l (xs.set i x) = pack l (xs.take i) ++ l.encode x ++ pack l (xs.drop (i+1)) := by
  induction xs generalizing i with
  | nil => simp at inside
  | cons y ys ih =>
    cases i with
    | zero => simp [pack]
    | succ i =>
      have tail : i < ys.length := by simpa using inside
      simp [List.set, pack, ih i tail, List.append_assoc]

theorem packed_element_slice (l : Layout α) (xs : List α) (i : Nat) (x : α)
    (present : xs[i]? = some x) :
    ((pack l xs).drop (i*l.size)).take l.size = l.encode x := by
  have inside : i < xs.length := by
    by_cases h : i < xs.length
    · exact h
    · have absent : xs[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      rw [present] at absent
      contradiction
  have offset : (pack l (xs.take i)).length = i*l.size := by
    simp [pack_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt inside)]
  rw [pack_element_split l xs i x present, ← offset, List.append_assoc, List.drop_left, ← l.exactWidth x, List.take_left]

-- Byte-for-byte framing around the replacement: both the original and new
-- flattened buffers have the identical prefix and suffix, and equal widths
-- for the selected element. This says nothing about validity of arbitrary
-- byte patterns or machine stores.
theorem packed_replacement_frame (l : Layout α) (xs : List α) (i : Nat) (old new : α)
    (present : xs[i]? = some old) :
    ∃ front suffix : List Byte,
      pack l xs = front ++ l.encode old ++ suffix ∧
      pack l (xs.set i new) = front ++ l.encode new ++ suffix ∧
      (l.encode old).length = (l.encode new).length := by
  have inside : i < xs.length := by
    by_cases h : i < xs.length
    · exact h
    · have absent : xs[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      rw [present] at absent
      contradiction
  exact ⟨pack l (xs.take i), pack l (xs.drop (i+1)), pack_element_split l xs i old present,
    pack_replace_split l xs i new inside, (l.exactWidth old).trans (l.exactWidth new).symm⟩

-- Reuse the independently defined logical sequence operations and preserve
-- the separate owner identity and allocation base around each one.
def withSeq (b : Buffer α) (s : Sequence α) : Buffer α := {b with seq := s}

def push (b : Buffer α) (x : α) : Bool × Buffer α :=
  let result := GenericOwnedSequence.push b.seq x
  (result.1, withSeq b result.2)

def replace (b : Buffer α) (i : Nat) (x : α) : Option (Buffer α) :=
  (GenericOwnedSequence.replace b.seq i x).map (withSeq b)

def pop (b : Buffer α) : Option α × Buffer α :=
  let result := GenericOwnedSequence.pop b.seq
  (result.1, withSeq b result.2)

theorem push_frame (l : Layout α) (b : Buffer α) (x : α)
    (space : b.seq.initialized.length < b.seq.capacity) :
    (push b x).1 = true ∧ (push b x).2.origin = b.origin ∧
    (push b x).2.base = b.base ∧ (push b x).2.seq.capacity = b.seq.capacity ∧
    initializedBytes l (push b x).2 = initializedBytes l b ++ l.encode x := by
  simp [push, GenericOwnedSequence.push_success _ _ space, withSeq, initializedBytes, pack_append, pack]

theorem push_denied (b : Buffer α) (x : α) (full : b.seq.capacity ≤ b.seq.initialized.length) :
    push b x = (false,b) := by
  simp only [push, GenericOwnedSequence.push_full _ _ full, withSeq] <;> cases b <;> rfl

theorem push_valid (l : Layout α) (limit : Nat) (b : Buffer α) (x : α)
    (valid : Valid l limit b) : Valid l limit (push b x).2 := by
  have h := GenericOwnedSequence.push_valid b.seq x valid.1
  have cap : (GenericOwnedSequence.push b.seq x).2.capacity = b.seq.capacity := by
    by_cases space : b.seq.initialized.length < b.seq.capacity
    · simp [GenericOwnedSequence.push_success _ _ space]
    · simp [GenericOwnedSequence.push_full b.seq x (by omega)]
  exact ⟨h, by simpa [push, withSeq, cap] using valid.2⟩

theorem push_other_bytes (l : Layout α) (b : Buffer α) (x : α) (i lane : Nat)
    (inside : i < b.seq.initialized.length) :
    cellByte l (push b x).2 i lane = cellByte l b i lane := by
  have h := GenericOwnedSequence.push_old_index b.seq x i inside
  simp only [cellByte, push, withSeq, GenericOwnedSequence.read]
  change (do let value ← (GenericOwnedSequence.push b.seq x).2.initialized[i]?; (l.encode value)[lane]?) = _
  rw [h]

theorem push_new_range (l : Layout α) (limit : Nat) (b : Buffer α)
    (valid : Valid l limit b) (space : b.seq.initialized.length < b.seq.capacity) :
    (element l b.base b.seq.initialized.length).lo = b.base + (initializedBytes l b).length ∧
    (element l b.base b.seq.initialized.length).hi ≤ limit ∧
    ∀ i, i < b.seq.initialized.length → Separate (element l b.base i) (element l b.base b.seq.initialized.length) := by
  refine ⟨by simp [element, initializedBytes, pack_length], ?_, ?_⟩
  · exact Nat.le_trans (element_in_allocation l b.base b.seq.capacity _ space).2 valid.2.2
  · intro i hi
    exact element_separate l b.base _ _ (by omega)

theorem replace_exact (l : Layout α) (b : Buffer α) (i : Nat) (x : α)
    (inside : i < b.seq.initialized.length) :
    ∃ post, replace b i x = some post ∧ post.origin = b.origin ∧ post.base = b.base ∧ post.seq.capacity = b.seq.capacity ∧
      initializedBytes l post = pack l (b.seq.initialized.take i) ++ l.encode x ++ pack l (b.seq.initialized.drop (i+1)) := by
  refine ⟨withSeq b {b.seq with initialized := b.seq.initialized.set i x}, ?_⟩
  simp [replace, GenericOwnedSequence.replace_exact _ _ _ inside, withSeq, initializedBytes, pack_replace_split l _ _ _ inside]

theorem replace_valid (l : Layout α) (limit : Nat) (b post : Buffer α) (i : Nat) (x : α)
    (valid : Valid l limit b) (h : replace b i x = some post) : Valid l limit post := by
  unfold replace at h
  cases he : GenericOwnedSequence.replace b.seq i x with
  | none => simp [he] at h
  | some seq =>
    have eq : withSeq b seq = post := by simpa [he] using h
    subst post
    obtain ⟨hv, cap, _⟩ := GenericOwnedSequence.replace_valid b.seq i x seq valid.1 he
    exact ⟨hv, by simpa [withSeq, cap] using valid.2⟩

theorem replace_other_bytes (l : Layout α) (b post : Buffer α) (i j lane : Nat) (x : α)
    (different : j ≠ i) (h : replace b i x = some post) :
    cellByte l post j lane = cellByte l b j lane := by
  unfold replace at h
  cases he : GenericOwnedSequence.replace b.seq i x with
  | none => simp [he] at h
  | some seq =>
    have eq : withSeq b seq = post := by simpa [he] using h
    subst post
    have readEq := GenericOwnedSequence.replace_other b.seq i j x seq different he
    simp only [cellByte, withSeq]
    rw [readEq]

theorem replace_selected_bytes (l : Layout α) (b post : Buffer α) (i lane : Nat) (x : α)
    (h : replace b i x = some post) : cellByte l post i lane = (l.encode x)[lane]? := by
  unfold replace at h
  cases he : GenericOwnedSequence.replace b.seq i x with
  | none => simp [he] at h
  | some seq =>
    have eq : withSeq b seq = post := by simpa [he] using h
    subst post
    have readEq := GenericOwnedSequence.replace_selected b.seq i x seq he
    simp [cellByte, withSeq, readEq]

theorem pop_some_frame (l : Layout α) (b : Buffer α) (x : α)
    (h : (pop b).1 = some x) :
    initializedBytes l b = initializedBytes l (pop b).2 ++ l.encode x ∧
    (pop b).2.origin = b.origin ∧ (pop b).2.base = b.base ∧ (pop b).2.seq.capacity = b.seq.capacity := by
  have present : (GenericOwnedSequence.pop b.seq).1 = some x := h
  obtain ⟨eq, cap⟩ := GenericOwnedSequence.pop_some_frame b.seq x present
  change pack l b.seq.initialized = pack l (GenericOwnedSequence.pop b.seq).2.initialized ++ l.encode x ∧ _
  refine ⟨?_, rfl, rfl, cap⟩
  calc
    pack l b.seq.initialized = pack l ((GenericOwnedSequence.pop b.seq).2.initialized ++ [x]) := congrArg (pack l) eq
    _ = _ := by simp [pack_append, pack]

theorem pop_valid (l : Layout α) (limit : Nat) (b : Buffer α) (valid : Valid l limit b) : Valid l limit (pop b).2 := by
  have h := GenericOwnedSequence.pop_valid b.seq valid.1
  have cap := GenericOwnedSequence.pop_capacity b.seq
  exact ⟨h, by simpa [pop, withSeq, cap] using valid.2⟩

theorem pop_other_bytes (l : Layout α) (b : Buffer α) (x : α) (i lane : Nat)
    (h : (pop b).1 = some x) (inside : i < (pop b).2.seq.initialized.length) :
    cellByte l (pop b).2 i lane = cellByte l b i lane := by
  have present : (GenericOwnedSequence.pop b.seq).1 = some x := h
  have readEq := GenericOwnedSequence.pop_remaining_read_frame b.seq x present i inside
  change (do let v ← GenericOwnedSequence.read (GenericOwnedSequence.pop b.seq).2 i; (l.encode v)[lane]?) = _
  rw [readEq]
  rfl

theorem pop_uninitializes_last (l : Layout α) (b : Buffer α) (x : α) (lane : Nat)
    (h : (pop b).1 = some x) : cellByte l (pop b).2 (b.seq.initialized.length-1) lane = none := by
  have present : (GenericOwnedSequence.pop b.seq).1 = some x := h
  have readEq := GenericOwnedSequence.pop_removed_cell_absent b.seq x present
  change (do let v ← GenericOwnedSequence.read (GenericOwnedSequence.pop b.seq).2 (b.seq.initialized.length-1); (l.encode v)[lane]?) = _
  simp [readEq]

-- Abstract relocation: accepted growth must have checked capacity and a
-- fresh nonoverlapping aligned region. No-op and rejected growth preserve
-- the complete old logical owner, including base and initialized data.
def CanMove (l : Layout α) (limit : Nat) (b : Buffer α) (newBase target : Nat) : Prop :=
  Fits l limit newBase target ∧ Separate (allocation l b.base b.seq.capacity) (allocation l newBase target)

instance (l : Layout α) (limit : Nat) (b : Buffer α) (newBase target : Nat) :
    Decidable (CanMove l limit b newBase target) := by
  unfold CanMove Separate
  infer_instance

structure ReserveObservation (α : Type) where
  success : Bool
  moved : Bool
  post : Buffer α

def reserve (l : Layout α) (limit : Nat) (b : Buffer α) (newBase target : Nat) (response : Growth) : ReserveObservation α :=
  if target ≤ b.seq.capacity then ⟨true, false, b⟩
  else match response with
    | .denied => ⟨false, false, b⟩
    | .available => if CanMove l limit b newBase target then
        ⟨true, true, {b with base := newBase, seq := {b.seq with capacity := target}}⟩
      else ⟨false, false, b⟩

theorem reserve_denial_unchanged (l : Layout α) (limit : Nat) (b : Buffer α) (newBase target : Nat) :
    (reserve l limit b newBase target .denied).post = b := by
  unfold reserve
  split <;> rfl

theorem reserve_noop (l : Layout α) (limit : Nat) (b : Buffer α) (newBase target : Nat) (response : Growth)
    (fits : target ≤ b.seq.capacity) : reserve l limit b newBase target response = ⟨true,false,b⟩ := by
  simp [reserve, fits]

theorem reserve_move_exact (l : Layout α) (limit : Nat) (b : Buffer α) (newBase target : Nat)
    (strict : b.seq.capacity < target) (allowed : CanMove l limit b newBase target) :
    reserve l limit b newBase target .available = ⟨true,true,{b with base := newBase, seq := {b.seq with capacity := target}}⟩ := by
  simp [reserve, Nat.not_le.mpr strict, allowed]

theorem reserve_failure_frame (l : Layout α) (limit : Nat) (b : Buffer α) (newBase target : Nat) (response : Growth)
    (failed : (reserve l limit b newBase target response).success = false) :
    (reserve l limit b newBase target response).post = b := by
  by_cases small : target ≤ b.seq.capacity
  · simp [reserve, small] at failed
  · cases response with
    | denied => simp [reserve, small]
    | available =>
      by_cases allowed : CanMove l limit b newBase target
      · simp [reserve, small, allowed] at failed
      · simp [reserve, small, allowed]

theorem reserve_prefix_exact (l : Layout α) (limit : Nat) (b : Buffer α) (newBase target : Nat) (response : Growth) :
    (reserve l limit b newBase target response).post.origin = b.origin ∧
    initializedBytes l (reserve l limit b newBase target response).post = initializedBytes l b ∧
    ∀ i lane, cellByte l (reserve l limit b newBase target response).post i lane = cellByte l b i lane := by
  by_cases small : target ≤ b.seq.capacity
  · simp [reserve, small]
  · cases response with
    | denied => simp [reserve, small]
    | available =>
      by_cases allowed : CanMove l limit b newBase target
      · simp [reserve, small, allowed, initializedBytes, cellByte, GenericOwnedSequence.read]
      · simp [reserve, small, allowed]

theorem reserve_valid (l : Layout α) (limit : Nat) (b : Buffer α) (newBase target : Nat) (response : Growth) (valid : Valid l limit b) :
    Valid l limit (reserve l limit b newBase target response).post := by
  by_cases small : target ≤ b.seq.capacity
  · simpa [reserve, small] using valid
  · cases response with
    | denied => simpa [reserve, small] using valid
    | available =>
      by_cases allowed : CanMove l limit b newBase target
      · rw [reserve_move_exact l limit b newBase target (by omega) allowed]
        have initBound := valid.1
        unfold GenericOwnedSequence.Valid at initBound
        exact ⟨by change b.seq.initialized.length ≤ target; omega, allowed.1⟩
      · simpa [reserve, small, allowed] using valid

theorem relocation_disjoint (l : Layout α) (limit : Nat) (b : Buffer α) (newBase target : Nat)
    (allowed : CanMove l limit b newBase target) :
    ¬ ∃ address, Contains (allocation l b.base b.seq.capacity) address ∧ Contains (allocation l newBase target) address := by
  exact (OwnedBufferFootprint.separate_iff_no_common_index _ _ (allocation_order _ _ _) (allocation_order _ _ _)).mp allowed.2

end BoundedCopyElementLayout

#print axioms BoundedCopyElementLayout.allocation_order
#print axioms BoundedCopyElementLayout.bounded_total_bytes
#print axioms BoundedCopyElementLayout.element_width
#print axioms BoundedCopyElementLayout.element_nonempty
#print axioms BoundedCopyElementLayout.element_aligned
#print axioms BoundedCopyElementLayout.element_order
#print axioms BoundedCopyElementLayout.element_separate
#print axioms BoundedCopyElementLayout.element_in_allocation
#print axioms BoundedCopyElementLayout.initialized_element_bounded
#print axioms BoundedCopyElementLayout.pack_append
#print axioms BoundedCopyElementLayout.pack_length
#print axioms BoundedCopyElementLayout.prefix_bounded
#print axioms BoundedCopyElementLayout.cell_missing_element
#print axioms BoundedCopyElementLayout.cell_missing_lane
#print axioms BoundedCopyElementLayout.cell_relative_offset
#print axioms BoundedCopyElementLayout.pack_element_split
#print axioms BoundedCopyElementLayout.pack_replace_split
#print axioms BoundedCopyElementLayout.push_frame
#print axioms BoundedCopyElementLayout.push_denied
#print axioms BoundedCopyElementLayout.push_valid
#print axioms BoundedCopyElementLayout.push_other_bytes
#print axioms BoundedCopyElementLayout.push_new_range
#print axioms BoundedCopyElementLayout.replace_exact
#print axioms BoundedCopyElementLayout.replace_valid
#print axioms BoundedCopyElementLayout.replace_other_bytes
#print axioms BoundedCopyElementLayout.replace_selected_bytes
#print axioms BoundedCopyElementLayout.pop_some_frame
#print axioms BoundedCopyElementLayout.pop_valid
#print axioms BoundedCopyElementLayout.pop_other_bytes
#print axioms BoundedCopyElementLayout.pop_uninitializes_last
#print axioms BoundedCopyElementLayout.reserve_denial_unchanged
#print axioms BoundedCopyElementLayout.reserve_noop
#print axioms BoundedCopyElementLayout.reserve_move_exact
#print axioms BoundedCopyElementLayout.reserve_failure_frame
#print axioms BoundedCopyElementLayout.reserve_prefix_exact
#print axioms BoundedCopyElementLayout.reserve_valid
#print axioms BoundedCopyElementLayout.relocation_disjoint

#print axioms BoundedCopyElementLayout.packed_element_slice
#print axioms BoundedCopyElementLayout.packed_replacement_frame
