import Lean

/-! Independent mathematics for selected owned-buffer obligations. This model
    does not execute Rust, relate MIR to machine code, or model a raw pointer. -/
namespace OwnedBufferFootprint

structure Span where
  lo : Nat
  hi : Nat

def Contains (s : Span) (i : Nat) : Prop := s.lo ≤ i ∧ i < s.hi

def Separate (a b : Span) : Prop :=
  a.lo = a.hi ∨ b.lo = b.hi ∨ a.hi ≤ b.lo ∨ b.hi ≤ a.lo

theorem separate_iff_no_common_index (a b : Span) (ha : a.lo ≤ a.hi)
    (hb : b.lo ≤ b.hi) :
    Separate a b ↔ ¬ ∃ i, Contains a i ∧ Contains b i := by
  unfold Separate Contains
  constructor
  · intro h ⟨i, ⟨h₁,h₂⟩, h₃,h₄⟩
    omega
  · intro h
    apply Classical.byContradiction
    intro bad
    apply h
    refine ⟨max a.lo b.lo, ⟨Nat.le_max_left .., ?_⟩, Nat.le_max_right .., ?_⟩
    all_goals omega

structure Loan where
  span : Span
  exclusive : Bool

def Compatible (a b : Loan) : Prop :=
  (a.exclusive = false ∧ b.exclusive = false) ∨ Separate a.span b.span

theorem shared_or_disjoint (a b : Loan) (compat : Compatible a b)
    (ha : a.span.lo ≤ a.span.hi) (hb : b.span.lo ≤ b.span.hi)
    (common : ∃ i, Contains a.span i ∧ Contains b.span i) :
    a.exclusive = false ∧ b.exclusive = false := by
  rcases compat with shared | disjoint
  · exact shared
  · exact False.elim ((separate_iff_no_common_index _ _ ha hb).mp disjoint common)

theorem view_offset_stays_in_prefix (s : Span) (idx initialized : Nat)
    (h₁ : s.lo ≤ s.hi) (h₂ : s.hi ≤ initialized)
    (h₃ : idx < s.hi - s.lo) :
    Contains s (s.lo + idx) ∧ s.lo + idx < initialized := by
  unfold Contains
  omega

structure Row where
  owner : Nat
  len : Nat
  cap : Nat
  loans : List Loan

def push (r : Row) : Option Row :=
  if r.loans.isEmpty && r.len < r.cap then some { r with len := r.len + 1 } else none

theorem push_post (r r' : Row) (h : push r = some r') :
    r'.len = r.len + 1 ∧ r'.len ≤ r'.cap ∧ r'.owner = r.owner ∧ r'.loans = [] := by
  unfold push at h
  split at h
  next ok =>
    cases h
    simp at ok
    simp [ok.1]
    omega
  next => contradiction

structure Store where
  next : Nat
  cells : Nat → Option Row

def put (s : Store) (i : Nat) (r : Option Row) : Store :=
  { s with cells := fun j => if j = i then r else s.cells j }

def Frontier (s : Store) : Prop := ∀ j, s.next ≤ j → s.cells j = none

-- Allocation refusal does not consume an identity. The caller separately
-- checks the owner's place is vacant and the requested layout is valid.
def allocate (s : Store) (owner cap : Nat) (accepted : Bool) : Store :=
  if accepted then
    { put s s.next (some ⟨owner, 0, cap, []⟩) with next := s.next + 1 }
  else s

theorem allocation_failure_frame (s : Store) (owner cap : Nat) :
    allocate s owner cap false = s := rfl

theorem allocation_preserves_frontier (s : Store) (owner cap : Nat)
    (h : Frontier s) : Frontier (allocate s owner cap true) := by
  intro j hj
  simp [allocate, put] at hj ⊢
  have ne : j ≠ s.next := by omega
  simp [ne, h j (by omega)]

theorem allocation_preserves_older (s : Store) (owner cap j : Nat) (old : j < s.next) :
    (allocate s owner cap true).cells j = s.cells j := by
  simp [allocate, put, Nat.ne_of_lt old]

def release (s : Store) (id owner : Nat) : Option Store := do
  let r ← s.cells id
  if r.owner == owner && r.loans.isEmpty then some (put s id none) else none

theorem release_marks_dead (s s' : Store) (id owner : Nat)
    (h : release s id owner = some s') :
    s'.cells id = none ∧ s'.next = s.next ∧ ∃ r, s.cells id = some r ∧ r.loans = [] := by
  cases hrow : s.cells id with
  | none => simp [release, hrow] at h
  | some r =>
    by_cases valid : r.owner = owner ∧ r.loans = []
    · simp [release, hrow, valid.1, valid.2] at h
      cases h
      simp [put, valid.2]
    · simp [release, hrow, valid] at h

theorem no_double_release (s s' : Store) (id owner nextOwner : Nat)
    (h : release s id owner = some s') : release s' id nextOwner = none := by
  simp [release, (release_marks_dead _ _ _ _ h).1]

end OwnedBufferFootprint
