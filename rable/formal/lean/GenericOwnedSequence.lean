import Lean

/-! Pure logical model of a homogeneous initialized sequence of ordinary
    closed values. The type parameter fixes the entire element shape.
    Capacity is measured in elements; no physical allocation, address,
    storage representation, host effect or source admission is modeled.
    A growth answer is supplied independently from the logical state. -/
namespace GenericOwnedSequence

structure Sequence (α : Type) where
  initialized : List α
  capacity : Nat

def Valid {α : Type} (s : Sequence α) : Prop :=
  s.initialized.length ≤ s.capacity

def empty (α : Type) : Sequence α := ⟨[], 0⟩

theorem empty_valid (α : Type) : Valid (empty α) := by
  simp [Valid, empty]

inductive Growth where
  | available
  | denied

structure ReserveObservation (α : Type) where
  success : Bool
  usedResponse : Bool
  post : Sequence α

def reserve {α : Type} (s : Sequence α) (target : Nat) (answer : Growth) :
    ReserveObservation α :=
  if target ≤ s.capacity then ⟨true, false, s⟩
  else match answer with
    | .available => ⟨true, true, { s with capacity := target }⟩
    | .denied => ⟨false, true, s⟩

theorem reserve_noop {α : Type} (s : Sequence α) (target : Nat) (answer : Growth)
    (bound : target ≤ s.capacity) : reserve s target answer = ⟨true, false, s⟩ := by
  simp [reserve, bound]

theorem reserve_available {α : Type} (s : Sequence α) (target : Nat)
    (strict : s.capacity < target) :
    reserve s target .available = ⟨true, true, { s with capacity := target }⟩ := by
  simp [reserve, Nat.not_le.mpr strict]

theorem reserve_denied {α : Type} (s : Sequence α) (target : Nat)
    (strict : s.capacity < target) :
    reserve s target .denied = ⟨false, true, s⟩ := by
  simp [reserve, Nat.not_le.mpr strict]

theorem reserve_response_exact {α : Type} (s : Sequence α) (target : Nat) (answer : Growth) :
    (reserve s target answer).usedResponse = true ↔ s.capacity < target := by
  by_cases small : target ≤ s.capacity
  · simp [reserve, small, Nat.not_lt.mpr small]
  · cases answer <;> simp [reserve, small, Nat.lt_of_not_ge small]

theorem reserve_prefix {α : Type} (s : Sequence α) (target : Nat) (answer : Growth) :
    (reserve s target answer).post.initialized = s.initialized := by
  by_cases small : target ≤ s.capacity
  · simp [reserve, small]
  · cases answer <;> simp [reserve, small]

theorem reserve_failure_frame {α : Type} (s : Sequence α) (target : Nat) (answer : Growth)
    (failed : (reserve s target answer).success = false) :
    (reserve s target answer).post = s := by
  by_cases small : target ≤ s.capacity
  · simp [reserve, small] at failed
  · cases answer <;> simp [reserve, small] at failed ⊢

theorem reserve_valid {α : Type} (s : Sequence α) (target : Nat) (answer : Growth)
    (valid : Valid s) : Valid (reserve s target answer).post := by
  by_cases small : target ≤ s.capacity
  · simpa [reserve, small] using valid
  · cases answer with
    | denied => simpa [reserve, small] using valid
    | available =>
      simp [reserve, small, Valid] at valid ⊢
      omega

/-- Push never implicitly resizes; failure leaves the complete state. -/
def push {α : Type} (s : Sequence α) (x : α) : Bool × Sequence α :=
  if s.initialized.length < s.capacity then
    (true, { s with initialized := s.initialized ++ [x] })
  else (false,s)

theorem push_success {α : Type} (s : Sequence α) (x : α)
    (space : s.initialized.length < s.capacity) :
    push s x = (true, { s with initialized := s.initialized ++ [x] }) := by
  simp [push, space]

theorem push_full {α : Type} (s : Sequence α) (x : α)
    (full : s.capacity ≤ s.initialized.length) : push s x = (false,s) := by
  simp [push, Nat.not_lt.mpr full]

theorem push_valid {α : Type} (s : Sequence α) (x : α)
    (valid : Valid s) : Valid (push s x).2 := by
  by_cases space : s.initialized.length < s.capacity
  · simp [push, space, Valid]
    omega
  · simpa [push, space] using valid

theorem push_old_index {α : Type} (s : Sequence α) (x : α)
    (i : Nat) (initialized : i < s.initialized.length) :
    (push s x).2.initialized[i]? = s.initialized[i]? := by
  unfold push
  split
  · exact List.getElem?_append_left initialized
  · rfl

/-- The abstract pop relation returns the actual last initialized value.
    An empty sequence has no dummy element and does not shrink. -/
def pop {α : Type} (s : Sequence α) : Option α × Sequence α :=
  match s.initialized.reverse with
  | [] => (none,s)
  | last :: rest => (some last, { s with initialized := rest.reverse })

theorem pop_empty {α : Type} (s : Sequence α) (emptyPrefix : s.initialized = []) :
    pop s = (none,s) := by
  simp [pop, emptyPrefix]

theorem pop_none_frame {α : Type} (s : Sequence α)
    (absent : (pop s).1 = none) : (pop s).2 = s ∧ s.initialized = [] := by
  cases h : s.initialized.reverse with
  | nil =>
    exact ⟨by simp [pop,h], List.reverse_eq_nil_iff.mp h⟩
  | cons head tail => simp [pop, h] at absent

theorem pop_some_frame {α : Type} (s : Sequence α) (x : α)
    (present : (pop s).1 = some x) :
    s.initialized = (pop s).2.initialized ++ [x] ∧ (pop s).2.capacity = s.capacity := by
  cases h : s.initialized.reverse with
  | nil => simp [pop, h] at present
  | cons head tail =>
    have equalHead : head = x := by simpa [pop, h] using present
    have prefixEq : s.initialized = tail.reverse ++ [head] := by
      simpa only [List.reverse_reverse,List.reverse_cons] using congrArg List.reverse h
    constructor
    · simpa [pop, h, equalHead] using prefixEq
    · simp [pop, h]

theorem pop_valid {α : Type} (s : Sequence α) (valid : Valid s) : Valid (pop s).2 := by
  cases result : (pop s).1 with
  | none =>
    rw [(pop_none_frame s result).1]
    exact valid
  | some x =>
    obtain ⟨prefixEq,cap⟩ := pop_some_frame s x result
    unfold Valid at *
    rw [prefixEq, List.length_append] at valid
    simp at valid
    rw [cap]
    omega

theorem pop_after_push {α : Type} (s : Sequence α) (x : α)
    (space : s.initialized.length < s.capacity) :
    pop (push s x).2 = (some x,s) := by
  simp [push, space, pop, List.reverse_append]

/-- A mathematical optional observation. A proof-required indexing
    primitive must establish that it returns some, not invent a value. -/
def read {α : Type} (s : Sequence α) (i : Nat) : Option α :=
  s.initialized[i]?

theorem read_none_iff {α : Type} (s : Sequence α) (i : Nat) :
    read s i = none ↔ s.initialized.length ≤ i := by
  exact List.getElem?_eq_none_iff

/-- Optional replacement of an already initialized cell; none produces
    no replacement state. This is not a decision about source syntax. -/
def replace {α : Type} (s : Sequence α) (i : Nat) (x : α) : Option (Sequence α) :=
  if i < s.initialized.length then
    some { s with initialized := s.initialized.set i x }
  else none

theorem replace_refused {α : Type} (s : Sequence α) (i : Nat) (x : α)
    (missing : s.initialized.length ≤ i) : replace s i x = none := by
  simp [replace, Nat.not_lt.mpr missing]

theorem replace_exact {α : Type} (s : Sequence α) (i : Nat) (x : α)
    (inside : i < s.initialized.length) :
    replace s i x = some { s with initialized := s.initialized.set i x } := by
  simp [replace, inside]

theorem replace_valid {α : Type} (s : Sequence α) (i : Nat) (x : α) (post : Sequence α)
    (valid : Valid s) (result : replace s i x = some post) :
    Valid post ∧ post.capacity = s.capacity ∧ post.initialized.length = s.initialized.length := by
  by_cases inside : i < s.initialized.length
  · rw [replace_exact s i x inside] at result
    injection result with eq
    subst post
    simp [Valid, List.length_set]
    exact valid
  · simp [replace, inside] at result

theorem replace_selected {α : Type} (s : Sequence α) (i : Nat) (x : α) (post : Sequence α)
    (result : replace s i x = some post) : read post i = some x := by
  by_cases inside : i < s.initialized.length
  · rw [replace_exact s i x inside] at result
    injection result with eq
    subst post
    simp [read, List.getElem?_set, inside]
  · simp [replace, inside] at result

theorem replace_other {α : Type} (s : Sequence α) (i j : Nat) (x : α) (post : Sequence α)
    (different : j ≠ i) (result : replace s i x = some post) : read post j = read s j := by
  by_cases inside : i < s.initialized.length
  · rw [replace_exact s i x inside] at result
    injection result with eq
    subst post
    simp [read, List.getElem?_set, different, Ne.symm different]
  · simp [replace, inside] at result

/-- Logical owner identity is distinct from an initialized value. The
    source and destination are typed at the same element shape. -/
structure Owned (α : Type) where
  origin : Nat
  sequence : Sequence α

def withSequence {α : Type} (owner : Owned α) (sequence : Sequence α) : Owned α :=
  { owner with sequence := sequence }

theorem update_keeps_origin {α : Type} (owner : Owned α) (post : Sequence α) :
    (withSequence owner post).origin = owner.origin := rfl

/-- One successful linear transfer from a live source into a vacant
    destination. Invalid slots produce no successor, not a copied owner. -/
def move {α : Type} (source destination : Option (Owned α)) :
    Option (Option (Owned α) × Option (Owned α)) :=
  match source,destination with
  | some owner, none => some (none,some owner)
  | _,_ => none

theorem move_preserves_exact_owner {α : Type} (owner : Owned α) :
    move (some owner) none = some (none, some owner) := rfl

theorem move_vacant_rejected {α : Type} (destination : Option (Owned α)) :
    move (α := α) none destination = none := by cases destination <;> rfl

theorem move_occupied_rejected {α : Type} (source : Option (Owned α)) (peer : Owned α) :
    move source (some peer) = none := by cases source <;> rfl

/-- Proposed logical word budget, not physical byte size. Count even
    zero-width values at least once. The existing byte profile is the
    width-one case. General layout/shape admission is a separate premise. -/
def capFor (width : Nat) : Nat := min 64 (64 / max 1 width)

theorem cap_for_bound (width n : Nat) (allowed : n ≤ capFor width) :
    n ≤ 64 ∧ n * max 1 width ≤ 64 := by
  unfold capFor at allowed
  constructor
  · exact Nat.le_trans allowed (Nat.min_le_left ..)
  · have quotient : n ≤ 64 / max 1 width := Nat.le_trans allowed (Nat.min_le_right ..)
    exact Nat.le_trans (Nat.mul_le_mul_right _ quotient) (Nat.div_mul_le_self ..)

theorem byte_capacity : capFor 1 = 64 := by decide

#print axioms empty_valid
#print axioms reserve_noop
#print axioms reserve_available
#print axioms reserve_denied
#print axioms reserve_response_exact
#print axioms reserve_prefix
#print axioms reserve_failure_frame
#print axioms reserve_valid
#print axioms push_success
#print axioms push_full
#print axioms push_valid
#print axioms push_old_index
#print axioms pop_empty
#print axioms pop_none_frame
#print axioms pop_some_frame
#print axioms pop_valid
#print axioms pop_after_push
#print axioms read_none_iff
#print axioms replace_refused
#print axioms replace_exact
#print axioms replace_valid
#print axioms replace_selected
#print axioms replace_other
#print axioms update_keeps_origin
#print axioms move_preserves_exact_owner
#print axioms move_vacant_rejected
#print axioms move_occupied_rejected
#print axioms cap_for_bound
#print axioms byte_capacity

end GenericOwnedSequence
