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

-- Complete conditional outcomes of pop and replace.
theorem sequence_eq {α : Type} (a b : Sequence α)
    (prefixEq : a.initialized = b.initialized) (capEq : a.capacity = b.capacity) : a = b := by
  cases a
  cases b
  simp_all

theorem pop_snoc {α : Type} (xs : List α) (x : α) (cap : Nat) :
    pop (⟨xs ++ [x], cap⟩ : Sequence α) = (some x, ⟨xs,cap⟩) := by
  simp [pop, List.reverse_append]

theorem pop_none_iff_empty {α : Type} (s : Sequence α) :
    (pop s).1 = none ↔ s.initialized = [] := by
  constructor
  · intro h
    exact (pop_none_frame s h).2
  · intro h
    rw [pop_empty s h]

theorem pop_some_iff_snoc {α : Type} (s : Sequence α) (x : α) :
    (pop s).1 = some x ↔ ∃ xs, s.initialized = xs ++ [x] := by
  constructor
  · intro h
    exact ⟨(pop s).2.initialized, (pop_some_frame s x h).1⟩
  · rintro ⟨xs, h⟩
    cases s with
    | mk data cap =>
      change data = xs ++ [x] at h
      rw [h, pop_snoc]

theorem pop_some_iff_nonempty {α : Type} (s : Sequence α) :
    (∃ x, (pop s).1 = some x) ↔ s.initialized ≠ [] := by
  constructor
  · rintro ⟨x, h⟩ emptyPrefix
    rw [pop_empty s emptyPrefix] at h
    contradiction
  · intro nonempty
    cases outcome : (pop s).1 with
    | none => exact False.elim (nonempty ((pop_none_iff_empty s).mp outcome))
    | some x => exact ⟨x, rfl⟩

theorem pop_capacity {α : Type} (s : Sequence α) : (pop s).2.capacity = s.capacity := by
  cases h : (pop s).1 with
  | none => rw [(pop_none_frame s h).1]
  | some x => exact (pop_some_frame s x h).2

theorem pop_some_length {α : Type} (s : Sequence α) (x : α)
    (h : (pop s).1 = some x) :
    (pop s).2.initialized.length + 1 = s.initialized.length := by
  have prefixEq := (pop_some_frame s x h).1
  calc
    (pop s).2.initialized.length + 1 = ((pop s).2.initialized ++ [x]).length := by simp
    _ = s.initialized.length := congrArg List.length prefixEq.symm

theorem pop_last_exact {α : Type} (s : Sequence α) (x : α)
    (h : (pop s).1 = some x) :
    read s (s.initialized.length - 1) = some x := by
  have prefixEq := (pop_some_frame s x h).1
  unfold read
  rw [prefixEq]
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [List.getElem?_append_right (by omega)]
  simp

theorem pop_remaining_read_frame {α : Type} (s : Sequence α) (x : α)
    (h : (pop s).1 = some x) (i : Nat)
    (inside : i < (pop s).2.initialized.length) :
    read (pop s).2 i = read s i := by
  unfold read
  calc
    (pop s).2.initialized[i]? = ((pop s).2.initialized ++ [x])[i]? :=
      (List.getElem?_append_left inside).symm
    _ = s.initialized[i]? :=
      congrArg (fun xs : List α => xs[i]?) (pop_some_frame s x h).1.symm

theorem pop_removed_cell_absent {α : Type} (s : Sequence α) (x : α)
    (h : (pop s).1 = some x) :
    read (pop s).2 (s.initialized.length - 1) = none := by
  apply (read_none_iff _ _).mpr
  have len := pop_some_length s x h
  omega

theorem push_after_pop {α : Type} (s : Sequence α) (x : α)
    (valid : Valid s) (h : (pop s).1 = some x) : push (pop s).2 x = (true,s) := by
  obtain ⟨prefixEq, cap⟩ := pop_some_frame s x h
  have len := pop_some_length s x h
  unfold Valid at valid
  have space : (pop s).2.initialized.length < (pop s).2.capacity := by omega
  rw [push_success _ _ space]
  congr 1
  apply sequence_eq
  · exact prefixEq.symm
  · exact cap

/-- TryReplace's ordinary observation returns a copy of the exact old
    value, or None with the entire owner sequence unchanged. The earlier
    replace function is a partial poststate relation; this total relation
    records the actual conditional value as well. -/
def replaceValue {α : Type} (s : Sequence α) (i : Nat) (x : α) :
    Option α × Sequence α :=
  match read s i with
  | none => (none,s)
  | some old => (some old, { s with initialized := s.initialized.set i x })

theorem replace_value_old_exact {α : Type} (s : Sequence α) (i : Nat) (x : α) :
    (replaceValue s i x).1 = read s i := by
  unfold replaceValue
  cases read s i <;> rfl

theorem replace_value_none_iff {α : Type} (s : Sequence α) (i : Nat) (x : α) :
    (replaceValue s i x).1 = none ↔ s.initialized.length ≤ i := by
  rw [replace_value_old_exact]
  exact read_none_iff s i

theorem replace_value_none_frame {α : Type} (s : Sequence α) (i : Nat) (x : α)
    (missing : s.initialized.length ≤ i) : replaceValue s i x = (none,s) := by
  simp [replaceValue, (read_none_iff s i).mpr missing]

theorem replace_value_some_iff {α : Type} (s : Sequence α) (i : Nat) (x old : α) :
    (replaceValue s i x).1 = some old ↔ read s i = some old := by
  rw [replace_value_old_exact]

theorem replace_value_some_exact {α : Type} (s : Sequence α) (i : Nat) (x old : α)
    (atOld : read s i = some old) :
    replaceValue s i x = (some old, { s with initialized := s.initialized.set i x }) := by
  simp [replaceValue, atOld]

theorem replace_value_some_iff_inside {α : Type} (s : Sequence α) (i : Nat) (x : α) :
    (∃ old, (replaceValue s i x).1 = some old) ↔ i < s.initialized.length := by
  constructor
  · rintro ⟨old, h⟩
    by_cases inside : i < s.initialized.length
    · exact inside
    · rw [replace_value_none_frame s i x (Nat.le_of_not_gt inside)] at h
      contradiction
  · intro inside
    cases h : read s i with
    | none => exact False.elim (Nat.not_le.mpr inside ((read_none_iff s i).mp h))
    | some old => exact ⟨old, (replace_value_some_iff s i x old).mpr h⟩

theorem replace_value_geometry {α : Type} (s : Sequence α) (i : Nat) (x : α) :
    (replaceValue s i x).2.capacity = s.capacity ∧
    (replaceValue s i x).2.initialized.length = s.initialized.length := by
  unfold replaceValue
  cases read s i <;> simp [List.length_set]

theorem replace_value_valid {α : Type} (s : Sequence α) (i : Nat) (x : α)
    (valid : Valid s) : Valid (replaceValue s i x).2 := by
  obtain ⟨cap, len⟩ := replace_value_geometry s i x
  unfold Valid
  rw [cap, len]
  exact valid

theorem replace_value_partial_corresponds {α : Type} (s : Sequence α) (i : Nat) (x : α) :
    replace s i x =
      match (replaceValue s i x).1 with
      | none => none
      | some _ => some (replaceValue s i x).2 := by
  by_cases inside : i < s.initialized.length
  · rw [replace_exact s i x inside]
    obtain ⟨old, h⟩ := (replace_value_some_iff_inside s i x).mpr inside
    rw [replace_value_some_exact s i x old ((replace_value_some_iff s i x old).mp h)]
  · have missing := Nat.le_of_not_gt inside
    rw [replace_refused s i x missing, replace_value_none_frame s i x missing]

theorem replace_value_selected {α : Type} (s : Sequence α) (i : Nat) (x old : α)
    (h : (replaceValue s i x).1 = some old) : read (replaceValue s i x).2 i = some x := by
  have inside := (replace_value_some_iff_inside s i x).mp ⟨old,h⟩
  rw [replace_value_some_exact s i x old ((replace_value_some_iff s i x old).mp h)]
  simp [read, List.getElem?_set, inside]

theorem replace_value_other {α : Type} (s : Sequence α) (i j : Nat) (x : α)
    (different : j ≠ i) : read (replaceValue s i x).2 j = read s j := by
  unfold replaceValue
  cases read s i <;> simp [read, List.getElem?_set, different, Ne.symm different]

theorem replace_value_twice_old_exact {α : Type} (s : Sequence α) (i : Nat) (x y old : α)
    (h : (replaceValue s i x).1 = some old) :
    (replaceValue (replaceValue s i x).2 i y).1 = some x := by
  rw [replace_value_old_exact]
  exact replace_value_selected s i x old h

theorem replace_value_restore {α : Type} (s : Sequence α) (i : Nat) (x old : α)
    (h : (replaceValue s i x).1 = some old) :
    replaceValue (replaceValue s i x).2 i old = (some x,s) := by
  apply Prod.ext
  · exact replace_value_twice_old_exact s i x old old h
  · apply sequence_eq
    · apply List.ext_getElem?
      intro j
      change read (replaceValue (replaceValue s i x).2 i old).2 j = read s j
      by_cases same : j = i
      · subst j
        rw [replace_value_selected _ _ _ x (replace_value_twice_old_exact _ _ _ _ old h)]
        exact ((replace_value_some_iff _ _ _ _).mp h).symm
      · rw [replace_value_other _ _ _ _ same, replace_value_other _ _ _ _ same]
    · rw [(replace_value_geometry (replaceValue s i x).2 i old).1,
          (replace_value_geometry s i x).1]

-- Distinct element types can coexist as unrelated owners; immutable
-- returned ordinary values never introduce a new owning identity.
structure PeerFrame (α β : Type) where
  focus : Owned α
  peer : Owned β

def popFocus {α β : Type} (state : PeerFrame α β) : Option α × PeerFrame α β :=
  let step := pop state.focus.sequence
  (step.1, { state with focus := withSequence state.focus step.2 })

def replaceFocus {α β : Type} (state : PeerFrame α β) (i : Nat) (x : α) :
    Option α × PeerFrame α β :=
  let step := replaceValue state.focus.sequence i x
  (step.1, { state with focus := withSequence state.focus step.2 })

theorem pop_focus_frame {α β : Type} (s : PeerFrame α β) :
    (popFocus s).2.focus.origin = s.focus.origin ∧
    (popFocus s).2.focus.sequence.capacity = s.focus.sequence.capacity ∧
    (popFocus s).2.peer = s.peer := by
  exact ⟨rfl, pop_capacity s.focus.sequence, rfl⟩

theorem replace_focus_frame {α β : Type} (s : PeerFrame α β) (i : Nat) (x : α) :
    (replaceFocus s i x).2.focus.origin = s.focus.origin ∧
    (replaceFocus s i x).2.focus.sequence.capacity = s.focus.sequence.capacity ∧
    (replaceFocus s i x).2.focus.sequence.initialized.length = s.focus.sequence.initialized.length ∧
    (replaceFocus s i x).2.peer = s.peer := by
  exact ⟨rfl, (replace_value_geometry s.focus.sequence i x).1,
    (replace_value_geometry s.focus.sequence i x).2, rfl⟩

theorem pop_focus_none_exact {α β : Type} (s : PeerFrame α β)
    (h : s.focus.sequence.initialized = []) : popFocus s = (none,s) := by
  unfold popFocus
  rw [pop_empty _ h]
  cases s
  simp [withSequence]

theorem replace_focus_none_exact {α β : Type} (s : PeerFrame α β) (i : Nat) (x : α)
    (h : s.focus.sequence.initialized.length ≤ i) : replaceFocus s i x = (none,s) := by
  unfold replaceFocus
  rw [replace_value_none_frame _ _ _ h]
  cases s
  simp [withSequence]

theorem pop_focus_distinct_origin {α β : Type} (s : PeerFrame α β)
    (different : s.focus.origin ≠ s.peer.origin) :
    (popFocus s).2.focus.origin ≠ (popFocus s).2.peer.origin := different

theorem replace_focus_distinct_origin {α β : Type} (s : PeerFrame α β) (i : Nat) (x : α)
    (different : s.focus.origin ≠ s.peer.origin) :
    (replaceFocus s i x).2.focus.origin ≠ (replaceFocus s i x).2.peer.origin := different

theorem replace_value_inside_state {α : Type} (s : Sequence α) (i : Nat) (x : α)
    (inside : i < s.initialized.length) :
    (replaceValue s i x).2 = { s with initialized := s.initialized.set i x } := by
  obtain ⟨old, h⟩ := (replace_value_some_iff_inside s i x).mpr inside
  rw [replace_value_some_exact _ _ _ _ ((replace_value_some_iff _ _ _ _).mp h)]

theorem replace_value_distinct_old {α : Type} (s : Sequence α) (i j : Nat) (x y : α)
    (different : j ≠ i) :
    (replaceValue (replaceValue s i x).2 j y).1 = (replaceValue s j y).1 := by
  rw [replace_value_old_exact, replace_value_old_exact]
  exact replace_value_other s i j x different

theorem replace_value_distinct_commute {α : Type} (s : Sequence α) (i j : Nat) (x y : α)
    (different : i ≠ j) (hi : i < s.initialized.length) (hj : j < s.initialized.length) :
    (replaceValue (replaceValue s i x).2 j y).2 =
    (replaceValue (replaceValue s j y).2 i x).2 := by
  have hj' : j < (replaceValue s i x).2.initialized.length := by
    rwa [(replace_value_geometry s i x).2]
  have hi' : i < (replaceValue s j y).2.initialized.length := by
    rwa [(replace_value_geometry s j y).2]
  rw [replace_value_inside_state _ _ _ hj', replace_value_inside_state _ _ _ hi',
      replace_value_inside_state _ _ _ hi, replace_value_inside_state _ _ _ hj]
  apply sequence_eq
  · exact List.set_comm x y different
  · rfl

theorem replace_pop_old_frame {α : Type} (s : Sequence α) (last x : α) (i : Nat)
    (present : (pop s).1 = some last) (inside : i < (pop s).2.initialized.length) :
    (replaceValue (pop s).2 i x).1 = (replaceValue s i x).1 := by
  rw [replace_value_old_exact, replace_value_old_exact]
  exact pop_remaining_read_frame s last present i inside

theorem replace_pop_commute {α : Type} (s : Sequence α) (last x : α) (i : Nat)
    (present : (pop s).1 = some last) (inside : i < (pop s).2.initialized.length) :
    pop (replaceValue s i x).2 = (some last, (replaceValue (pop s).2 i x).2) := by
  obtain ⟨prefixEq, cap⟩ := pop_some_frame s last present
  have ilen : i < s.initialized.length := by
    have len := pop_some_length s last present
    omega
  rw [replace_value_inside_state _ _ _ ilen,
      replace_value_inside_state _ _ _ inside]
  have h : s.initialized.set i x = (pop s).2.initialized.set i x ++ [last] := by
    rw [prefixEq]
    exact List.set_append_left i x inside
  change pop ⟨s.initialized.set i x, s.capacity⟩ =
    (some last, ⟨(pop s).2.initialized.set i x, (pop s).2.capacity⟩)
  -- Avoid rewriting the original capacity inside the abstract pop.
  rw [h, pop_snoc]
  congr 1
  apply sequence_eq
  · rfl
  · exact cap.symm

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
#print axioms sequence_eq
#print axioms pop_snoc
#print axioms pop_none_iff_empty
#print axioms pop_some_iff_snoc
#print axioms pop_some_iff_nonempty
#print axioms pop_capacity
#print axioms pop_some_length
#print axioms pop_last_exact
#print axioms pop_remaining_read_frame
#print axioms pop_removed_cell_absent
#print axioms push_after_pop
#print axioms replace_value_old_exact
#print axioms replace_value_none_iff
#print axioms replace_value_none_frame
#print axioms replace_value_some_iff
#print axioms replace_value_some_exact
#print axioms replace_value_some_iff_inside
#print axioms replace_value_geometry
#print axioms replace_value_valid
#print axioms replace_value_partial_corresponds
#print axioms replace_value_selected
#print axioms replace_value_other
#print axioms replace_value_twice_old_exact
#print axioms replace_value_restore
#print axioms pop_focus_frame
#print axioms replace_focus_frame
#print axioms pop_focus_none_exact
#print axioms replace_focus_none_exact
#print axioms pop_focus_distinct_origin
#print axioms replace_focus_distinct_origin
#print axioms replace_value_inside_state
#print axioms replace_value_distinct_old
#print axioms replace_value_distinct_commute
#print axioms replace_pop_old_frame
#print axioms replace_pop_commute

end GenericOwnedSequence
