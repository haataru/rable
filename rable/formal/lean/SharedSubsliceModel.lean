import Lean

/-! Independent pure model of shared subslice composition. A view is an
    immutable bounded interval of one mathematical initialized sequence.
    Coordinates are natural cell offsets, not native pointers. This proves
    properties of the model, not the Rable parser, borrow checker, verifier,
    compiler, runtime, or hardware. -/
namespace SharedSubsliceModel

def cap : Nat := 64
def Cells (α : Type) (n : Nat) := Fin n → α

structure View (n : Nat) where
  start : Nat
  len : Nat
  extent : start + len ≤ n
  capped : len ≤ cap

/-- Overflow-free relative range test: compare start before subtracting. -/
def validExtent (length start count : Nat) : Prop :=
  start ≤ length ∧ count ≤ length - start

theorem relative_extent_iff (length start count : Nat) :
    validExtent length start count ↔ start + count ≤ length := by
  unfold validExtent
  omega

theorem endpoint_normalization (length lo hi : Nat) (ordered : lo ≤ hi) :
    hi ≤ length ↔ validExtent length lo (hi-lo) := by
  rw [relative_extent_iff]
  omega

theorem endpoint_roundtrip (lo hi : Nat) (ordered : lo ≤ hi) :
    lo + (hi-lo) = hi := by omega

def child {n : Nat} (p : View n) (lo k : Nat) (inside : lo+k ≤ p.len) : View n :=
  ⟨p.start+lo,k,by have h := p.extent; omega,by have h := p.capped; omega⟩

def checkedChild {n : Nat} (p : View n) (lo k : Nat) : Option (View n) :=
  if h : lo ≤ p.len ∧ k ≤ p.len-lo
  then some (child p lo k (by omega))
  else none

def checkedRange {n : Nat} (p : View n) (lo hi : Nat) : Option (View n) :=
  if lo ≤ hi ∧ hi ≤ p.len then checkedChild p lo (hi-lo) else none

theorem checked_child_success {n : Nat} (p : View n) (lo k : Nat)
    (h : lo+k ≤ p.len) : checkedChild p lo k = some (child p lo k h) := by
  have valid : lo ≤ p.len ∧ k ≤ p.len-lo := by omega
  simp [checkedChild,valid]

theorem checked_child_failure {n : Nat} (p : View n) (lo k : Nat)
    (h : p.len < lo+k) : checkedChild p lo k = none := by
  have invalid : ¬ (lo ≤ p.len ∧ k ≤ p.len-lo) := by omega
  simp [checkedChild,invalid]

theorem checked_child_some_iff {n : Nat} (p : View n) (lo k : Nat) :
    (∃ q, checkedChild p lo k = some q) ↔ lo+k ≤ p.len := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := h
    by_cases good : lo+k ≤ p.len
    · exact good
    · have past : p.len < lo+k := by omega
      rw [checked_child_failure p lo k past] at hq
      contradiction
  · intro h
    exact ⟨child p lo k h, checked_child_success p lo k h⟩

theorem checked_range_success {n : Nat} (p : View n) (lo hi : Nat)
    (ordered : lo ≤ hi) (bounded : hi ≤ p.len) :
    checkedRange p lo hi = some (child p lo (hi-lo) (by omega)) := by
  have good : lo ≤ hi ∧ hi ≤ p.len := ⟨ordered,bounded⟩
  simp [checkedRange,good,checked_child_success p lo (hi-lo) (by omega)]

theorem checked_range_reversed {n : Nat} (p : View n) (lo hi : Nat)
    (reversed : hi < lo) : checkedRange p lo hi = none := by
  have bad : ¬ (lo ≤ hi ∧ hi ≤ p.len) := by omega
  simp [checkedRange,bad]

theorem checked_range_outside_parent {n : Nat} (p : View n) (lo hi : Nat)
    (outside : p.len < hi) : checkedRange p lo hi = none := by
  have bad : ¬ (lo ≤ hi ∧ hi ≤ p.len) := by omega
  simp [checkedRange,bad]

theorem checked_range_extent_agrees {n : Nat} (p : View n) (lo hi : Nat)
    (ordered : lo ≤ hi) : checkedRange p lo hi = checkedChild p lo (hi-lo) := by
  by_cases bounded : hi ≤ p.len
  · simp [checkedRange,ordered,bounded]
  · have tooFar : p.len < lo+(hi-lo) := by omega
    simp [checkedRange,bounded,checked_child_failure p lo (hi-lo) tooFar]

theorem child_exact_coordinates {n : Nat} (p : View n) (lo k : Nat)
    (h : lo+k ≤ p.len) :
    (child p lo k h).start = p.start+lo ∧ (child p lo k h).len=k := ⟨rfl,rfl⟩

theorem child_contained {n : Nat} (p : View n) (lo k : Nat)
    (h : lo+k ≤ p.len) :
    let q := child p lo k h
    p.start ≤ q.start ∧ q.start+q.len ≤ p.start+p.len := by
  simp [child]
  omega

theorem child_cap {n : Nat} (p : View n) (lo k : Nat) (h : lo+k ≤ p.len) :
    (child p lo k h).len ≤ 64 := (child p lo k h).capped

theorem full_child {n : Nat} (p : View n) :
    child p 0 p.len (by omega) = p := by
  cases p
  simp [child]

theorem empty_endpoint_child {n : Nat} (p : View n) (e : Nat) (h : e ≤ p.len) :
    let q := child p e 0 (by omega)
    q.start=p.start+e ∧ q.len=0 := ⟨rfl,rfl⟩

theorem empty_parent_only_empty {n : Nat} (p : View n) (lo k : Nat)
    (z : p.len=0) (h : lo+k ≤ p.len) : lo=0 ∧ k=0 := by omega

theorem nested_child {n : Nat} (p : View n) (lo k a b : Nat)
    (outer : lo+k ≤ p.len) (inner : a+b ≤ k) :
    child (child p lo k outer) a b (by simpa [child] using inner) =
      child p (lo+a) b (by omega) := by
  simp [child,Nat.add_assoc]

theorem child_index_within_parent {n : Nat} (p : View n) (lo k i : Nat)
    (h : lo+k ≤ p.len) (j : i < k) : lo+i < p.len := by omega

theorem relative_implies_backing {n : Nat} (s : View n) (i : Nat)
    (h : i < s.len) : s.start+i < n := by
  have extent := s.extent
  omega

def read {α : Type} {n : Nat} (xs : Cells α n) (s : View n) (i : Fin s.len) : α :=
  xs ⟨s.start+i.val,relative_implies_backing s i.val i.isLt⟩

def checkedRead {α : Type} {n : Nat} (xs : Cells α n) (s : View n) (i : Nat) :
    Option α :=
  if h : i < s.len then some (read xs s ⟨i,h⟩) else none

theorem child_read_agrees {α : Type} {n : Nat} (xs : Cells α n) (p : View n)
    (lo k i : Nat) (h : lo+k ≤ p.len) (active : i < k) :
    checkedRead xs (child p lo k h) i = checkedRead xs p (lo+i) := by
  have parentActive := child_index_within_parent p lo k i h active
  simp [checkedRead,read,child,active,parentActive,Nat.add_assoc]

theorem nested_read_agrees {α : Type} {n : Nat} (xs : Cells α n) (p : View n)
    (lo k a b i : Nat) (outer : lo+k ≤ p.len) (inner : a+b ≤ k) :
    checkedRead xs (child (child p lo k outer) a b (by simpa [child] using inner)) i =
      checkedRead xs (child p (lo+a) b (by omega)) i := by
  rw [nested_child p lo k a b outer inner]

theorem outside_child_rejected {α : Type} {n : Nat} (xs : Cells α n) (p : View n)
    (lo k i : Nat) (h : lo+k ≤ p.len) (past : k ≤ i) :
    checkedRead xs (child p lo k h) i = none := by
  simp [checkedRead,child,Nat.not_lt_of_ge past]

theorem empty_child_no_read {α : Type} {n : Nat} (xs : Cells α n) (p : View n)
    (e i : Nat) (h : e ≤ p.len) : checkedRead xs (child p e 0 (by omega)) i=none := by
  exact outside_child_rejected xs p e 0 i (by omega) (Nat.zero_le _)

theorem backing_bound_not_child_permission {α : Type} {n : Nat}
    (xs : Cells α n) (p : View n) (lo k i : Nat) (h : lo+k ≤ p.len)
    (physical : p.start+lo+i<n) (past : k≤i) :
    p.start+lo+i<n ∧ checkedRead xs (child p lo k h) i=none :=
  ⟨physical,outside_child_rejected xs p lo k i h past⟩

theorem same_parent_overlap_agrees {α : Type} {n : Nat} (xs : Cells α n)
    (p : View n) (lo k a b i j : Nat) (h₁ : lo+k≤p.len) (h₂ : a+b≤p.len)
    (iActive : i<k) (jActive : j<b) (sameCoordinate : lo+i=a+j) :
    checkedRead xs (child p lo k h₁) i = checkedRead xs (child p a b h₂) j := by
  rw [child_read_agrees xs p lo k i h₁ iActive,child_read_agrees xs p a b j h₂ jActive,sameCoordinate]

theorem relative_natural_byte_offset {n : Nat} (p : View n) (lo k : Nat)
    (h : lo+k ≤ p.len) : 8*lo ≤ 512 := by
  have capped := p.capped
  unfold cap at capped
  omega

theorem active_parent_byte_bound {n : Nat} (p : View n) (lo k i : Nat)
    (h : lo+k ≤ p.len) (active : i < k) : 8*(lo+i)+7 < 8*p.len := by omega

theorem absolute_active_byte_bound {n : Nat} (p : View n) (lo k i : Nat)
    (h : lo+k ≤ p.len) (active : i < k) (ownerCap : n ≤ 256) :
    8*(p.start+lo+i)+7 < 2048 := by
  have extent := p.extent
  omega

/-- An abstract call result with the original immutable backing, parent
    descriptor and unrelated peer returned unchanged on all outcomes. -/
structure Frame (α β : Type) (n m : Nat) where
  backing : Cells α n
  parent : View n
  peer : Cells β m

def observeChild {α β : Type} {n m : Nat} (f : Frame α β n m)
    (lo k i : Nat) : Option α × Frame α β n m :=
  ((checkedChild f.parent lo k).bind (fun q => checkedRead f.backing q i),f)

theorem no_writeback {α β : Type} {n m : Nat} (f : Frame α β n m)
    (lo k i : Nat) : (observeChild f lo k i).2=f := rfl

theorem call_parent_and_peers_framed {α β : Type} {n m : Nat} (f : Frame α β n m)
    (lo k i : Nat) :
    let rest := (observeChild f lo k i).2
    rest.parent=f.parent ∧ rest.backing=f.backing ∧ rest.peer=f.peer := ⟨rfl,rfl,rfl⟩

theorem successful_call_observation {α β : Type} {n m : Nat} (f : Frame α β n m)
    (lo k i : Nat) (h : lo+k≤f.parent.len) (active : i<k) :
    observeChild f lo k i=(checkedRead f.backing f.parent (lo+i),f) := by
  simp [observeChild,checked_child_success f.parent lo k h,
    child_read_agrees f.backing f.parent lo k i h active]

theorem rejected_call_preserves_frame {α β : Type} {n m : Nat} (f : Frame α β n m)
    (lo k i : Nat) (outside : f.parent.len<lo+k) :
    observeChild f lo k i=(none,f) := by
  simp [observeChild,checked_child_failure f.parent lo k outside]

def exampleCells : Cells Nat 5 := fun i => 10+i.val
def exampleParent : View 5 := ⟨1,2,by decide,by decide⟩

theorem physical_not_parent_fixture :
    exampleParent.start+3<=5 ∧ checkedRange exampleParent 0 3=none := by
  constructor
  · decide
  · exact checked_range_outside_parent exampleParent 0 3 (by decide)

theorem nonzero_parent_nested_fixture :
    let p : View 5 := ⟨1,3,by decide,by decide⟩
    let q := child (child p 1 2 (by decide)) 1 1 (by decide)
    q.start=3 ∧ q.len=1 ∧ checkedRead exampleCells q 0=some 13 := by decide

theorem empty_one_past_fixture :
    let p : View 5 := ⟨1,4,by decide,by decide⟩
    let q := child p 4 0 (by decide)
    q.start=5 ∧ q.len=0 ∧ checkedRead exampleCells q 0=none := by decide

theorem maximum_child_fixture :
    let p : View 65 := ⟨1,64,by decide,by decide⟩
    let q := child p 0 64 (by decide)
    q.start=1 ∧ q.len=64 := by decide

#print axioms relative_extent_iff
#print axioms endpoint_normalization
#print axioms endpoint_roundtrip
#print axioms checked_child_success
#print axioms checked_child_failure
#print axioms checked_child_some_iff
#print axioms checked_range_success
#print axioms checked_range_reversed
#print axioms checked_range_outside_parent
#print axioms checked_range_extent_agrees
#print axioms child_exact_coordinates
#print axioms child_contained
#print axioms child_cap
#print axioms full_child
#print axioms empty_endpoint_child
#print axioms empty_parent_only_empty
#print axioms nested_child
#print axioms child_index_within_parent
#print axioms relative_implies_backing
#print axioms child_read_agrees
#print axioms nested_read_agrees
#print axioms outside_child_rejected
#print axioms empty_child_no_read
#print axioms backing_bound_not_child_permission
#print axioms same_parent_overlap_agrees
#print axioms relative_natural_byte_offset
#print axioms active_parent_byte_bound
#print axioms absolute_active_byte_bound
#print axioms no_writeback
#print axioms call_parent_and_peers_framed
#print axioms successful_call_observation
#print axioms rejected_call_preserves_frame
#print axioms physical_not_parent_fixture
#print axioms nonzero_parent_nested_fixture
#print axioms empty_one_past_fixture
#print axioms maximum_child_fixture

end SharedSubsliceModel
