import Lean

/-! Independent denotation for read-only finite slice parameters. A logical
    pointer is an owner-relative cell offset, not a native address. No proof
    of the compiler, lifetime analysis, ABI encoder, or hardware is asserted. -/
namespace SharedSliceModel

def maxLen : Nat := 64
def Fixed (n : Nat) := Fin n → Int

structure View (n : Nat) where
  start : Nat
  len : Nat
  extent : start + len ≤ n
  capped : len ≤ maxLen

def capture (n lo hi : Nat) (ordered : lo ≤ hi) (bounded : hi ≤ n)
    (capped : hi - lo ≤ maxLen) : View n :=
  ⟨lo, hi - lo, by omega, capped⟩

theorem captured_extent (n lo hi : Nat) (ordered : lo ≤ hi) (bounded : hi ≤ n)
    (capped : hi - lo ≤ maxLen) :
    let s := capture n lo hi ordered bounded capped
    s.start + s.len = hi := by
  simp [capture]
  omega

theorem relative_implies_physical {n : Nat} (s : View n) (i : Nat)
    (inside : i < s.len) : s.start + i < n := by
  have extent := s.extent
  omega

theorem cap_preserved {n : Nat} (s : View n) : s.len ≤ 64 := s.capped

theorem byte_offset_bound {n : Nat} (s : View n) (i : Nat) (inside : i < s.len)
    (ownerCap : n ≤ 256) : 8 * (s.start + i) + 7 < 2048 := by
  have p := relative_implies_physical s i inside
  omega

theorem byte_offset_composition {n : Nat} (s : View n) (i : Nat) :
    8 * (s.start + i) = 8 * s.start + 8 * i := by omega

def read {n : Nat} (a : Fixed n) (s : View n) (i : Fin s.len) : Int :=
  a ⟨s.start + i.val, relative_implies_physical s i.val i.isLt⟩

def checkedRead {n : Nat} (a : Fixed n) (s : View n) (i : Nat) : Option Int :=
  if h : i < s.len then some (read a s ⟨i,h⟩) else none

theorem read_valid {n : Nat} (a : Fixed n) (s : View n) (i : Nat)
    (h : i < s.len) :
    checkedRead a s i = some (a ⟨s.start+i,relative_implies_physical s i h⟩) := by
  simp [checkedRead,read,h]

theorem read_outside_relative {n : Nat} (a : Fixed n) (s : View n) (i : Nat)
    (h : s.len ≤ i) : checkedRead a s i = none := by
  simp [checkedRead,Nat.not_lt_of_ge h]

def words {n : Nat} (s : View n) : Nat × Nat := (s.start, s.len)

theorem exact_pointer_length {n : Nat} (s : View n) :
    (words s).1 = s.start ∧ (words s).2 = s.len := ⟨rfl,rfl⟩

def forward {n : Nat} (s : View n) : View n := s

theorem forwarding_exact {n : Nat} (s : View n) :
    words (forward s) = words s := rfl

theorem forwarding_read_exact {n : Nat} (a : Fixed n) (s : View n) (i : Nat) :
    checkedRead a (forward s) i = checkedRead a s i := rfl

def observe {n : Nat} (a : Fixed n) (s : View n) (i : Nat) : Option Int × Fixed n :=
  (checkedRead a s i, a)

theorem shared_read_frame {n : Nat} (a : Fixed n) (s : View n) (i : Nat) :
    (observe a s i).2 = a := rfl

theorem disjoint_view_coordinates {n : Nat} (s t : View n)
    (disjoint : s.start+s.len ≤ t.start) (i : Fin s.len) (j : Fin t.len) :
    s.start+i.val < t.start+j.val := by
  have inside := i.isLt
  omega

theorem same_owner_alias_read {n : Nat} (a : Fixed n) (s : View n) (i : Nat) :
    (checkedRead a s i, checkedRead a (forward s) i) =
    (checkedRead a s i, checkedRead a s i) := rfl

theorem empty_read_rejected {n : Nat} (a : Fixed n) (endpoint i : Nat)
    (bounded : endpoint ≤ n) :
    checkedRead a (capture n endpoint endpoint (Nat.le_refl _) bounded (by simp [maxLen])) i =
    none := by
  apply read_outside_relative
  simp [capture]

def exampleOwner : Fixed 4 := fun i =>
  match i.val with | 0 => 10 | 1 => 20 | 2 => 30 | _ => 40

def exampleView : View 4 := capture 4 1 3 (by decide) (by decide) (by decide)

theorem relative_not_backing_fixture :
    exampleView.start + 2 < 4 ∧ checkedRead exampleOwner exampleView 2 = none := by decide

theorem dynamic_extent_fixture :
    checkedRead exampleOwner exampleView 0 = some 20 ∧
    checkedRead exampleOwner exampleView 1 = some 30 ∧
    (words exampleView).2 = 2 := by decide

theorem alias_fixture :
    checkedRead exampleOwner (forward exampleView) 1 = some 30 ∧
    checkedRead exampleOwner exampleView 1 = some 30 := by decide

def largeOwner : Fixed 65 := fun i => Int.ofNat (i.val+1)

theorem large_owner_small_view :
    let s := capture 65 63 65 (by decide) (by decide) (by decide)
    checkedRead largeOwner s 1 = some 65 := by decide

theorem maximum_view_admitted :
    let s := capture 65 1 65 (by decide) (by decide) (by decide)
    s.len = 64 ∧ checkedRead largeOwner s 63 = some 65 := by decide

theorem oversized_view_rejected : ¬ ∃ s : View 65, s.len = 65 := by
  intro h
  obtain ⟨s, size⟩ := h
  have cap := cap_preserved s
  omega

#print axioms captured_extent
#print axioms relative_implies_physical
#print axioms cap_preserved
#print axioms byte_offset_bound
#print axioms byte_offset_composition
#print axioms read_valid
#print axioms read_outside_relative
#print axioms exact_pointer_length
#print axioms forwarding_exact
#print axioms forwarding_read_exact
#print axioms shared_read_frame
#print axioms disjoint_view_coordinates
#print axioms same_owner_alias_read
#print axioms empty_read_rejected
#print axioms relative_not_backing_fixture
#print axioms dynamic_extent_fixture
#print axioms alias_fixture
#print axioms large_owner_small_view
#print axioms maximum_view_admitted
#print axioms oversized_view_rejected

end SharedSliceModel
