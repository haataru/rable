import Lean

/-! Independent finite-array, half-open slice model. Captured intervals and
    pure updates model value observations, not Rust lifetimes or addresses. -/
namespace LexicalSliceModel

def Fixed (n : Nat) := Fin n → Int

structure Slice (n : Nat) where
  start : Nat
  len : Nat
  bounded : start + len ≤ n

def capture (n lo hi : Nat) (ordered : lo ≤ hi) (bounded : hi ≤ n) : Slice n :=
  ⟨lo, hi - lo, by omega⟩

theorem captured_length (n lo hi : Nat) (ordered : lo ≤ hi) (bounded : hi ≤ n) :
    (capture n lo hi ordered bounded).len = hi-lo := rfl

theorem captured_end (n lo hi : Nat) (ordered : lo ≤ hi) (bounded : hi ≤ n) :
    let s := capture n lo hi ordered bounded
    s.start + s.len = hi := by
  simp [capture]
  omega

theorem physical_bound {n : Nat} (s : Slice n) (i : Nat) (inside : i < s.len) :
    s.start+i < n := by
  have bounded := s.bounded
  omega

theorem checked_u64_addition {n : Nat} (s : Slice n) (i : Nat)
    (inside : i < s.len) (representable : n ≤ 18446744073709551615) :
    s.start+i ≤ 18446744073709551615 := by
  have bound := physical_bound s i inside
  omega

theorem outside_slice_inside_backing :
    ∃ (s : Slice 4) (i : Nat), i ≥ s.len ∧ s.start+i < 4 :=
  ⟨capture 4 1 3 (by decide) (by decide), 2, by decide⟩

def physical {n : Nat} (s : Slice n) (i : Fin s.len) : Fin n :=
  ⟨s.start+i.val, physical_bound s i.val i.isLt⟩

def read {n : Nat} (a : Fixed n) (s : Slice n) (i : Fin s.len) : Int :=
  a (physical s i)

def checkedRead {n : Nat} (a : Fixed n) (s : Slice n) (i : Nat) : Option Int :=
  if h : i < s.len then some (read a s ⟨i,h⟩) else none

theorem shared_read_relation {n : Nat} (a : Fixed n) (s : Slice n) (i : Fin s.len) :
    read a s i = a ⟨s.start+i.val, physical_bound s i.val i.isLt⟩ := rfl

theorem checked_read_valid {n : Nat} (a : Fixed n) (s : Slice n) (i : Nat) (h : i < s.len) :
    checkedRead a s i = some (read a s ⟨i,h⟩) := by
  simp [checkedRead,h]

theorem checked_read_invalid {n : Nat} (a : Fixed n) (s : Slice n) (i : Nat) (h : s.len ≤ i) :
    checkedRead a s i = none := by simp [checkedRead,Nat.not_lt_of_ge h]

theorem empty_slice (n endpoint : Nat) (bounded : endpoint ≤ n) :
    let s := capture n endpoint endpoint (Nat.le_refl _) bounded
    s.len = 0 := by simp [capture]

theorem empty_read_rejected (n endpoint : Nat) (bounded : endpoint ≤ n)
    (a : Fixed n) (i : Nat) :
    checkedRead a (capture n endpoint endpoint (Nat.le_refl _) bounded) i = none := by
  apply checked_read_invalid
  simp [capture]

structure SourceEndpoints where
  lo : Nat
  hi : Nat

def captureFrom (n : Nat) (e : SourceEndpoints)
    (ordered : e.lo ≤ e.hi) (bounded : e.hi ≤ n) : Slice n :=
  capture n e.lo e.hi ordered bounded

def changeEndpoints (_old : SourceEndpoints) (newLo newHi : Nat) : SourceEndpoints :=
  ⟨newLo,newHi⟩

theorem saved_offset_length (n : Nat) (original : SourceEndpoints)
    (ordered : original.lo ≤ original.hi) (bounded : original.hi ≤ n)
    (newLo newHi : Nat) :
    let saved := captureFrom n original ordered bounded
    let changed := changeEndpoints original newLo newHi
    saved.start = original.lo ∧ saved.len = original.hi - original.lo ∧
        changed.lo = newLo ∧ changed.hi = newHi := ⟨rfl,rfl,rfl,rfl⟩

def replaceAt {n : Nat} (a : Fixed n) (target : Fin n) (v : Int) : Fixed n :=
  fun i => if i = target then v else a i

def write {n : Nat} (a : Fixed n) (s : Slice n) (i : Fin s.len) (v : Int) : Fixed n :=
  replaceAt a (physical s i) v

theorem selected_write {n : Nat} (a : Fixed n) (s : Slice n) (i : Fin s.len) (v : Int) :
    read (write a s i v) s i = v := by
  simp [read,write,replaceAt]

theorem physical_injective {n : Nat} (s : Slice n) (i j : Fin s.len)
    (h : physical s i = physical s j) : i = j := by
  apply Fin.ext
  have hval := congrArg Fin.val h
  change s.start+i.val = s.start+j.val at hval
  omega

theorem unselected_slice_write {n : Nat} (a : Fixed n) (s : Slice n)
    (i j : Fin s.len) (v : Int) (different : j ≠ i) :
    read (write a s i v) s j = read a s j := by
  have neq : physical s j ≠ physical s i := fun h => different (physical_injective s j i h)
  simp [read,write,replaceAt,neq]

theorem outside_interval_write_unchanged {n : Nat} (a : Fixed n) (s : Slice n)
    (i : Fin s.len) (j : Fin n) (v : Int)
    (outside : j.val < s.start ∨ s.start+s.len ≤ j.val) :
    write a s i v j = a j := by
  have neq : j ≠ physical s i := by
    intro eq
    have vals := congrArg Fin.val eq
    change j.val = s.start+i.val at vals
    have bound := i.isLt
    omega
  simp [write,replaceAt,neq]

def readFixture : Fixed 4 :=
  fun i => match i.val with | 0 => 10 | 1 => 20 | 2 => 30 | _ => 40

theorem shared_snapshot_fixture :
    let s := captureFrom 4 ⟨1,3⟩ (by decide) (by decide)
    let changed := changeEndpoints ⟨1,3⟩ 0 4
    s.len = 2 ∧ changed.lo = 0 ∧ changed.hi = 4 ∧
      checkedRead readFixture s 0 = some 20 ∧
      checkedRead readFixture s 1 = some 30 ∧
      readFixture 0 + 20 + 30 = 60 := by decide

def writeFixture : Fixed 4 :=
  fun i => match i.val with | 0 => 3 | 1 => 5 | 2 => 7 | _ => 9

theorem exclusive_write_fixture :
    let s := capture 4 1 3 (by decide) (by decide)
    let a := write writeFixture s ⟨1,by decide⟩ 11
    a 0 = 3 ∧ a 1 = 5 ∧ a 2 = 11 ∧ a 3 = 9 ∧
      a 0 + a 1 + a 2 + a 3 = 28 := by decide

theorem out_of_slice_fixture :
    checkedRead readFixture (capture 4 1 3 (by decide) (by decide)) 2 = none := by decide

theorem invalid_interval_fixture :
    ¬ ((3 : Nat) ≤ 2 ∧ (2 : Nat) ≤ 4) := by decide

#print axioms captured_length
#print axioms captured_end
#print axioms physical_bound
#print axioms checked_u64_addition
#print axioms outside_slice_inside_backing
#print axioms shared_read_relation
#print axioms checked_read_valid
#print axioms checked_read_invalid
#print axioms empty_slice
#print axioms empty_read_rejected
#print axioms saved_offset_length
#print axioms selected_write
#print axioms physical_injective
#print axioms unselected_slice_write
#print axioms outside_interval_write_unchanged
#print axioms shared_snapshot_fixture
#print axioms exclusive_write_fixture
#print axioms out_of_slice_fixture
#print axioms invalid_interval_fixture

end LexicalSliceModel
