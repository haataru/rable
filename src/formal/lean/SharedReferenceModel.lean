import Lean

/-! Independent denotation for pure, read-only fixed-array references.
    No addresses, mutable references, lexical lifetime checker or ABI is modeled. -/
namespace SharedReferenceModel

def Fixed (n : Nat) := Fin n → Int

structure Shared (n : Nat) where
  contents : Fixed n

def share {n : Nat} (a : Fixed n) : Shared n := ⟨a⟩

def forward {n : Nat} (r : Shared n) : Shared n := r

def dereference {n : Nat} (r : Shared n) : Fixed n := r.contents

def read {n : Nat} (r : Shared n) (i : Fin n) : Int := dereference r i

def checkedRead {n : Nat} (r : Shared n) (i : Nat) : Option Int :=
  if h : i < n then some (read r ⟨i,h⟩) else none

theorem share_referent {n : Nat} (a : Fixed n) :
    dereference (share a) = a := rfl

theorem share_read_exact {n : Nat} (a : Fixed n) (i : Fin n) :
    read (share a) i = a i := rfl

theorem checked_read_valid {n : Nat} (r : Shared n) (i : Nat) (h : i < n) :
    checkedRead r i = some (read r ⟨i,h⟩) := by simp [checkedRead,h]

theorem checked_read_invalid {n : Nat} (r : Shared n) (i : Nat) (h : n ≤ i) :
    checkedRead r i = none := by simp [checkedRead,Nat.not_lt_of_ge h]

theorem forwarded_referent {n : Nat} (r : Shared n) :
    dereference (forward r) = dereference r := rfl

theorem forwarded_read {n : Nat} (r : Shared n) (i : Fin n) :
    read (forward r) i = read r i := rfl

def readPair {n : Nat} (a b : Shared n) (i j : Fin n) : Int :=
  read a i + read b j

theorem shared_alias_pair {n : Nat} (a : Fixed n) (i j : Fin n) :
    readPair (share a) (share a) i j = a i + a j := rfl

-- Read-only invocation returns the original mathematical referent along with
-- the observation. This is the denotation of a pure shared reference call,
-- not a proof that a native pointer remains valid or an alias checker is sound.
def observe {n : Nat} (r : Shared n) (i : Nat) : Option Int × Fixed n :=
  (checkedRead r i, dereference r)

theorem read_preserves_referent {n : Nat} (r : Shared n) (i : Nat) :
    (observe r i).2 = dereference r := rfl

theorem read_preserves_owner {n : Nat} (a : Fixed n) (i : Nat) :
    (observe (share a) i).2 = a := rfl

theorem copy_of_referent {n : Nat} (r : Shared n) (i : Fin n) :
    dereference r i = read (forward r) i := rfl

def declaredLength {n : Nat} (_ : Shared n) : Nat := n

theorem exact_shape_denotation (n : Nat) (a : Fixed n) :
    declaredLength (share a) = n := rfl

theorem incompatible_fixture_shape : ¬ ((3 : Nat) = 4) := by decide

def directFixture : Fixed 4 := fun i =>
  match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 4

theorem direct_fixture : checkedRead (share directFixture) 2 = some 3 := by decide

def aliasFixture : Fixed 4 := fun i =>
  match i.val with | 0 => 2 | 1 => 3 | 2 => 5 | _ => 7

theorem alias_forward_fixture :
    readPair (forward (share aliasFixture)) (forward (share aliasFixture)) 1 3
      + aliasFixture 1 = 13 := rfl

def largeFixture : Fixed 20 := fun i => Int.ofNat (i.val+1)

theorem large_fixture :
    declaredLength (share largeFixture) = 20 ∧
    checkedRead (share largeFixture) 19 = some 20 := by decide

theorem out_of_bound_fixture : checkedRead (share directFixture) 4 = none := by decide

#print axioms share_referent
#print axioms share_read_exact
#print axioms checked_read_valid
#print axioms checked_read_invalid
#print axioms forwarded_referent
#print axioms forwarded_read
#print axioms shared_alias_pair
#print axioms read_preserves_referent
#print axioms read_preserves_owner
#print axioms copy_of_referent
#print axioms exact_shape_denotation
#print axioms incompatible_fixture_shape
#print axioms direct_fixture
#print axioms alias_forward_fixture
#print axioms large_fixture
#print axioms out_of_bound_fixture

end SharedReferenceModel
