import Lean

/-! Independently phrased mathematical model of finite aggregate return values.
    No machine pointers or compiler implementation are modeled. -/
namespace ReturnedAggregateModel

def Fixed (n : Nat) := Fin n → Int

def copyFixed {n : Nat} (a : Fixed n) : Fixed n := fun i => a i

def replaceAt {n : Nat} (a : Fixed n) (i : Fin n) (value : Int) : Fixed n :=
  fun j => if j = i then value else a j

theorem copyFixed_projection {n : Nat} (a : Fixed n) (i : Fin n) :
    copyFixed a i = a i := rfl

theorem copyFixed_identity {n : Nat} (a : Fixed n) : copyFixed a = a := rfl

theorem replace_copy_selected {n : Nat} (a : Fixed n) (i : Fin n) (v : Int) :
    replaceAt (copyFixed a) i v i = v := by simp [replaceAt,copyFixed]

theorem replace_copy_unselected {n : Nat} (a : Fixed n) (i j : Fin n) (v : Int)
    (h : j ≠ i) : replaceAt (copyFixed a) i v j = a j := by simp [replaceAt,copyFixed,h]

theorem returned_copy_independence {n : Nat} (a : Fixed n) (i : Fin n) (v : Int) :
    let returned := copyFixed a
    let modified := replaceAt returned i v
    modified i = v ∧
      (∀ j, j ≠ i → modified j = a j) ∧ returned i = a i := by
  dsimp only
  exact ⟨replace_copy_selected a i v,
    fun j hj => replace_copy_unselected a i j v hj, rfl⟩

def emptyFixed : Fixed 0 := fun i => Fin.elim0 i

theorem empty_copy : copyFixed emptyFixed = emptyFixed := rfl

theorem empty_fixed_unique (a : Fixed 0) : a = emptyFixed := by
  funext i
  exact Fin.elim0 i

-- A result is modeled as a total function over indices which already carry
-- their range proofs. A separate theorem restricts mathematical input range.
def pairArray (x : Int) : Fixed 2 :=
  fun i => if i.val = 0 then x else x + 1

theorem pair_array_posts (x : Int) :
    pairArray x 0 = x ∧ pairArray x 1 = x + 1 := by
  constructor <;> rfl

def signed64 (x : Int) : Prop :=
  -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807

instance (x : Int) : Decidable (signed64 x) := by
  unfold signed64
  infer_instance

def makePair (x : Int) : Option (Fixed 2) :=
  if signed64 x ∧ signed64 (x + 1) then some (pairArray x) else none

def Verified {A B : Type} (pre : A → Prop) (post : A → B → Prop)
    (body : A → Option B) : Prop :=
  ∀ input, pre input → ∃ result, body input = some result ∧ post input result

theorem make_pair_verified :
    Verified (fun x : Int => 0 ≤ x ∧ x < 100)
      (fun x r => r 0 = x ∧ r 1 = x + 1)
      makePair := by
  intro x hx
  have h : signed64 x ∧ signed64 (x+1) := by
    unfold signed64
    omega
  exact ⟨pairArray x, by simp [makePair,h], pair_array_posts x⟩

theorem direct_index_fixture : (makePair 4).map (fun r => r 1) = some 5 := by decide

def pairCopySource : Fixed 2 := fun i => if i.val = 0 then 3 else 4

theorem copy_fixture :
    let copied := copyFixed pairCopySource
    let modified := replaceAt copied 0 7
    pairCopySource 0 + modified 0 + copied 1 = 14 := by decide

-- A visibly nominal product with a heterogeneous Bool field. This proof
-- works on the mathematical product's fields, not its flattened ABI layout.
structure PairValue where
  x : Int
  ok : Bool
  deriving DecidableEq

def makeRecord (x : Int) : PairValue :=
  ⟨x, true⟩

def copyRecord (p : PairValue) : PairValue :=
  ⟨p.x, p.ok⟩

def recomposeRecord (p : PairValue) : PairValue :=
  ⟨p.x + 1,p.ok⟩

theorem record_make_posts (x : Int) :
    (makeRecord x).x = x ∧ (makeRecord x).ok = true := ⟨rfl,rfl⟩

theorem record_copy_identity (p : PairValue) : copyRecord p = p := by
  cases p
  rfl

theorem record_recompose_posts (p : PairValue) :
    (recomposeRecord p).x = p.x + 1 ∧ (recomposeRecord p).ok = p.ok := ⟨rfl,rfl⟩

theorem record_recompose_bounds (p : PairValue)
    (h : 0 ≤ p.x ∧ p.x < 99) : signed64 (recomposeRecord p).x := by
  unfold signed64 recomposeRecord
  simp only
  omega

theorem record_return_composition (x : Int) :
    (recomposeRecord (makeRecord x)).x = x + 1 ∧
      (recomposeRecord (makeRecord x)).ok = true := ⟨rfl,rfl⟩

theorem record_copy_fixture :
    let a := makeRecord 5
    let b := recomposeRecord a
    let c := copyRecord b
    a.x + b.x + c.x = 17 ∧ b.ok = true := ⟨rfl,rfl⟩

theorem direct_record_fixture : (recomposeRecord (makeRecord 5)).x = 6 := rfl

-- Eight scalar arguments plus one hidden result pointer cross the first six
-- System V argument registers in the actual native fixture. Lean proves the
-- product of the eight mathematical fields, not the ABI or stack accesses.
def collect8 (a b c d e f g h : Int) : Fixed 8 :=
  fun i => match i.val with
    | 0 => a | 1 => b | 2 => c | 3 => d
    | 4 => e | 5 => f | 6 => g | _ => h

theorem collect8_posts (a b c d e f g h : Int) :
    let out := collect8 a b c d e f g h
    out 0 = a ∧ out 1 = b ∧ out 2 = c ∧ out 3 = d ∧
      out 4 = e ∧ out 5 = f ∧ out 6 = g ∧ out 7 = h := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem collect8_independent_results :
    let first := collect8 1 2 3 4 5 6 7 8
    let second := collect8 10 20 30 40 50 60 70 80
    first 7 + second 6 = 78 := rfl

theorem invalid_array_post :
    ∃ x : Int, x = 1 ∧
      makePair x = some (pairArray x) ∧ (pairArray x) 1 ≠ x := by
  refine ⟨1, rfl, ?_, ?_⟩
  · have h : signed64 1 ∧ signed64 (1+1) := by decide
    unfold makePair
    rw [if_pos h]
  · decide

theorem invalid_record_post :
    ∃ p : PairValue, p = makeRecord 2 ∧ p.x ≠ 1 :=
  ⟨makeRecord 2, by decide⟩

#print axioms copyFixed_projection
#print axioms copyFixed_identity
#print axioms replace_copy_selected
#print axioms replace_copy_unselected
#print axioms returned_copy_independence
#print axioms empty_copy
#print axioms empty_fixed_unique
#print axioms pair_array_posts
#print axioms make_pair_verified
#print axioms direct_index_fixture
#print axioms copy_fixture
#print axioms record_make_posts
#print axioms record_copy_identity
#print axioms record_recompose_posts
#print axioms record_recompose_bounds
#print axioms record_return_composition
#print axioms record_copy_fixture
#print axioms direct_record_fixture
#print axioms collect8_posts
#print axioms collect8_independent_results
#print axioms invalid_array_post
#print axioms invalid_record_post

end ReturnedAggregateModel
