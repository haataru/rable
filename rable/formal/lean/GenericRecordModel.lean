import Lean

/-! Independent parametric product model. Rable instantiates bounded concrete
owned types; these Lean statements quantify over mathematical types. -/
namespace RableGenericModel

structure Box (A : Type) where
  value : A

structure Pair (A B : Type) where
  left : A
  right : B

def box {A : Type} (a : A) : Box A := ⟨a⟩
def swap {A B : Type} (p : Pair A B) : Pair B A := ⟨p.right, p.left⟩
def replaceLeft {A B : Type} (p : Pair A B) (a : A) : Pair A B := ⟨a, p.right⟩

theorem box_projection {A : Type} (a : A) : (box a).value = a := rfl

theorem swap_left {A B : Type} (p : Pair A B) : (swap p).left = p.right := rfl

theorem swap_right {A B : Type} (p : Pair A B) : (swap p).right = p.left := rfl

theorem swap_twice {A B : Type} (p : Pair A B) : swap (swap p) = p := by cases p; rfl

theorem replace_left {A B : Type} (p : Pair A B) (a : A) : (replaceLeft p a).left = a := rfl

theorem replace_right {A B : Type} (p : Pair A B) (a : A) : (replaceLeft p a).right = p.right := rfl

theorem copy_independent {A B : Type} (p : Pair A B) (a : A) :
  let q := replaceLeft p a
  q.left = a ∧ q.right = p.right := by simp [replaceLeft]

theorem concrete_heterogeneous :
  let p : Pair Int Bool := ⟨-7, true⟩
  let q := swap p
  q.left = true ∧ q.right = -7 := by decide

theorem boxed_value_witness : ∃ b : Box Int, b.value = 7 ∧ b.value ≠ 0 := by
  exact ⟨box 7, by decide, by decide⟩

-- Composition of two concrete owned product layers preserves the carrier.
theorem nested_box_projection {A : Type} (a : A) :
    (box (box a)).value.value = a := rfl

-- A finite aggregate argument remains a copied value under a product update.
theorem nested_array_copy {A B : Type} (a : Fin 2 -> A) (flag : B) (updated : B)
    (i : Fin 2) :
    (replaceLeft (Pair.mk flag (box a)) updated).right.value i = a i := rfl

theorem concrete_owned_fixture :
    let a : Fin 2 -> Int := fun i => if i = 0 then 17 else 25
    (box a).value 0 + (box a).value 1 = 42 := by decide

end RableGenericModel
#print axioms RableGenericModel.box_projection
#print axioms RableGenericModel.swap_left
#print axioms RableGenericModel.swap_right
#print axioms RableGenericModel.swap_twice
#print axioms RableGenericModel.replace_left
#print axioms RableGenericModel.replace_right
#print axioms RableGenericModel.copy_independent
#print axioms RableGenericModel.concrete_heterogeneous
#print axioms RableGenericModel.boxed_value_witness

#print axioms RableGenericModel.nested_box_projection
#print axioms RableGenericModel.nested_array_copy
#print axioms RableGenericModel.concrete_owned_fixture
