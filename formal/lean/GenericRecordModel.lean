import Lean

/-! Independent parametric product model. Rable instantiates only its concrete
scalar types in this milestone; these Lean statements quantify over types. -/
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
