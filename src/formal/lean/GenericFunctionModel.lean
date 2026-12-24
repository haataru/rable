import Lean

/-! Independent parametric functions and a small scalar type-substitution
    model. No Rable AST, MIR, mangling or compiler is imported. -/
namespace GenericFunctionModel

def identity {A : Type} (x : A) : A := x

theorem identity_contract {A : Type} (x : A) : identity x = x := rfl

def identityTwice {A : Type} (x : A) : A := identity (identity x)

theorem identity_twice_contract {A : Type} (x : A) : identityTwice x = x := rfl

def compose {A B C : Type} (f : A → B) (g : B → C) (x : A) : C := g (f x)

theorem composition_contract {A B C : Type} (f : A → B) (g : B → C) (x : A) :
    compose f g x = g (f x) := rfl

structure BoxValue (A : Type) where
  value : A

def makeBox {A : Type} (x : A) : BoxValue A := ⟨identity x⟩

theorem box_result_contract {A : Type} (x : A) : (makeBox x).value = x := rfl

structure PairValue (A B : Type) where
  left : A
  right : B

def makePair {A B : Type} (a : A) (b : B) : PairValue A B := ⟨a,b⟩

def swapPair {A B : Type} (p : PairValue A B) : PairValue B A :=
  makePair p.right p.left

theorem swap_result_contract {A B : Type} (p : PairValue A B) :
    (swapPair p).left = p.right ∧ (swapPair p).right = p.left :=
  ⟨rfl,rfl⟩

theorem swap_twice {A B : Type} (p : PairValue A B) : swapPair (swapPair p) = p := by
  cases p
  rfl

-- The mathematical carrier is Int for all integer widths, but the explicit
-- type syntax retains the signedness/width labels. This distinguishes type
-- substitutions without claiming the carriers model representation checks.
inductive Scalar where
  | i8 | i16 | i32 | i64 | u8 | u16 | u32 | u64 | bool
  deriving DecidableEq

def Denote (s : Scalar) : Type :=
  match s with
  | .bool => Bool
  | _ => Int

inductive Shape (n : Nat) where
  | scalar : Scalar → Shape n
  | param : Fin n → Shape n
  | box : Shape n → Shape n
  | pair : Shape n → Shape n → Shape n
  deriving DecidableEq

def instantiate {n : Nat} (env : Fin n → Scalar) : Shape n → Shape 0
  | .scalar s => .scalar s
  | .param i => .scalar (env i)
  | .box a => .box (instantiate env a)
  | .pair a b => .pair (instantiate env a) (instantiate env b)

def Interpret {n : Nat} (env : Fin n → Scalar) : Shape n → Type
  | .scalar s => Denote s
  | .param i => Denote (env i)
  | .box a => BoxValue (Interpret env a)
  | .pair a b => PairValue (Interpret env a) (Interpret env b)

def emptyEnv : Fin 0 → Scalar := fun i => Fin.elim0 i

-- Substituting concrete scalar choices for every bound parameter preserves
-- the interpreted type of expressions in this deliberately small model.
theorem type_substitution {n : Nat} (env : Fin n → Scalar) (shape : Shape n) :
    Interpret emptyEnv (instantiate env shape) = Interpret env shape := by
  induction shape with
  | scalar s => rfl
  | param i => rfl
  | box a ih => simp [instantiate,Interpret,ih]
  | pair a b ha hb => simp [instantiate,Interpret,ha,hb]

def oneEnv (a : Scalar) : Fin 1 → Scalar := fun _ => a

def twoEnv (a b : Scalar) : Fin 2 → Scalar :=
  fun i => if i.val = 0 then a else b

theorem distinct_width_instances :
    instantiate (oneEnv .i8) (.box (.param 0)) ≠
    instantiate (oneEnv .u8) (.box (.param 0)) := by decide

theorem repeated_instance (a : Scalar) :
    instantiate (oneEnv a) (.box (.param 0)) = .box (.scalar a) := rfl

theorem swap_concrete_type_order (a b : Scalar) :
    instantiate (twoEnv a b) (.pair (.param 1) (.param 0)) =
      .pair (.scalar b) (.scalar a) := rfl

def Signed16 (x : Int) : Prop := -32768 ≤ x ∧ x ≤ 32767

def Unsigned8 (x : Int) : Prop := 0 ≤ x ∧ x ≤ 255

theorem identity_concrete_signed_bound (x : Int) (h : Signed16 x) :
    Signed16 (identity x) := h

theorem identity_concrete_unsigned_bound (x : Int) (h : Unsigned8 x) :
    Unsigned8 (identity x) := h

theorem mixed_identity_fixture :
    identity (-3 : Int) + identity (10 : Int) = 7 := rfl

theorem nested_identity_fixture : identityTwice (9 : Int) = 9 := rfl

theorem swap_fixture :
    let p := makePair (7 : Int) true
    (swapPair p).left = true ∧ (swapPair p).right = 7 := ⟨rfl,rfl⟩

theorem box_fixture : (makeBox (42 : Int)).value = 42 := rfl

-- A function that merely returns its second argument cannot be certified
-- against the stronger identity contract for a concrete two-value domain.
def falseIdentity {A : Type} (_x y : A) : A := y

theorem false_instance_witness :
    ∃ x y : Int, Signed16 x ∧ Signed16 y ∧ falseIdentity x y ≠ x :=
  ⟨1,2,by unfold Signed16 falseIdentity; decide⟩

#print axioms identity_contract
#print axioms identity_twice_contract
#print axioms composition_contract
#print axioms box_result_contract
#print axioms swap_result_contract
#print axioms swap_twice
#print axioms type_substitution
#print axioms distinct_width_instances
#print axioms repeated_instance
#print axioms swap_concrete_type_order
#print axioms identity_concrete_signed_bound
#print axioms identity_concrete_unsigned_bound
#print axioms mixed_identity_fixture
#print axioms nested_identity_fixture
#print axioms swap_fixture
#print axioms box_fixture
#print axioms false_instance_witness

end GenericFunctionModel
