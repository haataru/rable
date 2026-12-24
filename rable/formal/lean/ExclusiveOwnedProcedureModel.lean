import Lean

/-! Independent model of isolated whole-owner procedures.

A value is a mathematical owned product (possibly a finite array); locations
are finite abstract owner identities, not physical addresses. Procedures are
pure total transformations of a single owner value, optionally producing an
observation. This model does not execute Rable source, prove compiler lowering,
or model arbitrary memory, effects, references, nontermination or traps.
-/
namespace ExclusiveOwnedProcedureModel

def Store (owners : Nat) (A : Type) := Fin owners → A

def put {owners : Nat} {A : Type} (s : Store owners A)
    (owner : Fin owners) (value : A) : Store owners A :=
  fun i => if i = owner then value else s i

theorem put_selected {owners : Nat} {A : Type} (s : Store owners A)
    (owner : Fin owners) (value : A) :
    put s owner value owner = value := by simp [put]

theorem put_other {owners : Nat} {A : Type} (s : Store owners A)
    (owner other : Fin owners) (value : A) (distinct : other ≠ owner) :
    put s owner value other = s other := by simp [put, distinct]

theorem put_twice {owners : Nat} {A : Type} (s : Store owners A)
    (owner : Fin owners) (a b : A) :
    put (put s owner a) owner b = put s owner b := by
  funext i
  by_cases h : i = owner <;> simp [put, h]

theorem put_disjoint_commute {owners : Nat} {A : Type}
    (s : Store owners A) (owner other : Fin owners) (a b : A)
    (distinct : other ≠ owner) :
    put (put s owner a) other b = put (put s other b) owner a := by
  funext i
  by_cases ho : i = owner
  · subst i
    simp [put, Ne.symm distinct]
  · by_cases ht : i = other <;> simp [put, ho, ht, distinct]

-- Model the observations separately from the owner state. Rable's concrete
-- admitted procedures return unit; these observation values are abstract
-- read traces used to state preservation of sequencing.
def Proc (A B : Type) := A → A × B

def runDirect {owners : Nat} {A B : Type} (s : Store owners A)
    (owner : Fin owners) (p : Proc A B) : Store owners A × B :=
  let step := p (s owner)
  (put s owner step.1, step.2)

def forward {A B C : Type} (p : Proc A B) (q : B → Proc A C) :
    Proc A (B × C) :=
  fun entry =>
    let first := p entry
    let second := q first.2 first.1
    (second.1, (first.2, second.2))

def runDirectForward {owners : Nat} {A B C : Type} (s : Store owners A)
    (owner : Fin owners) (p : Proc A B) (q : B → Proc A C) :
    Store owners A × (B × C) :=
  let first := runDirect s owner p
  let second := runDirect first.1 owner (q first.2)
  (second.1, (first.2, second.2))

theorem direct_forward_matches_copyback {owners : Nat} {A B C : Type}
    (s : Store owners A) (owner : Fin owners) (p : Proc A B)
    (q : B → Proc A C) :
    runDirectForward s owner p q = runDirect s owner (forward p q) := by
  simp [runDirectForward, runDirect, forward, put_selected, put_twice]

theorem returned_frame {owners : Nat} {A B F : Type} (s : Store owners A)
    (owner : Fin owners) (p : Proc A B) (field : A → F)
    (preserved : ∀ entry, field (p entry).1 = field entry) :
    field ((runDirect s owner p).1 owner) = field (s owner) := by
  simp [runDirect, put_selected, preserved]

theorem disjoint_owner_frame {owners : Nat} {A B : Type} (s : Store owners A)
    (owner other : Fin owners) (p : Proc A B) (distinct : other ≠ owner) :
    (runDirect s owner p).1 other = s other := by
  simp [runDirect, put_other, distinct]

theorem forwarded_frame {A B C F : Type} (p : Proc A B)
    (q : B → Proc A C) (field : A → F)
    (first : ∀ a, field (p a).1 = field a)
    (second : ∀ observation a, field (q observation a).1 = field a) (a : A) :
    field ((forward p q a).1) = field a := by simp [forward, first, second]

inductive AccessKind where
  | read | write | shared | exclusive

structure Access (owners : Nat) where
  owner : Fin owners
  kind : AccessKind

-- A pending exclusive reservation rejects every later access to the same
-- owner, whether a read, write, shared loan or another exclusive loan.
def admitted {owners : Nat} (owner : Fin owners) (access : Access owners) : Prop :=
  access.owner ≠ owner

theorem no_same_owner_access {owners : Nat} (owner : Fin owners)
    (kind : AccessKind) : ¬ admitted owner {owner := owner, kind := kind} := by
  simp [admitted]

theorem admits_other_owner {owners : Nat} (owner other : Fin owners)
    (kind : AccessKind) (distinct : other ≠ owner) :
    admitted owner {owner := other, kind := kind} := distinct

-- Removing the reservation condition is not a harmless optimization:
-- a same-owner write can make the captured value stale before invocation.
theorem alias_can_invalidate_snapshot {owners : Nat} {A : Type}
    (s : Store owners A) (owner : Fin owners) (value : A)
    (changed : value ≠ s owner) :
    put s owner value owner ≠ s owner := by
  rw [put_selected]
  exact changed

-- Later actual evaluation may update *other* owners. Only the projected
-- state of the reserved owner is claimed stable; no purity of arbitrary
-- actual evaluation is assumed from this condition alone.
def applyWrites {owners : Nat} {A : Type} (s : Store owners A) :
    List (Fin owners × A) → Store owners A
  | [] => s
  | (key, value) :: tail => applyWrites (put s key value) tail

theorem reserved_snapshot_stable {owners : Nat} {A : Type}
    (s : Store owners A) (owner : Fin owners) (writes : List (Fin owners × A))
    (allowed : ∀ write ∈ writes, write.1 ≠ owner) :
    applyWrites s writes owner = s owner := by
  induction writes generalizing s with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨key, value⟩ := head
    have distinct : key ≠ owner := allowed (key,value) (by simp)
    have rest : ∀ write ∈ tail, write.1 ≠ owner := by
      intro write member
      exact allowed write (by simp [member])
    rw [applyWrites, ih (put s key value) rest]
    exact put_other s key owner value (Ne.symm distinct)

theorem snapshot_return_after_later_writes {owners : Nat} {A B : Type}
    (s : Store owners A) (owner : Fin owners) (writes : List (Fin owners × A))
    (p : Proc A B) (allowed : ∀ write ∈ writes, write.1 ≠ owner) :
    runDirect (applyWrites s writes) owner p =
      (put (applyWrites s writes) owner (p (s owner)).1, (p (s owner)).2) := by
  simp [runDirect, reserved_snapshot_stable s owner writes allowed]

-- A later write to another owner does survive copyback; in particular
-- restoring a whole stale *store* instead of the selected owner is wrong.
theorem later_disjoint_write_survives {owners : Nat} {A B : Type}
    (s : Store owners A) (owner other : Fin owners) (value : A)
    (p : Proc A B) (distinct : other ≠ owner) :
    (runDirect (put s other value) owner p).1 other = value := by
  rw [disjoint_owner_frame _ owner other p distinct, put_selected]

structure Row where
  selected : Int
  preserved : Int
  deriving DecidableEq

def replace (value : Int) : Proc Row Unit :=
  fun before => ({ before with selected := value }, ())

theorem concrete_field_frame (before : Row) (value : Int) :
    (replace value before).1 = {selected := value, preserved := before.preserved} := rfl

theorem concrete_native_nested_observation :
    let before : Row := {selected := 1, preserved := 12}
    let first := replace 20 before
    let second := replace 30 first.1
    second.1.selected + second.1.preserved = 42 := by decide

theorem concrete_native_order_observation :
    let before : Row := {selected := 21, preserved := 0}
    let earlier := before.selected
    let after := ({ before with selected := earlier + before.selected })
    after.selected = 42 ∧ before.selected = 21 := by decide

end ExclusiveOwnedProcedureModel

#print axioms ExclusiveOwnedProcedureModel.put_selected
#print axioms ExclusiveOwnedProcedureModel.put_other
#print axioms ExclusiveOwnedProcedureModel.put_twice
#print axioms ExclusiveOwnedProcedureModel.put_disjoint_commute
#print axioms ExclusiveOwnedProcedureModel.direct_forward_matches_copyback
#print axioms ExclusiveOwnedProcedureModel.returned_frame
#print axioms ExclusiveOwnedProcedureModel.disjoint_owner_frame
#print axioms ExclusiveOwnedProcedureModel.forwarded_frame
#print axioms ExclusiveOwnedProcedureModel.no_same_owner_access
#print axioms ExclusiveOwnedProcedureModel.admits_other_owner
#print axioms ExclusiveOwnedProcedureModel.alias_can_invalidate_snapshot
#print axioms ExclusiveOwnedProcedureModel.reserved_snapshot_stable
#print axioms ExclusiveOwnedProcedureModel.snapshot_return_after_later_writes
#print axioms ExclusiveOwnedProcedureModel.later_disjoint_write_survives
#print axioms ExclusiveOwnedProcedureModel.concrete_field_frame
#print axioms ExclusiveOwnedProcedureModel.concrete_native_nested_observation
#print axioms ExclusiveOwnedProcedureModel.concrete_native_order_observation
