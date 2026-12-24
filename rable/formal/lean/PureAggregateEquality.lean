import Lean

/-! Independent pure recursive equality of initialized finite values.
    Shape tags are semantic types, not layout sizes or physical addresses.
    Binary products model ordered fields; they are not a claim that Rable
    has executable tuple equality. Integer cells use canonical finite values.
    No source compiler, proof solver or machine operation is formalized. -/
namespace PureAggregateEquality

inductive ScalarKind where
  | bool
  | int (signed : Bool) (bits : Nat)
  deriving DecidableEq

abbrev Atom : ScalarKind → Type
  | .bool => Bool
  | .int _ bits => Fin (2 ^ bits)

def atomEq : (k : ScalarKind) → Atom k → Atom k → Bool
  | .bool, a, b => decide (a = b)
  | .int _ _, a, b => decide (a = b)

theorem atom_eq_iff (k : ScalarKind) (a b : Atom k) :
    atomEq k a b = true ↔ a = b := by
  cases k <;> simp [atomEq]

inductive Shape where
  | atom (kind : ScalarKind)
  | emptyProduct
  | pair (left right : Shape)
  | field (label : String) (body : Shape)
  | record (nominal : String) (fields : Shape)
  | array (element : Shape) (length : Nat)
  deriving DecidableEq

def Value : Shape → Type
  | .atom k => Atom k
  | .emptyProduct => Unit
  | .pair a b => Value a × Value b
  | .field _ body => Value body
  | .record _ fields => Value fields
  | .array element n => Fin n → Value element

/-- Enumerate exactly the finite initialized indices, zero then successor
    indices. This recursion does not consult a backing capacity. -/
def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n+1, p => p 0 && allFin n (fun i => p i.succ)

theorem all_fin_iff (n : Nat) (p : Fin n → Bool) :
    allFin n p = true ↔ ∀ i, p i = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _
      rfl
  | succ n ih =>
    rw [allFin, Bool.and_eq_true, ih]
    constructor
    · intro h i
      exact Fin.cases h.1 h.2 i
    · intro h
      exact ⟨h 0, fun i => h i.succ⟩

/-- All corresponding leaves are compared at the same recursive shape. -/
def equal : (s : Shape) → Value s → Value s → Bool
  | .atom k, a, b => atomEq k a b
  | .emptyProduct, _, _ => true
  | .pair l r, a, b => equal l a.1 b.1 && equal r a.2 b.2
  | .field _ body, a, b => equal body a b
  | .record _ fields, a, b => equal fields a b
  | .array element n, a, b =>
      allFin n (fun i => equal element (a i) (b i))

/-- The recursive finite test is extensional equality of typed initialized
    values: no information is lost by comparing every corresponding leaf. -/
theorem equal_iff : (s : Shape) → (a b : Value s) → equal s a b = true ↔ a = b
  | .atom k, a, b => atom_eq_iff k a b
  | .emptyProduct, a, b => by
      cases a
      cases b
      simp [equal]
  | .pair l r, a, b => by
      change (equal l a.1 b.1 && equal r a.2 b.2) = true ↔ a = b
      rw [Bool.and_eq_true, equal_iff l, equal_iff r]
      constructor
      · intro h
        exact Prod.ext h.1 h.2
      · intro h
        cases h
        exact ⟨rfl, rfl⟩
  | .field _ body, a, b => equal_iff body a b
  | .record _ fields, a, b => equal_iff fields a b
  | .array element n, a, b => by
      change allFin n (fun i => equal element (a i) (b i)) = true ↔ a = b
      constructor
      · intro h
        funext i
        exact (equal_iff element (a i) (b i)).mp
          ((all_fin_iff n _).mp h i)
      · intro h
        subst b
        apply (all_fin_iff n _).mpr
        intro i
        exact (equal_iff element (a i) (a i)).mpr rfl

theorem equal_false_iff (s : Shape) (a b : Value s) :
    equal s a b = false ↔ a ≠ b := by
  constructor
  · intro h same
    have sameEq := (equal_iff s a b).mpr same
    rw [h] at sameEq
    contradiction
  · intro different
    cases h : equal s a b with
    | false => rfl
    | true => exact False.elim (different ((equal_iff s a b).mp h))

theorem equal_reflexive (s : Shape) (a : Value s) : equal s a a = true :=
  (equal_iff s a a).mpr rfl

theorem equal_symmetric (s : Shape) (a b : Value s) :
    equal s a b = equal s b a := by
  cases h : equal s a b with
  | false => exact ((equal_false_iff s b a).mpr
      (Ne.symm ((equal_false_iff s a b).mp h))).symm
  | true => exact ((equal_iff s b a).mpr
      ((equal_iff s a b).mp h).symm).symm

theorem equal_transitive (s : Shape) (a b c : Value s)
    (ab : equal s a b = true) (bc : equal s b c = true) :
    equal s a c = true :=
  (equal_iff s a c).mpr (((equal_iff s a b).mp ab).trans ((equal_iff s b c).mp bc))

theorem pair_correspondence (l r : Shape) (a b : Value (.pair l r)) :
    equal (.pair l r) a b = true ↔ equal l a.1 b.1 = true ∧ equal r a.2 b.2 = true := by
  change (equal l a.1 b.1 && equal r a.2 b.2) = true ↔ _
  rw [Bool.and_eq_true]

theorem array_correspondence (e : Shape) (n : Nat) (a b : Value (.array e n)) :
    equal (.array e n) a b = true ↔ ∀ i : Fin n, equal e (a i) (b i) = true := by
  exact all_fin_iff n (fun i => equal e (a i) (b i))

theorem array_cell_difference (e : Shape) (n : Nat) (a b : Value (.array e n))
    (i : Fin n) (different : a i ≠ b i) :
    equal (.array e n) a b = false := by
  apply (equal_false_iff (.array e n) a b).mpr
  intro same
  exact different (congrFun same i)

/-- Distinguish invalid shape agreement from a well-typed false result.
    Comparison of initialized operands is a separate premise; no dummy
    value is substituted for an undefined operand. -/
def checkedEqual (s t : Shape) (a : Value s) (b : Value t) : Option Bool :=
  if h : s = t then some (equal s a (h.symm ▸ b)) else none

theorem checked_same (s : Shape) (a b : Value s) :
    checkedEqual s s a b = some (equal s a b) := by
  simp [checkedEqual]

theorem checked_true_iff (s : Shape) (a b : Value s) :
    checkedEqual s s a b = some true ↔ a = b := by
  rw [checked_same]
  simp [equal_iff]

theorem checked_mismatch (s t : Shape) (a : Value s) (b : Value t) (h : s ≠ t) :
    checkedEqual s t a b = none := by
  simp [checkedEqual, h]

theorem nominal_mismatch (name other : String) (body : Shape)
    (a : Value (.record name body)) (b : Value (.record other body)) (different : name ≠ other) :
    checkedEqual (.record name body) (.record other body) a b = none := by
  apply checked_mismatch
  intro same
  injection same with sameName
  exact different sameName

theorem field_label_mismatch (name other : String) (body : Shape)
    (a : Value (.field name body)) (b : Value (.field other body)) (different : name ≠ other) :
    checkedEqual (.field name body) (.field other body) a b = none := by
  apply checked_mismatch
  intro same
  injection same with sameName
  exact different sameName

theorem empty_array_equal (e : Shape) (a b : Value (.array e 0)) :
    checkedEqual (.array e 0) (.array e 0) a b = some true := by
  apply (checked_true_iff (.array e 0) a b).mpr
  funext i
  exact Fin.elim0 i

/-- Even vacuous leaf equality cannot erase the element type. -/
theorem empty_array_element_mismatch (e f : Shape)
    (a : Value (.array e 0)) (b : Value (.array f 0)) (different : e ≠ f) :
    checkedEqual (.array e 0) (.array f 0) a b = none := by
  apply checked_mismatch
  intro same
  injection same with sameElement
  exact different sameElement

theorem array_length_mismatch (e : Shape) (n m : Nat)
    (a : Value (.array e n)) (b : Value (.array e m)) (different : n ≠ m) :
    checkedEqual (.array e n) (.array e m) a b = none := by
  apply checked_mismatch
  intro same
  injection same with sameElement sameLength
  exact different sameLength

theorem integer_kind_mismatch (bits : Nat)
    (a : Value (.atom (.int true bits))) (b : Value (.atom (.int false bits))) :
    checkedEqual (.atom (.int true bits)) (.atom (.int false bits)) a b = none := by
  apply checked_mismatch
  intro same
  injection same with sameKind
  injection sameKind with signedEq bitsEq
  cases signedEq

theorem not_equal_iff (s : Shape) (a b : Value s) :
    (!equal s a b) = true ↔ a ≠ b := by
  rw [← equal_false_iff s a b]
  cases equal s a b <;> decide

#print axioms atom_eq_iff
#print axioms all_fin_iff
#print axioms equal_iff
#print axioms equal_false_iff
#print axioms equal_reflexive
#print axioms equal_symmetric
#print axioms equal_transitive
#print axioms pair_correspondence
#print axioms array_correspondence
#print axioms array_cell_difference
#print axioms checked_same
#print axioms checked_true_iff
#print axioms checked_mismatch
#print axioms nominal_mismatch
#print axioms field_label_mismatch
#print axioms empty_array_equal
#print axioms empty_array_element_mismatch
#print axioms array_length_mismatch
#print axioms integer_kind_mismatch
#print axioms not_equal_iff

end PureAggregateEquality
