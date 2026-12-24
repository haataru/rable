import Lean

/-! Independent finite ordered product model. Scalar words are mathematical
    integers; nominal names are abstract IDs. The model describes a private
    flattening convention, not a C layout, pointers or an implementation. -/
namespace CompositionalRecordModel

mutual
  inductive Value where
    | scalar (kind : Nat) (word : Int)
    | record (nominal : Nat) (fields : Fields)
  inductive Fields where
    | nil
    | cons (head : Value) (tail : Fields)
end

mutual
  def words : Value → Nat
    | .scalar .. => 1
    | .record _ fields => fieldWords fields
  def fieldWords : Fields → Nat
    | .nil => 0
    | .cons value rest => words value + fieldWords rest
end

mutual
  def flatten : Value → List Int
    | .scalar _ word => [word]
    | .record _ fields => flatFields fields
  def flatFields : Fields → List Int
    | .nil => []
    | .cons value rest => flatten value ++ flatFields rest
end

mutual
  theorem flatten_length (v : Value) : (flatten v).length = words v := by
    cases v with
    | scalar k w => rfl
    | record n fs => exact flat_fields_length fs
  theorem flat_fields_length (fs : Fields) : (flatFields fs).length = fieldWords fs := by
    cases fs with
    | nil => rfl
    | cons h t => simp [flatFields,fieldWords,flatten_length h,flat_fields_length t]
end

def append : Fields → Fields → Fields
  | .nil, right => right
  | .cons value rest, right => .cons value (append rest right)

theorem flatten_append (left right : Fields) :
    flatFields (append left right) = flatFields left ++ flatFields right := by
  cases left with
  | nil => rfl
  | cons h t => simp [append,flatFields,flatten_append t right,List.append_assoc]

theorem words_append (left right : Fields) :
    fieldWords (append left right) = fieldWords left + fieldWords right := by
  cases left with
  | nil => simp [append,fieldWords]
  | cons h t => simp [append,fieldWords,words_append t right,Nat.add_assoc]

-- A child is selected by its declaration position: the fields preceding it
-- determine its offset, while its own recursive width determines its extent.
def container (before : Fields) (child : Value) (after : Fields) : Fields :=
  append before (.cons child after)

theorem child_end_bound (before after : Fields) (child : Value) :
    fieldWords before + words child ≤ fieldWords (container before child after) := by
  simp [container,words_append,fieldWords]

theorem child_nonoverlap (before middle after : Fields) (a b : Value) :
    fieldWords before + words a ≤ fieldWords (append before (.cons a middle)) ∧
    fieldWords (append before (.cons a middle)) + words b ≤
      fieldWords (container (append before (.cons a middle)) b after) := by
  constructor
  · simp [words_append,fieldWords]
  · exact child_end_bound (append before (.cons a middle)) after b

theorem child_flat_projection (before after : Fields) (child : Value) :
    ((flatFields (container before child after)).drop (fieldWords before)).take (words child)
      = flatten child := by
  simp [container,flatten_append,flatFields,← flat_fields_length before,
    ← flatten_length child]

theorem nested_offset_bound (outerBefore outerAfter innerBefore innerAfter : Fields)
    (nominal : Nat) (leaf : Value) :
    fieldWords outerBefore + fieldWords innerBefore + words leaf ≤
      fieldWords (container outerBefore
        (.record nominal (container innerBefore leaf innerAfter)) outerAfter) := by
  simp [container,words_append,words,fieldWords]
  omega

theorem nested_flat_projection (outerBefore outerAfter innerBefore innerAfter : Fields)
    (nominal : Nat) (leaf : Value) :
    ((flatFields (container outerBefore
      (.record nominal (container innerBefore leaf innerAfter)) outerAfter)).drop
      (fieldWords outerBefore + fieldWords innerBefore)).take (words leaf) = flatten leaf := by
  simp [container,flatten_append,flatFields,flatten,← flat_fields_length outerBefore,
    ← flat_fields_length innerBefore,← flatten_length leaf,List.append_assoc,List.drop_drop]

-- Reconstruction makes a new tree denotation without observing an address.
mutual
  def deepCopy : Value → Value
    | .scalar k w => .scalar k w
    | .record n fs => .record n (copyFields fs)
  def copyFields : Fields → Fields
    | .nil => .nil
    | .cons h t => .cons (deepCopy h) (copyFields t)
end

mutual
  theorem deep_copy_exact (v : Value) : deepCopy v = v := by
    cases v with
    | scalar k w => rfl
    | record n fs => simp [deepCopy,copy_fields_exact fs]
  theorem copy_fields_exact (fs : Fields) : copyFields fs = fs := by
    cases fs with
    | nil => rfl
    | cons h t => simp [copyFields,deep_copy_exact h,copy_fields_exact t]
end

theorem copied_projection (before after : Fields) (child : Value) :
    ((flatFields (copyFields (container before child after))).drop
      (fieldWords before)).take (words child) = flatten child := by
  rw [copy_fields_exact]
  exact child_flat_projection before after child

theorem copied_width (v : Value) : words (deepCopy v) = words v := by
  rw [deep_copy_exact]

theorem nominal_identity_distinct (a b : Nat) (fs : Fields) (different : a ≠ b) :
    Value.record a fs ≠ Value.record b fs := by
  intro eq
  injection eq with names
  exact different names

theorem equal_words_do_not_determine_nominal (a b : Nat) (fs : Fields)
    (different : a ≠ b) :
    flatten (.record a fs) = flatten (.record b fs) ∧
      Value.record a fs ≠ Value.record b fs :=
  ⟨rfl,nominal_identity_distinct a b fs different⟩

theorem equal_words_do_not_determine_leaf_kind (a b : Nat) (w : Int) (different : a ≠ b) :
    flatten (.scalar a w) = flatten (.scalar b w) ∧
      Value.scalar a w ≠ Value.scalar b w := by
  constructor
  · rfl
  · intro eq
    injection eq with names
    exact different names

mutual
  def depth : Value → Nat
    | .scalar .. => 0
    | .record _ fields => 1 + fieldDepth fields
  def fieldDepth : Fields → Nat
    | .nil => 0
    | .cons h t => max (depth h) (fieldDepth t)
end

theorem depth_append (left right : Fields) :
    fieldDepth (append left right) = max (fieldDepth left) (fieldDepth right) := by
  cases left with
  | nil => simp [append,fieldDepth]
  | cons h t => simp [append,fieldDepth,depth_append t right,Nat.max_assoc]

theorem record_child_depth_strict (before after : Fields) (child : Value) (nominal : Nat) :
    depth child < depth (.record nominal (container before child after)) := by
  have inside : depth child ≤ max (fieldDepth before) (max (depth child) (fieldDepth after)) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  simp [depth,container,depth_append,fieldDepth]
  omega

-- Internal ABI counts each flattened parameter and the optional aggregate
-- result pointer. This is word accounting, not an actual calling convention.
def abiWords (args : Fields) (aggregateResult : Bool) : Nat :=
  fieldWords args + if aggregateResult then 1 else 0

def WithinBudget (v : Value) : Prop := words v ≤ 32

theorem child_budget_inherited (before after : Fields) (child : Value) (nominal : Nat)
    (outer : WithinBudget (.record nominal (container before child after))) :
    WithinBudget child := by
  unfold WithinBudget at *
  have h := child_end_bound before after child
  simp [words] at outer
  omega

theorem aggregate_result_word (args : Fields) :
    abiWords args true = abiWords args false + 1 := by simp [abiWords]

theorem aggregate_result_requires_spare_word (args : Fields) :
    abiWords args true ≤ 32 ↔ fieldWords args ≤ 31 := by
  simp [abiWords]

theorem exact_budget_excludes_result_pointer (args : Fields) (full : fieldWords args = 32) :
    abiWords args false = 32 ∧ ¬ abiWords args true ≤ 32 := by simp [abiWords,full]

-- Source constructor evaluation captures an earlier nested value before an
-- independent later effect. Assembly in declaration order only rearranges
-- already evaluated values; it cannot re-evaluate the earlier expression.
def orderedConstructor (old : Value) (effect : Value → Value × Int) : Value × Value :=
  let saved := deepCopy old
  let (next, flag) := effect old
  (.record 100 (.cons (.scalar 0 flag) (.cons saved .nil)), next)

theorem constructor_snapshot (old : Value) (effect : Value → Value × Int) :
    let out := orderedConstructor old effect
    flatten out.1 = (effect old).2 :: flatten old ∧ out.2 = (effect old).1 := by
  simp [orderedConstructor,deep_copy_exact,flatten,flatFields]

def point (x y : Int) : Value :=
  .record 1 (.cons (.scalar 0 x) (.cons (.scalar 0 y) .nil))

def box (x : Int) : Value := .record 2 (.cons (.scalar 1 x) .nil)

def page (p b : Value) (len : Int) : Value :=
  .record 3 (.cons p (.cons b (.cons (.scalar 1 len) .nil)))

theorem concrete_nested_projection :
    flatten (page (point 5 7) (box 30) 11) = [5,7,30,11] := rfl

theorem module_observation_fixture :
    (flatten (page (point 5 7) (box 30) 11)).sum = 53 := rfl

def four (a b : Value) : Value := .record 4 (.cons a (.cons b .nil))

def eight : Value := .record 5
    (.cons (four (point 1 2) (point 3 4)) (.cons (four (point 5 6) (point 7 8)) .nil))

theorem wide_return_fixture : words eight = 8 ∧ (flatten (deepCopy eight))[7]! = 8 :=
  ⟨rfl,rfl⟩

theorem concrete_nested_width :
    words (page (point 5 7) (box 30) 11) = 4 := rfl

theorem concrete_order_fixture :
    let old := box 2
    let result := orderedConstructor old (fun _ => (box 9,9))
    flatten result.1 = [9,2] ∧ flatten result.2 = [9] := ⟨rfl,rfl⟩

theorem constructor_observation_fixture :
    let result := orderedConstructor (box 2) (fun _ => (box 9,9))
    (flatten result.1)[1]! * 10 + (flatten result.1)[0]! = 29 := by decide

theorem deep_copy_fixture :
    let old := page (point 5 7) (box 30) 11
    let copied := deepCopy old
    flatten copied = [5,7,30,11] ∧ flatten old = [5,7,30,11] := ⟨rfl,rfl⟩

#print axioms flatten_length
#print axioms flat_fields_length
#print axioms flatten_append
#print axioms words_append
#print axioms child_end_bound
#print axioms child_nonoverlap
#print axioms child_flat_projection
#print axioms nested_offset_bound
#print axioms nested_flat_projection
#print axioms deep_copy_exact
#print axioms copy_fields_exact
#print axioms copied_projection
#print axioms copied_width
#print axioms nominal_identity_distinct
#print axioms equal_words_do_not_determine_nominal
#print axioms equal_words_do_not_determine_leaf_kind
#print axioms depth_append
#print axioms record_child_depth_strict
#print axioms child_budget_inherited
#print axioms aggregate_result_word
#print axioms aggregate_result_requires_spare_word
#print axioms exact_budget_excludes_result_pointer
#print axioms constructor_snapshot
#print axioms concrete_nested_projection
#print axioms module_observation_fixture
#print axioms wide_return_fixture
#print axioms concrete_nested_width
#print axioms concrete_order_fixture
#print axioms constructor_observation_fixture
#print axioms deep_copy_fixture

end CompositionalRecordModel
