import Lean

/-! Independent canonical owned sum layout. The shape fragment models
scalar leaves and recursively concatenated record/array values, not the
compiler's nominal resolver, type checker, SMT translation or native ABI. -/
namespace OwnedAggregateSumModel

inductive Shape where
  | integer | boolean
  | emptyArray
  | product (left right : Shape)
  deriving DecidableEq, Repr

def words : Shape → Nat
  | .integer | .boolean => 1
  | .emptyArray => 0
  | .product a b => words a + words b

def repeated (shape : Shape) : Nat → Shape
  | 0 => .emptyArray
  | n+1 => .product shape (repeated shape n)

theorem repeated_words (shape : Shape) (n : Nat) :
    words (repeated shape n) = n * words shape := by
  induction n with
  | zero => simp [repeated,words]
  | succ n ih =>
    simp [repeated,words,ih,Nat.succ_mul,Nat.add_comm]

inductive Value : Shape → Type where
  | int (n : Int) : Value .integer
  | bool (b : Bool) : Value .boolean
  | empty : Value .emptyArray
  | pair {a b : Shape} : Value a → Value b → Value (.product a b)

def encode {shape : Shape} : Value shape → List Int
  | .int n => [n]
  | .bool b => [if b then 1 else 0]
  | .empty => []
  | .pair a b => encode a ++ encode b

def zero : (shape : Shape) → Value shape
  | .integer => .int 0
  | .boolean => .bool false
  | .emptyArray => .empty
  | .product a b => .pair (zero a) (zero b)

theorem encode_length {shape : Shape} (v : Value shape) :
    (encode v).length = words shape := by
  induction v <;> simp_all [encode,words]

theorem inactive_recursive_zero (shape : Shape) :
    encode (zero shape) = List.replicate (words shape) 0 := by
  induction shape <;> simp_all [zero,encode,words,List.replicate_append_replicate]

theorem inactive_word_is_zero {shape : Shape} {word : Int}
    (h : word ∈ encode (zero shape)) : word=0 := by
  rw [inactive_recursive_zero] at h
  exact (List.mem_replicate.mp h).2

theorem bool_active_canonical (b : Bool) :
    encode (Value.bool b) = [if b then 1 else 0] := rfl

theorem empty_array_no_words (v : Value .emptyArray) : encode v=[] := by
  cases v
  rfl

theorem aggregate_pair_projection {a b : Shape} (x : Value a) (y : Value b) :
    (encode (.pair x y)).take (words a) = encode x ∧
    (encode (.pair x y)).drop (words a) = encode y := by
  simp only [encode,← encode_length x,List.take_left,List.drop_left,and_self]

inductive Fields : List Shape → Type where
  | nil : Fields []
  | cons {s ss} : Value s → Fields ss → Fields (s::ss)

def fieldWords : List Shape → Nat
  | [] => 0
  | s::ss => words s + fieldWords ss

def encodeFields {ss : List Shape} : Fields ss → List Int
  | .nil => []
  | .cons x xs => encode x ++ encodeFields xs

def zeroFields : (ss : List Shape) → Fields ss
  | [] => .nil
  | s::ss => .cons (zero s) (zeroFields ss)

def appendFields {as bs : List Shape} : Fields as → Fields bs → Fields (as++bs)
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (appendFields xs ys)

theorem field_words_append (a b : List Shape) :
    fieldWords (a++b) = fieldWords a+fieldWords b := by
  induction a <;> simp_all [fieldWords,Nat.add_assoc]

theorem encode_fields_length {ss} (values : Fields ss) :
    (encodeFields values).length = fieldWords ss := by
  induction values <;> simp_all [encodeFields,fieldWords,encode_length]

theorem zero_fields_exact (ss : List Shape) :
    encodeFields (zeroFields ss) = List.replicate (fieldWords ss) 0 := by
  induction ss <;> simp_all [zeroFields,encodeFields,fieldWords,
    inactive_recursive_zero,List.replicate_append_replicate]

theorem encode_append_fields {as bs} (a : Fields as) (b : Fields bs) :
    encodeFields (appendFields a b) = encodeFields a++encodeFields b := by
  induction a <;> simp_all [appendFields,encodeFields,List.append_assoc]

def variantWords : List (List Shape) → Nat
  | [] => 0
  | fields::rest => fieldWords fields+variantWords rest

theorem variant_words_flatten (variants : List (List Shape)) :
    variantWords variants = fieldWords variants.flatten := by
  induction variants <;> simp_all [variantWords,fieldWords,field_words_append]

def sumWords (variants : List (List Shape)) : Nat := 1+variantWords variants

-- Variants have distinct absolute regions, not overlapped union storage.
def absoluteOffset (beforeVariants : List (List Shape)) (beforeFields : List Shape) :=
  1+variantWords beforeVariants+fieldWords beforeFields

theorem field_offset_absolute (before : List (List Shape)) (precedingFields : List Shape) :
    absoluteOffset before precedingFields = 1+fieldWords (before.flatten++precedingFields) := by
  simp [absoluteOffset,variant_words_flatten,field_words_append,Nat.add_assoc]

theorem field_end_bound (before after : List (List Shape)) (precedingFields suffix : List Shape)
    (field : Shape) :
    absoluteOffset before precedingFields + words field ≤
      sumWords (before ++ [precedingFields++field::suffix] ++ after) := by
  simp [absoluteOffset,sumWords,variant_words_flatten,field_words_append,fieldWords]
  omega

theorem field_end_capped (before after : List (List Shape)) (precedingFields suffix : List Shape)
    (field : Shape) (h : sumWords (before ++ [precedingFields++field::suffix] ++ after) ≤ 32) :
    absoluteOffset before precedingFields + words field ≤ 32 :=
  Nat.le_trans (field_end_bound before after precedingFields suffix field) h

theorem ordered_fields_disjoint (before : List (List Shape))
    (precedingFields middle : List Shape) (a : Shape) :
    absoluteOffset before precedingFields + words a ≤
      absoluteOffset before (precedingFields++a::middle) := by
  simp [absoluteOffset,field_words_append,fieldWords]
  omega

theorem variant_regions_disjoint (before : List (List Shape)) (first laterPrefix : List Shape) :
    1+variantWords before+fieldWords first ≤ absoluteOffset (before++[first]) laterPrefix := by
  simp [absoluteOffset,variant_words_flatten,field_words_append]
  omega

def abiWords (arguments : List Nat) (aggregateReturn : Bool) : Nat :=
  arguments.sum+(if aggregateReturn then 1 else 0)

theorem abi_hidden_return_is_counted (arguments : List Nat) :
    abiWords arguments true = abiWords arguments false+1 := by simp [abiWords]

theorem abi_boundary : abiWords [31] true=32 ∧ abiWords [32] false=32 ∧
    32 < abiWords [32] true := by decide

def pack {active : List Shape} (tag : Nat) (before after : List Shape)
    (values : Fields active) : List Int :=
  Int.ofNat tag :: (encodeFields (zeroFields before) ++ encodeFields values ++
    encodeFields (zeroFields after))

theorem pack_size {active} (tag : Nat) (before after : List Shape) (values : Fields active) :
    (pack tag before after values).length = 1+fieldWords before+fieldWords active+fieldWords after := by
  simp [pack,encode_fields_length]
  omega

theorem pack_inactive_canonical {active} (tag : Nat) (before after : List Shape)
    (values : Fields active) :
    pack tag before after values = Int.ofNat tag ::
      (List.replicate (fieldWords before) 0 ++ encodeFields values ++
       List.replicate (fieldWords after) 0) := by simp [pack,zero_fields_exact]

def access (expected offset width : Nat) (packed : List Int) : Option (List Int) :=
  if packed.head? = some (Int.ofNat expected) then
    some ((packed.drop offset).take width)
  else none

theorem exact_tag {active} (tag : Nat) (before after : List Shape) (values : Fields active) :
    (pack tag before after values).head? = some (Int.ofNat tag) := rfl

theorem wrong_tag_rejected {active} (tag expected offset width : Nat)
    (before after : List Shape) (values : Fields active) (h : tag ≠ expected) :
    access expected offset width (pack tag before after values) = none := by
  have hcast : (Int.ofNat tag) ≠ Int.ofNat expected := fun e => h (Int.ofNat.inj e)
  simp [access,pack]
  exact hcast

theorem zero_width_wrong_tag_rejected {active} (tag expected offset : Nat)
    (before after : List Shape) (values : Fields active) (h : tag ≠ expected) :
    access expected offset 0 (pack tag before after values) = none :=
  wrong_tag_rejected tag expected offset 0 before after values h

theorem zero_width_active_tag {active} (tag offset : Nat)
    (before after : List Shape) (values : Fields active) :
    access tag offset 0 (pack tag before after values) = some [] := by simp [access,pack]

theorem exact_active_projection {active} (tag : Nat) (before after : List Shape)
    (values : Fields active) :
    access tag (1+fieldWords before) (fieldWords active) (pack tag before after values) =
      some (encodeFields values) := by
  simp only [access,pack,List.head?_cons,Option.some.injEq,if_pos rfl]
  rw [Nat.add_comm 1 (fieldWords before)]
  simp [List.drop_succ_cons,← encode_fields_length (zeroFields before),
    ← encode_fields_length values,List.append_assoc,List.drop_left,List.take_left]

-- An interior field uses an absolute, tag-inclusive offset. Exact preceding
-- variant/field sizes select its whole recursively encoded value.
theorem exact_interior_field {precedingFields suffix field} (tag : Nat)
    (priorVariants : List (List Shape)) (after : List Shape)
    (p : Fields precedingFields) (v : Value field) (s : Fields suffix) :
    access tag (absoluteOffset priorVariants precedingFields) (words field)
      (pack tag priorVariants.flatten after (appendFields p (.cons v s))) = some (encode v) := by
  simp only [access,pack,List.head?_cons,Option.some.injEq,if_pos rfl,absoluteOffset,
    variant_words_flatten,encode_append_fields,encodeFields]
  have hoff : 1+fieldWords priorVariants.flatten+fieldWords precedingFields =
      (fieldWords priorVariants.flatten+fieldWords precedingFields)+1 := by omega
  rw [hoff]
  simp only [List.drop_succ_cons]
  rw [← encode_fields_length (zeroFields priorVariants.flatten),← encode_fields_length p]
  simp [← encode_length v,List.append_assoc,List.drop_append,List.drop_left,List.take_left]

theorem tag_distinguishes_zero_payloads (a b : Nat) (h : a ≠ b) :
    pack a [] [] (.nil) ≠ pack b [] [] (.nil) := by
  have hcast : (Int.ofNat a) ≠ Int.ofNat b := fun e => h (Int.ofNat.inj e)
  simp [pack,encodeFields,zeroFields]
  exact hcast

-- Actual match values carry their tag-indexed payload type: the guard cannot
-- simply return an unrelated same-size aggregate or an inactive default.
structure Tagged (shapes : Nat → Shape) where
  tag : Nat
  payload : Value (shapes tag)

def guarded {shapes : Nat → Shape} (v : Tagged shapes) (tag : Nat) :
    Option (Value (shapes tag)) :=
  if h : v.tag=tag then some (h ▸ v.payload) else none

theorem typed_match_selected {shapes : Nat → Shape} (v : Tagged shapes) :
    guarded v v.tag = some v.payload := by simp [guarded]

theorem typed_match_wrong_variant {shapes : Nat → Shape} (v : Tagged shapes) (tag : Nat)
    (h : v.tag ≠ tag) : guarded v tag = none := by simp [guarded,h]

-- Copying an owned payload is a value snapshot, not an alias.
def capture {shapes : Nat → Shape} (old : Tagged shapes) (_new : Tagged shapes) : Tagged shapes :=
  old

theorem copy_snapshot {shapes : Nat → Shape} (old current : Tagged shapes) :
    (capture old current).tag=old.tag ∧
      encode (capture old current).payload = encode old.payload := ⟨rfl,rfl⟩

def scalar : Shape → Bool
  | .integer | .boolean => true
  | _ => false

def scalarOnly (variants : List (List Shape)) := variants.all (fun fields => fields.all scalar)

def comparable (nominalA nominalB : Nat) (variants : List (List Shape)) : Bool :=
  nominalA==nominalB && scalarOnly variants

theorem scalar_only_shape_exact (variants : List (List Shape)) (h : scalarOnly variants = true)
    (fields : List Shape) (hf : fields ∈ variants) (field : Shape) (hs : field ∈ fields) :
    scalar field=true := by
  exact List.all_eq_true.mp (List.all_eq_true.mp h fields hf) field hs

theorem aggregate_equality_rejected (n : Nat) (a b : Shape) :
    comparable n n [[.product a b]] = false := by simp [comparable,scalarOnly,scalar]

theorem zero_array_equality_still_rejected (n : Nat) :
    comparable n n [[.emptyArray]] = false := by simp [comparable,scalarOnly,scalar]

theorem scalar_different_nominal_rejected (a b : Nat) (h : a ≠ b) :
    comparable a b [[.integer,.boolean]] = false := by simp [comparable,h]

theorem scalar_same_nominal_comparable (n : Nat) :
    comparable n n [[.integer,.boolean],[]] = true := by simp [comparable,scalarOnly,scalar]

-- Source-order snapshot: evaluate each owned argument before later effects.
def constructOrder {State First Second : Type} (s : State)
    (first : State → First × State) (second : State → Second × State) : First × Second × State :=
  let (f,s1) := first s
  let (g,s2) := second s1
  (f,g,s2)

theorem earlier_payload_snapshot {State First Second : Type} (s : State)
    (first : State → First × State) (second : State → Second × State) :
    (constructOrder s first second).1 = (first s).1 := rfl

theorem later_payload_observes_effects {State First Second : Type} (s : State)
    (first : State → First × State) (second : State → Second × State) :
    (constructOrder s first second).2 = second (first s).2 := rfl

end OwnedAggregateSumModel
#print axioms OwnedAggregateSumModel.repeated_words
#print axioms OwnedAggregateSumModel.encode_length
#print axioms OwnedAggregateSumModel.inactive_recursive_zero
#print axioms OwnedAggregateSumModel.inactive_word_is_zero
#print axioms OwnedAggregateSumModel.bool_active_canonical
#print axioms OwnedAggregateSumModel.empty_array_no_words
#print axioms OwnedAggregateSumModel.aggregate_pair_projection
#print axioms OwnedAggregateSumModel.field_words_append
#print axioms OwnedAggregateSumModel.encode_fields_length
#print axioms OwnedAggregateSumModel.zero_fields_exact
#print axioms OwnedAggregateSumModel.encode_append_fields
#print axioms OwnedAggregateSumModel.variant_words_flatten
#print axioms OwnedAggregateSumModel.field_offset_absolute
#print axioms OwnedAggregateSumModel.field_end_bound
#print axioms OwnedAggregateSumModel.field_end_capped
#print axioms OwnedAggregateSumModel.ordered_fields_disjoint
#print axioms OwnedAggregateSumModel.variant_regions_disjoint
#print axioms OwnedAggregateSumModel.abi_hidden_return_is_counted
#print axioms OwnedAggregateSumModel.abi_boundary
#print axioms OwnedAggregateSumModel.pack_size
#print axioms OwnedAggregateSumModel.pack_inactive_canonical
#print axioms OwnedAggregateSumModel.exact_tag
#print axioms OwnedAggregateSumModel.wrong_tag_rejected
#print axioms OwnedAggregateSumModel.zero_width_wrong_tag_rejected
#print axioms OwnedAggregateSumModel.zero_width_active_tag
#print axioms OwnedAggregateSumModel.exact_active_projection
#print axioms OwnedAggregateSumModel.exact_interior_field
#print axioms OwnedAggregateSumModel.tag_distinguishes_zero_payloads
#print axioms OwnedAggregateSumModel.typed_match_selected
#print axioms OwnedAggregateSumModel.typed_match_wrong_variant
#print axioms OwnedAggregateSumModel.copy_snapshot
#print axioms OwnedAggregateSumModel.scalar_only_shape_exact
#print axioms OwnedAggregateSumModel.aggregate_equality_rejected
#print axioms OwnedAggregateSumModel.zero_array_equality_still_rejected
#print axioms OwnedAggregateSumModel.scalar_different_nominal_rejected
#print axioms OwnedAggregateSumModel.scalar_same_nominal_comparable
#print axioms OwnedAggregateSumModel.earlier_payload_snapshot
#print axioms OwnedAggregateSumModel.later_payload_observes_effects
