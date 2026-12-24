import Lean

/-! Independent generic sum specialization and canonical layout model.
    The type parameters stand for concrete scalar payload types admitted
    by Rable. Explicit defaults model canonical inactive machine slots;
    the model does not itself verify the Rust scalar codecs or compiler. -/
namespace GenericSumModel

inductive Scalar where
  | i8 | i16 | i32 | i64 | u8 | u16 | u32 | u64 | bool
  deriving DecidableEq, Repr

structure Template where
  modulePath : List String
  name : String
  arity : Nat
  deriving DecidableEq, Repr

structure InstanceId where
  template : Template
  arguments : List Scalar
  deriving DecidableEq, Repr

def specialize (id : Template) (args : List Scalar) : Option InstanceId :=
  if args.length = id.arity then some ⟨id,args⟩ else none

theorem specialization_exact (t : Template) (a : List Scalar) (x : InstanceId)
    (h : specialize t a = some x) :
    x.template = t ∧ x.arguments = a ∧ a.length = t.arity := by
  by_cases arity : a.length = t.arity
  · have same : (⟨t,a⟩ : InstanceId) = x := by simpa [specialize,arity] using h
    subst x
    exact ⟨rfl,rfl,arity⟩
  · simp [specialize,arity] at h

theorem wrong_arity_rejected (t : Template) (a : List Scalar)
    (h : a.length ≠ t.arity) : specialize t a = none := by simp [specialize,h]

theorem successful_specialization_injective (t u : Template) (a b : List Scalar)
    (x : InstanceId) (ha : specialize t a = some x) (hb : specialize u b = some x) :
    t = u ∧ a = b := by
  have ea := specialization_exact t a x ha
  have eb := specialization_exact u b x hb
  exact ⟨ea.1.symm.trans eb.1,ea.2.1.symm.trans eb.2.1⟩

theorem distinct_type_arguments (t : Template) (a b : List Scalar)
    (distinct : a ≠ b) (ha : a.length = t.arity) (hb : b.length = t.arity) :
    specialize t a ≠ specialize t b := by
  intro same
  have exactIds : (⟨t,a⟩ : InstanceId) = ⟨t,b⟩ := by
    simpa [specialize,ha,hb] using same
  exact distinct (congrArg InstanceId.arguments exactIds)

-- Layout words alone are not nominal identity. Each admitted scalar payload
-- is one private ABI word; a widened result can have the same count.
def resultTemplate : Template := ⟨["core"],"Result",2⟩
def optionTemplate : Template := ⟨["core"],"Option",1⟩
def layoutWords (payloads : List Scalar) : Nat := 1 + payloads.length

theorem equal_width_distinct_nominal_results :
    layoutWords [.i8,.bool] = layoutWords [.u8,.bool] ∧
    specialize resultTemplate [.i8,.bool] ≠ specialize resultTemplate [.u8,.bool] := by decide

theorem ordered_arguments_preserve_type_identity :
    specialize resultTemplate [.i64,.bool] ≠ specialize resultTemplate [.bool,.i64] := by decide

theorem same_template_name_different_module :
    specialize ⟨["a"],"Option",1⟩ [.i64] ≠ specialize ⟨["b"],"Option",1⟩ [.i64] := by decide

-- Parametric, typed success/error and optional values.
inductive GResult (A E : Type) where
  | ok : A → GResult A E
  | err : E → GResult A E
  deriving DecidableEq, Repr

inductive GOption (A : Type) where
  | none
  | some : A → GOption A
  deriving DecidableEq, Repr

structure ResultSlots (A E : Type) where
  tag : Nat
  successful : A
  failure : E
  deriving DecidableEq, Repr

structure OptionSlots (A : Type) where
  tag : Nat
  value : A
  deriving DecidableEq, Repr

def encodeResult {A E : Type} (zeroA : A) (zeroE : E) : GResult A E → ResultSlots A E
  | .ok a => ⟨0,a,zeroE⟩
  | .err e => ⟨1,zeroA,e⟩

def decodeResult {A E : Type} [DecidableEq A] [DecidableEq E]
    (zeroA : A) (zeroE : E) (x : ResultSlots A E) : Option (GResult A E) :=
  if x.tag = 0 ∧ x.failure = zeroE then some (.ok x.successful)
  else if x.tag = 1 ∧ x.successful = zeroA then some (.err x.failure)
  else none

def encodeOption {A : Type} (zero : A) : GOption A → OptionSlots A
  | .none => ⟨0,zero⟩
  | .some a => ⟨1,a⟩

def decodeOption {A : Type} [DecidableEq A] (zero : A) (x : OptionSlots A) : Option (GOption A) :=
  if x.tag = 0 ∧ x.value = zero then some .none
  else if x.tag = 1 then some (.some x.value)
  else none

theorem result_roundtrip {A E : Type} [DecidableEq A] [DecidableEq E]
    (za : A) (ze : E) (r : GResult A E) :
    decodeResult za ze (encodeResult za ze r) = some r := by cases r <;> simp [encodeResult,decodeResult]

theorem option_roundtrip {A : Type} [DecidableEq A] (z : A) (r : GOption A) :
    decodeOption z (encodeOption z r) = some r := by cases r <;> simp [encodeOption,decodeOption]

theorem result_encoding_injective {A E : Type} [DecidableEq A] [DecidableEq E]
    (za : A) (ze : E) (r s : GResult A E)
    (h : encodeResult za ze r = encodeResult za ze s) : r = s := by
  simpa only [result_roundtrip,Option.some.injEq] using congrArg (decodeResult za ze) h

theorem option_encoding_injective {A : Type} [DecidableEq A] (z : A)
    (r s : GOption A) (h : encodeOption z r = encodeOption z s) : r = s := by
  simpa only [option_roundtrip,Option.some.injEq] using congrArg (decodeOption z) h

-- The converse shows that any successfully decoded physical representation
-- is canonical, not just that compiler-produced values can round-trip.
theorem successful_result_decode_is_canonical {A E : Type} [DecidableEq A] [DecidableEq E]
    (za : A) (ze : E) (x : ResultSlots A E) (r : GResult A E)
    (h : decodeResult za ze x = some r) : encodeResult za ze r = x := by
  cases x with
  | mk tag a e =>
    by_cases ok : tag = 0 ∧ e = ze
    · simp [decodeResult,ok] at h
      subst r
      simp [encodeResult,ok.1,ok.2]
    · by_cases err : tag = 1 ∧ a = za
      · simp [decodeResult,ok,err] at h
        subst r
        simp [encodeResult,err.1,err.2]
      · simp [decodeResult,ok,err] at h

theorem successful_option_decode_is_canonical {A : Type} [DecidableEq A]
    (z : A) (x : OptionSlots A) (r : GOption A)
    (h : decodeOption z x = some r) : encodeOption z r = x := by
  cases x with
  | mk tag value =>
    by_cases empty : tag = 0 ∧ value = z
    · simp [decodeOption,empty] at h
      subst r
      simp [encodeOption,empty.1,empty.2]
    · by_cases present : tag = 1
      · simp [decodeOption,empty,present] at h
        subst r
        simp [encodeOption,present]
      · simp [decodeOption,empty,present] at h

theorem success_exact_active_inactive {A E : Type} (za a : A) (ze : E) :
    (encodeResult za ze (.ok a)).tag = 0 ∧
    (encodeResult za ze (.ok a)).successful = a ∧
    (encodeResult za ze (.ok a)).failure = ze := ⟨rfl,rfl,rfl⟩

theorem error_exact_active_inactive {A E : Type} (za : A) (ze e : E) :
    (encodeResult za ze (.err e)).tag = 1 ∧
    (encodeResult za ze (.err e)).failure = e ∧
    (encodeResult za ze (.err e)).successful = za := ⟨rfl,rfl,rfl⟩

theorem empty_option_canonical {A : Type} (z : A) :
    (encodeOption z .none).tag = 0 ∧ (encodeOption z .none).value = z := ⟨rfl,rfl⟩

theorem present_option_exact {A : Type} (z a : A) :
    (encodeOption z (.some a)).tag = 1 ∧ (encodeOption z (.some a)).value = a :=
  ⟨rfl,rfl⟩

theorem result_tags_disjoint {A E : Type} (za a : A) (ze e : E) :
    (encodeResult za ze (.ok a)).tag ≠ (encodeResult za ze (.err e)).tag := by simp [encodeResult]

theorem result_tag_exhaustive {A E : Type} (za : A) (ze : E) (r : GResult A E) :
    (encodeResult za ze r).tag = 0 ∨ (encodeResult za ze r).tag = 1 := by cases r <;> simp [encodeResult]

theorem option_tag_exhaustive {A : Type} (z : A) (r : GOption A) :
    (encodeOption z r).tag = 0 ∨ (encodeOption z r).tag = 1 := by cases r <;> simp [encodeOption]

theorem invalid_result_tag_rejected {A E : Type} [DecidableEq A] [DecidableEq E]
    (za : A) (ze : E) (x : ResultSlots A E) (h : 2 ≤ x.tag) :
    decodeResult za ze x = none := by
  have h0 : x.tag ≠ 0 := by omega
  have h1 : x.tag ≠ 1 := by omega
  simp [decodeResult,h0,h1]

theorem invalid_inactive_success_rejected {A E : Type} [DecidableEq A] [DecidableEq E]
    (za a : A) (ze e : E) (h : e ≠ ze) :
    decodeResult za ze ⟨0,a,e⟩ = none := by simp [decodeResult,h]

theorem invalid_inactive_error_rejected {A E : Type} [DecidableEq A] [DecidableEq E]
    (za a : A) (ze e : E) (h : a ≠ za) :
    decodeResult za ze ⟨1,a,e⟩ = none := by simp [decodeResult,h]

theorem invalid_empty_option_rejected {A : Type} [DecidableEq A] (z a : A)
    (h : a ≠ z) : decodeOption z ⟨0,a⟩ = none := by simp [decodeOption,h]

-- Projection requires the active tag, including when the inactive slot
-- happens to equal a plausible payload; no bit-pattern guess is allowed.
def okPayload {A E : Type} (r : GResult A E) : Option A :=
  match r with | .ok a => some a | .err _ => none
def errPayload {A E : Type} (r : GResult A E) : Option E :=
  match r with | .ok _ => none | .err e => some e
def somePayload {A : Type} (r : GOption A) : Option A :=
  match r with | .none => none | .some a => some a

theorem ok_projection_exact {A E : Type} (a : A) (e : E) :
    okPayload (.ok a : GResult A E) = some a ∧ okPayload (.err e : GResult A E) = none :=
  ⟨rfl,rfl⟩
theorem err_projection_exact {A E : Type} (a : A) (e : E) :
    errPayload (.err e : GResult A E) = some e ∧ errPayload (.ok a : GResult A E) = none :=
  ⟨rfl,rfl⟩
theorem option_projection_exact {A : Type} (a : A) :
    somePayload (.some a) = some a ∧ somePayload (.none : GOption A) = none := ⟨rfl,rfl⟩

def matchResult {A E B : Type} (ok : A → B) (err : E → B) : GResult A E → B
  | .ok a => ok a
  | .err e => err e
def matchOption {A B : Type} (empty : B) (present : A → B) : GOption A → B
  | .none => empty
  | .some a => present a

theorem result_match_exhaustive {A E B : Type} (ok : A → B) (err : E → B)
    (r : GResult A E) :
    (∃ a, r = .ok a ∧ matchResult ok err r = ok a) ∨
    (∃ e, r = .err e ∧ matchResult ok err r = err e) := by
  cases r with
  | ok a => exact Or.inl ⟨a,rfl,rfl⟩
  | err e => exact Or.inr ⟨e,rfl,rfl⟩

theorem option_match_exhaustive {A B : Type} (empty : B) (present : A → B)
    (r : GOption A) :
    (r = .none ∧ matchOption empty present r = empty) ∨
    (∃ a, r = .some a ∧ matchOption empty present r = present a) := by
  cases r with
  | none => exact Or.inl ⟨rfl,rfl⟩
  | some a => exact Or.inr ⟨a,rfl,rfl⟩

-- Flattened two-variant layout: private tag at slot zero and disjoint
-- payload ranges after it. This extends to arbitrary finite widths as a
-- mathematical lemma, not an implementation claim for recursive payloads.
def leftOffset (i : Nat) : Nat := 1+i
def rightOffset (leftWidth j : Nat) : Nat := 1+leftWidth+j
def totalWords (leftWidth rightWidth : Nat) : Nat := 1+leftWidth+rightWidth

theorem left_slot_in_bounds (a b i : Nat) (h : i<a) :
    0 < leftOffset i ∧ leftOffset i < totalWords a b := by
  unfold leftOffset totalWords
  omega

theorem right_slot_in_bounds (a b j : Nat) (h : j<b) :
    0 < rightOffset a j ∧ rightOffset a j < totalWords a b := by
  unfold rightOffset totalWords
  omega

theorem variant_slots_disjoint (a i j : Nat) (h : i<a) :
    leftOffset i < rightOffset a j := by unfold leftOffset rightOffset; omega

theorem zero_field_variant_no_slot (i : Nat) : ¬ i<0 := by omega

-- Case-level independent contracts corresponding to the example APIs.
def checkedBump (x : Int) : GResult Int Bool :=
  if 0 ≤ x ∧ x < 100 then .ok (x+1) else .err false

theorem bounded_success (x : Int) (h : 0 ≤ x ∧ x < 100) :
    checkedBump x = .ok (x+1) := by simp [checkedBump,h]

theorem bounded_error (x : Int) (h : ¬ (0 ≤ x ∧ x < 100)) :
    checkedBump x = .err false := by simp [checkedBump,h]

def lookup {A : Type} (a : List A) (index : Nat) : GOption A :=
  match a[index]? with | none => .none | some x => .some x

theorem lookup_success {A : Type} (a : List A) (index : Nat) (v : A)
    (h : a[index]? = some v) : lookup a index = .some v := by simp [lookup,h]
theorem lookup_error {A : Type} (a : List A) (index : Nat)
    (h : a[index]? = none) : lookup a index = .none := by simp [lookup,h]

theorem api_fixture :
    matchResult id (fun _ => 0) (checkedBump 39) +
    matchOption 0 id (lookup ([1,2] : List Int) 1) = 42 := by decide

theorem invalid_payload_contract_witness :
    ∃ r : GResult Int Bool, okPayload r = some 7 ∧ okPayload r ≠ some 8 :=
  ⟨.ok 7,rfl,by decide⟩

#print axioms specialization_exact
#print axioms wrong_arity_rejected
#print axioms successful_specialization_injective
#print axioms distinct_type_arguments
#print axioms equal_width_distinct_nominal_results
#print axioms ordered_arguments_preserve_type_identity
#print axioms same_template_name_different_module
#print axioms result_roundtrip
#print axioms option_roundtrip
#print axioms result_encoding_injective
#print axioms option_encoding_injective
#print axioms successful_result_decode_is_canonical
#print axioms successful_option_decode_is_canonical
#print axioms success_exact_active_inactive
#print axioms error_exact_active_inactive
#print axioms empty_option_canonical
#print axioms present_option_exact
#print axioms result_tags_disjoint
#print axioms result_tag_exhaustive
#print axioms option_tag_exhaustive
#print axioms invalid_result_tag_rejected
#print axioms invalid_inactive_success_rejected
#print axioms invalid_inactive_error_rejected
#print axioms invalid_empty_option_rejected
#print axioms ok_projection_exact
#print axioms err_projection_exact
#print axioms option_projection_exact
#print axioms result_match_exhaustive
#print axioms option_match_exhaustive
#print axioms left_slot_in_bounds
#print axioms right_slot_in_bounds
#print axioms variant_slots_disjoint
#print axioms zero_field_variant_no_slot
#print axioms bounded_success
#print axioms bounded_error
#print axioms lookup_success
#print axioms lookup_error
#print axioms api_fixture
#print axioms invalid_payload_contract_witness

end GenericSumModel
