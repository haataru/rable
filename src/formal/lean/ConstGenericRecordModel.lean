import Lean

/-! Independent structural identity and owned word-count model for concrete
const-generic records. The framed token encoding abstracts the production
decimal/UTF-8 spelling; it is not a proof of the Rust mangler implementation. -/
namespace ConstGenericRecordModel

inductive ScalarType where
  | i8 | i16 | i32 | i64 | u8 | u16 | u32 | u64 | bool
  deriving DecidableEq, Repr

inductive Constant where
  | unsigned64 (n : Nat)
  | signed64 (n : Int)
  | boolean (b : Bool)
  deriving DecidableEq, Repr

inductive ConstArgument where
  | literal (n : Nat)
  | named (id : Nat)
  deriving DecidableEq, Repr

def bounded (n : Nat) : Option Nat := if n ≤ 32 then some n else none

def normalize (env : Nat → Option Constant) : ConstArgument → Option Nat
  | .literal n => bounded n
  | .named i => match env i with
    | some (.unsigned64 n) => bounded n
    | _ => none

theorem bounded_exact {n cap} : bounded n = some cap ↔ n ≤ 32 ∧ n=cap := by
  unfold bounded
  by_cases h : n ≤ 32 <;> simp [h]

theorem normalized_literal_exact {env n cap} :
    normalize env (.literal n) = some cap ↔ n ≤ 32 ∧ n=cap := bounded_exact

theorem normalized_name_exact {env id n cap}
    (h : env id = some (.unsigned64 n)) :
    normalize env (.named id) = some cap ↔ n ≤ 32 ∧ n=cap := by
  simp [normalize,h,bounded_exact]

theorem normalized_alias_literal (env : Nat → Option Constant) {id n}
    (h : env id = some (.unsigned64 n)) :
    normalize env (.named id) = normalize env (.literal n) := by simp [normalize,h]

theorem equal_named_capacity (env : Nat → Option Constant) {a b}
    (h : env a = env b) : normalize env (.named a) = normalize env (.named b) := by
  simp [normalize,h]

theorem signed_capacity_reject {env id n} (h : env id = some (.signed64 n)) :
    normalize env (.named id) = none := by simp [normalize,h]

theorem boolean_capacity_reject {env id b} (h : env id = some (.boolean b)) :
    normalize env (.named id) = none := by simp [normalize,h]

theorem unknown_capacity_reject {env id} (h : env id = none) :
    normalize env (.named id) = none := by simp [normalize,h]

theorem oversize_capacity_reject {env n} (h : 32 < n) :
    normalize env (.literal n) = none := by
  have hn : ¬ n ≤ 32 := by omega
  simp [normalize,bounded,hn]

theorem zero_and_max_capacity :
    bounded 0=some 0 ∧ bounded 32=some 32 ∧ bounded 33=none := by decide

inductive Arg where
  | scalar (ty : ScalarType)
  | capacity (n : Nat)
  deriving DecidableEq, Repr

structure Key where
  declaration : List UInt8
  arguments : List Arg
  deriving DecidableEq, Repr

inductive Token where
  | nameLength (n : Nat)
  | nameByte (b : UInt8)
  | arity (n : Nat)
  | typeArg (t : ScalarType)
  | constArg (n : Nat)
  deriving DecidableEq, Repr

def encodeArg : Arg → Token
  | .scalar t => .typeArg t
  | .capacity n => .constArg n

def encodeKey (k : Key) : List Token :=
  .nameLength k.declaration.length ::
    (k.declaration.map Token.nameByte ++ (.arity k.arguments.length :: k.arguments.map encodeArg))

theorem argument_encoding_injective {a b : Arg} (h : encodeArg a = encodeArg b) : a=b := by
  cases a <;> cases b <;> simp_all [encodeArg]

theorem type_const_tags_distinct (s : ScalarType) (n : Nat) :
    encodeArg (.scalar s) ≠ encodeArg (.capacity n) := by simp [encodeArg]

theorem structural_encoding_injective {a b : Key} (h : encodeKey a = encodeKey b) : a=b := by
  cases a with
  | mk an aa =>
    cases b with
    | mk bn ba =>
      simp only [encodeKey,List.cons.injEq,Token.nameLength.injEq] at h
      have hl : (an.map Token.nameByte).length = (bn.map Token.nameByte).length := by simp [h.1]
      obtain ⟨hn,ha⟩ := List.append_inj h.2 hl
      have hnames := (List.map_inj_right (f := Token.nameByte)
        (fun x y hx => Token.nameByte.inj hx)).mp hn
      have hargs : aa=ba :=
        (List.map_inj_right (f := encodeArg) (fun _ _ hx => argument_encoding_injective hx)).mp
          (List.cons.inj ha).2
      subst bn ba
      rfl

theorem distinct_key_different_encoding {a b : Key} (h : a ≠ b) :
    encodeKey a ≠ encodeKey b := fun he => h (structural_encoding_injective he)

def specialize (decl : List UInt8) (types : List ScalarType) (caps : List Nat) : Key :=
  ⟨decl,types.map Arg.scalar++caps.map Arg.capacity⟩

theorem equal_capacity_alias_key (env : Nat → Option Constant) {id n cap}
    (h : env id = some (.unsigned64 n)) (hc : normalize env (.named id)=some cap)
    (decl : List UInt8) (types : List ScalarType) :
    specialize decl types [cap] = specialize decl types [n] := by
  have hn := (normalized_name_exact h).mp hc
  rw [← hn.2]

theorem different_capacity_distinct_key (decl : List UInt8) (types : List ScalarType)
    {n m : Nat} (h : n ≠ m) : specialize decl types [n] ≠ specialize decl types [m] := by
  intro he
  have ha := congrArg Key.arguments he
  exact h (Arg.capacity.inj (List.cons.inj (List.append_cancel_left ha)).1)

theorem phantom_capacity_distinct_encoding (decl : List UInt8) (types : List ScalarType)
    {n m : Nat} (h : n ≠ m) :
    encodeKey (specialize decl types [n]) ≠ encodeKey (specialize decl types [m]) :=
  distinct_key_different_encoding (different_capacity_distinct_key decl types h)

theorem capacity_argument_order_matters (decl : List UInt8) (types : List ScalarType)
    {n m : Nat} (h : n ≠ m) :
    specialize decl types [n,m] ≠ specialize decl types [m,n] := by
  intro he
  have ha := congrArg Key.arguments he
  exact h (Arg.capacity.inj (List.cons.inj (List.append_cancel_left ha)).1)

theorem same_capacity_different_type (decl : List UInt8) (n : Nat)
    {a b : ScalarType} (h : a ≠ b) : specialize decl [a] [n] ≠ specialize decl [b] [n] := by
  intro he
  exact h (Arg.scalar.inj (List.cons.inj (congrArg Key.arguments he)).1)

theorem same_args_different_declaration {a b : List UInt8} (h : a ≠ b)
    (types : List ScalarType) (caps : List Nat) :
    specialize a types caps ≠ specialize b types caps := fun he => h (congrArg Key.declaration he)

-- Each specialization uses capacity only in compile-time multiplicity.
-- Validate types and capacities even if the resulting array is empty.
structure Layout where
  prefixWords : Nat
  elementWords : Nat
  capacity : Nat
  suffixWords : Nat

def Layout.words (l : Layout) : Nat :=
  l.prefixWords + l.elementWords*l.capacity + l.suffixWords

def validLayout (l : Layout) : Prop :=
  0 < l.elementWords ∧ l.capacity ≤ 32 ∧ 0 < l.words ∧ l.words ≤ 32

theorem zero_capacity_validates_leaf {l} (h : validLayout l) : 0 < l.elementWords := h.1

theorem zero_capacity_layout (l : Layout) (h : l.capacity=0) :
    l.words=l.prefixWords+l.suffixWords := by simp [Layout.words,h]

theorem empty_only_record_reject (l : Layout)
    (hp : l.prefixWords=0) (hn : l.capacity=0) (hs : l.suffixWords=0) :
    ¬ validLayout l := by simp [validLayout,Layout.words,hp,hn,hs]

theorem phantom_capacity_bound (caps : List Nat) (h : ∀ n, n ∈ caps → n ≤ 32)
    {n} (hn : n ∈ caps) : n ≤ 32 := h n hn

theorem zero_length_has_no_index (l : Layout) (h : l.capacity=0) :
    ¬ Nonempty (Fin l.capacity) := by
  rintro ⟨i⟩
  have hi := i.isLt
  omega

theorem relative_word_bound (l : Layout) (i : Fin l.capacity) (j : Fin l.elementWords) :
    l.prefixWords+i.val*l.elementWords+j.val < l.words := by
  have hi := Nat.mul_le_mul_right l.elementWords (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hi
  unfold Layout.words
  rw [Nat.mul_comm l.elementWords l.capacity]
  have hj := j.isLt
  omega

theorem total_word_bound (l : Layout) (h : validLayout l)
    (i : Fin l.capacity) (j : Fin l.elementWords) :
    l.prefixWords+i.val*l.elementWords+j.val < 32 :=
  Nat.lt_of_lt_of_le (relative_word_bound l i j) h.2.2.2

-- Runtime encoding consists only of concrete cells and existing field values.
-- The capacity is a parameter witnessing the length, not an encoded word.
def encodedRuntime (cells : List (List Int)) (prefixFields suffixFields : List Int) : List Int :=
  prefixFields ++ cells.flatten ++ suffixFields

theorem flatten_uniform_length (cells : List (List Int)) (stride : Nat)
    (h : ∀ cell, cell ∈ cells → cell.length = stride) :
    cells.flatten.length = cells.length*stride := by
  induction cells with
  | nil => simp
  | cons cell rest ih =>
    have hc := h cell (by simp)
    have ht := ih (fun c hm => h c (by simp [hm]))
    simp [hc,ht,Nat.succ_mul,Nat.add_comm]

theorem runtime_words_exact {l : Layout} (cells : List (List Int))
    (prefixFields suffixFields : List Int)
    (hn : cells.length=l.capacity)
    (hs : ∀ cell, cell ∈ cells → cell.length=l.elementWords)
    (hp : prefixFields.length=l.prefixWords) (ht : suffixFields.length=l.suffixWords) :
    (encodedRuntime cells prefixFields suffixFields).length=l.words := by
  simp [encodedRuntime,flatten_uniform_length cells l.elementWords hs,hn,hp,ht,Layout.words,
    Nat.mul_comm l.capacity l.elementWords,Nat.add_assoc]

theorem empty_runtime_no_capacity_slot (prefixFields suffixFields : List Int) :
    encodedRuntime [] prefixFields suffixFields=prefixFields++suffixFields := by simp [encodedRuntime]

theorem phantom_capacity_no_runtime_slot (marker : Int) :
    ∀ _n : Nat, encodedRuntime [] [] [marker]=[marker] := fun _ => rfl

def abiWords (arguments : List Nat) (returnsAggregate : Bool) : Nat :=
  arguments.sum+(if returnsAggregate then 1 else 0)

theorem abi_hidden_word (args : List Nat) :
    abiWords args true=abiWords args false+1 := by simp [abiWords]

theorem abi_exact_boundaries :
    abiWords [32] false=32 ∧ abiWords [31] true=32 ∧
    32 < abiWords [32] true := by decide

def writeCell {capacity : Nat} (before : Fin capacity → Int) (i : Fin capacity)
    (value : Int) : Fin capacity → Int := fun j => if i=j then value else before j

theorem exact_replacement {capacity} (before : Fin capacity → Int) (i : Fin capacity) (v : Int) :
    writeCell before i v i = v := by simp [writeCell]

theorem untouched_cell {capacity} (before : Fin capacity → Int)
    (i j : Fin capacity) (v : Int) (h : j ≠ i) :
    writeCell before i v j = before j := by simp [writeCell,Ne.symm h]

theorem old_snapshot {capacity} (before : Fin capacity → Int) (i : Fin capacity) (v : Int) :
    let old := before
    let current := writeCell before i v
    old i=before i ∧ current i=v := ⟨rfl,exact_replacement before i v⟩

end ConstGenericRecordModel
#print axioms ConstGenericRecordModel.bounded_exact
#print axioms ConstGenericRecordModel.normalized_literal_exact
#print axioms ConstGenericRecordModel.normalized_name_exact
#print axioms ConstGenericRecordModel.normalized_alias_literal
#print axioms ConstGenericRecordModel.equal_named_capacity
#print axioms ConstGenericRecordModel.signed_capacity_reject
#print axioms ConstGenericRecordModel.boolean_capacity_reject
#print axioms ConstGenericRecordModel.unknown_capacity_reject
#print axioms ConstGenericRecordModel.oversize_capacity_reject
#print axioms ConstGenericRecordModel.zero_and_max_capacity
#print axioms ConstGenericRecordModel.argument_encoding_injective
#print axioms ConstGenericRecordModel.type_const_tags_distinct
#print axioms ConstGenericRecordModel.structural_encoding_injective
#print axioms ConstGenericRecordModel.distinct_key_different_encoding
#print axioms ConstGenericRecordModel.equal_capacity_alias_key
#print axioms ConstGenericRecordModel.different_capacity_distinct_key
#print axioms ConstGenericRecordModel.phantom_capacity_distinct_encoding
#print axioms ConstGenericRecordModel.capacity_argument_order_matters
#print axioms ConstGenericRecordModel.same_capacity_different_type
#print axioms ConstGenericRecordModel.same_args_different_declaration
#print axioms ConstGenericRecordModel.zero_capacity_validates_leaf
#print axioms ConstGenericRecordModel.zero_capacity_layout
#print axioms ConstGenericRecordModel.empty_only_record_reject
#print axioms ConstGenericRecordModel.phantom_capacity_bound
#print axioms ConstGenericRecordModel.zero_length_has_no_index
#print axioms ConstGenericRecordModel.relative_word_bound
#print axioms ConstGenericRecordModel.total_word_bound
#print axioms ConstGenericRecordModel.flatten_uniform_length
#print axioms ConstGenericRecordModel.runtime_words_exact
#print axioms ConstGenericRecordModel.empty_runtime_no_capacity_slot
#print axioms ConstGenericRecordModel.phantom_capacity_no_runtime_slot
#print axioms ConstGenericRecordModel.abi_hidden_word
#print axioms ConstGenericRecordModel.abi_exact_boundaries
#print axioms ConstGenericRecordModel.exact_replacement
#print axioms ConstGenericRecordModel.untouched_cell
#print axioms ConstGenericRecordModel.old_snapshot
