import Lean

/-! Independent structural specialization keys and fully initialized
inline bounded collection values. No parser, allocator, pointer, compiler
translation or universal generic source theorem is encoded here. -/
namespace ConstFunctionCollectionModel

inductive TypeKey where
  | scalar (tag : Nat)
  | nominal (declaration : Nat)
  | array (element : TypeKey) (length : Nat)
  deriving DecidableEq, Repr

structure Key where
  declaration : Nat
  types : List TypeKey
  capacities : List Nat
  deriving DecidableEq, Repr

inductive Family where
  | typeOnly
  | constFunction
  deriving DecidableEq, Repr

inductive Token where
  | ty (value : TypeKey)
  | cap (value : Nat)
  deriving DecidableEq, Repr

structure Encoded where
  family : Family
  declaration : Nat
  typeCount : Nat
  constCount : Nat
  args : List Token
  deriving DecidableEq, Repr

def encode (k : Key) : Encoded :=
  {family := if k.capacities.isEmpty then .typeOnly else .constFunction, declaration := k.declaration, typeCount := k.types.length, constCount := k.capacities.length, args := k.types.map Token.ty ++ k.capacities.map Token.cap}

def takeTypes (tokens : List Token) : List TypeKey :=
  tokens.filterMap (fun t => match t with | .ty v => some v | _ => none)

def takeCaps (tokens : List Token) : List Nat :=
  tokens.filterMap (fun t => match t with | .cap v => some v | _ => none)

def decode (e : Encoded) : Key :=
  {declaration := e.declaration, types := takeTypes e.args, capacities := takeCaps e.args}

theorem types_roundtrip (types : List TypeKey) :
    takeTypes (types.map Token.ty) = types := by
  induction types with
  | nil => rfl
  | cons t ts ih => simp [takeTypes] at ih ⊢; exact ih

theorem types_ignore_caps (caps : List Nat) :
    takeTypes (caps.map Token.cap) = [] := by
  induction caps with
  | nil => rfl
  | cons n ns ih => simp [takeTypes] at ih ⊢

theorem caps_roundtrip (caps : List Nat) :
    takeCaps (caps.map Token.cap) = caps := by
  induction caps with
  | nil => rfl
  | cons n ns ih => simp [takeCaps] at ih ⊢; exact ih

theorem caps_ignore_types (types : List TypeKey) :
    takeCaps (types.map Token.ty) = [] := by
  induction types with
  | nil => rfl
  | cons t ts ih => simp [takeCaps] at ih ⊢

theorem takeTypes_append (a b : List Token) :
    takeTypes (a ++ b) = takeTypes a ++ takeTypes b := by
  simp [takeTypes,List.filterMap_append]

theorem takeCaps_append (a b : List Token) :
    takeCaps (a ++ b) = takeCaps a ++ takeCaps b := by
  simp [takeCaps,List.filterMap_append]

theorem key_roundtrip (k : Key) : decode (encode k) = k := by
  cases k
  simp [decode,encode,takeTypes_append,takeCaps_append,
    types_roundtrip,types_ignore_caps,caps_roundtrip,caps_ignore_types]

theorem key_injective (a b : Key) (same : encode a = encode b) : a = b := by
  simpa [key_roundtrip] using congrArg decode same

theorem different_capacity (a b : Key) (different : a.capacities ≠ b.capacities) :
    encode a ≠ encode b := by
  intro same
  exact different (congrArg Key.capacities (key_injective a b same))

theorem different_type (a b : Key) (different : a.types ≠ b.types) :
    encode a ≠ encode b := by
  intro same
  exact different (congrArg Key.types (key_injective a b same))

theorem different_declaration (a b : Key) (different : a.declaration ≠ b.declaration) :
    encode a ≠ encode b := by
  intro same
  exact different (congrArg Key.declaration (key_injective a b same))

theorem family_separation (a b : Key) (old : a.capacities = [])
    (new : b.capacities ≠ []) : (encode a).family ≠ (encode b).family := by
  cases b with
  | mk decl ts caps =>
      cases caps with
      | nil => contradiction
      | cons c cs => simp [encode,old]

inductive Argument where
  | literal (n : Nat)
  | name (binder : Nat)
  deriving DecidableEq, Repr

def normalize (env : Nat → Option Nat) (arg : Argument) : Option Nat :=
  let v := match arg with | .literal n => some n | .name id => env id
  match v with
  | some n => if n ≤ 32 then some n else none
  | none => none

def resolveConst (binders globals : Nat → Option Nat) (name : Nat) : Option Nat :=
  match binders name with
  | some n => some n
  | none => globals name

theorem normalized_alias (env : Nat → Option Nat) (name n : Nat)
    (resolved : env name = some n) :
    normalize env (.name name) = normalize env (.literal n) := by
  simp [normalize,resolved]

theorem bounded_argument (env : Nat → Option Nat) (arg : Argument) (n : Nat)
    (valid : normalize env arg = some n) : n ≤ 32 := by
  cases arg with
  | literal m => simp [normalize] at valid; omega
  | name id =>
      cases h : env id with
      | none => simp [normalize,h] at valid
      | some m => simp [normalize,h] at valid; omega

theorem reject_large_literal (env : Nat → Option Nat) (n : Nat) (bad : 32 < n) :
    normalize env (.literal n) = none := by simp [normalize, Nat.not_le.mpr bad]

theorem scoped_binder (binders globals : Nat → Option Nat) (name n : Nat)
    (localBound : binders name = some n) :
    resolveConst binders globals name = some n := by simp [resolveConst,localBound]

theorem scoped_global (binders globals : Nat → Option Nat) (name : Nat)
    (absent : binders name = none) :
    resolveConst binders globals name = globals name := by simp [resolveConst,absent]

theorem forwarded_capacity (binders globals : Nat → Option Nat) (name n : Nat)
    (localBound : binders name = some n) (fit : n ≤ 32) :
    normalize (resolveConst binders globals) (.name name) = some n := by
  simp [normalize,resolveConst,localBound,fit]

-- Storage is fully initialized, including all inactive elements. No
-- default element or uninitialized-object model is needed.
def replace {A : Type} : List A → Nat → A → List A
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n+1, v => x :: replace xs n v

theorem replace_length {A : Type} (cells : List A) (i : Nat) (v : A) :
    (replace cells i v).length = cells.length := by
  induction cells generalizing i with
  | nil => rfl
  | cons x xs ih => cases i <;> simp [replace,ih]

theorem replace_exact {A : Type} (cells : List A) (i : Nat) (v : A)
    (bound : i < cells.length) : (replace cells i v)[i]? = some v := by
  induction cells generalizing i with
  | nil => simp at bound
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp [replace]
          exact ih i (by simp at bound; omega)

theorem replace_frame {A : Type} (cells : List A) (i j : Nat) (v : A)
    (different : j ≠ i) : (replace cells i v)[j]? = cells[j]? := by
  induction cells generalizing i j with
  | nil => rfl
  | cons x xs ih =>
      cases i <;> cases j <;> simp_all [replace]

theorem replace_prior_prefix {A : Type} (cells : List A) (i : Nat) (v : A) :
    (replace cells i v).take i = cells.take i := by
  induction cells generalizing i with
  | nil => simp [replace]
  | cons x xs ih => cases i <;> simp [replace,ih]

theorem replace_active_prefix {A : Type} (cells : List A) (i : Nat) (v : A)
    (bound : i < cells.length) :
    (replace cells i v).take (i+1) = cells.take i ++ [v] := by
  induction cells generalizing i with
  | nil => simp at bound
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i =>
          have fit : i < xs.length := by simp at bound; omega
          simp [replace,List.take_succ_cons,ih i fit]

structure VecValue (A : Type) where
  cells : List A
  used : Nat

def Valid {A : Type} (v : VecValue A) : Prop := v.used ≤ v.cells.length

def active {A : Type} (v : VecValue A) : List A := v.cells.take v.used

def tryPush {A : Type} (v : VecValue A) (item : A) : VecValue A :=
  if v.used < v.cells.length then
    {cells := replace v.cells v.used item, used := v.used+1}
  else v

def dropLast {A : Type} (v : VecValue A) : VecValue A :=
  if 0 < v.used then {v with used := v.used-1} else v

def peek {A : Type} (v : VecValue A) (index : Nat) : Option A :=
  if index < v.used then v.cells[index]? else none

theorem push_full_identity {A : Type} (v : VecValue A) (item : A)
    (full : v.used = v.cells.length) : tryPush v item = v := by simp [tryPush,full]

theorem push_growth {A : Type} (v : VecValue A) (item : A)
    (spare : v.used < v.cells.length) :
    (tryPush v item).used = v.used+1 ∧ (tryPush v item).cells.length = v.cells.length := by
  simp [tryPush,spare,replace_length]

theorem push_valid {A : Type} (v : VecValue A) (item : A) (valid : Valid v) :
    Valid (tryPush v item) := by
  by_cases spare : v.used < v.cells.length
  · simp [Valid,tryPush,spare,replace_length]; omega
  · simpa [tryPush,spare] using valid

theorem push_element {A : Type} (v : VecValue A) (item : A)
    (spare : v.used < v.cells.length) :
    (tryPush v item).cells[v.used]? = some item := by
  simp [tryPush,spare,replace_exact _ _ _ spare]

theorem push_other_cells {A : Type} (v : VecValue A) (item : A) (i : Nat)
    (different : i ≠ v.used) : (tryPush v item).cells[i]? = v.cells[i]? := by
  by_cases spare : v.used < v.cells.length
  · simp [tryPush,spare,replace_frame _ _ _ _ different]
  · simp [tryPush,spare]

theorem push_prefix {A : Type} (v : VecValue A) (item : A)
    (spare : v.used < v.cells.length) : active (tryPush v item) = active v ++ [item] := by
  simp [active,tryPush,spare,replace_active_prefix _ _ _ spare]

theorem push_zero {A : Type} (item : A) :
    tryPush (⟨[],0⟩ : VecValue A) item = ⟨[],0⟩ := rfl

theorem drop_cells {A : Type} (v : VecValue A) : (dropLast v).cells = v.cells := by
  unfold dropLast
  split <;> rfl

theorem drop_empty {A : Type} (v : VecValue A) (empty : v.used = 0) :
    dropLast v = v := by simp [dropLast,empty]

theorem drop_count {A : Type} (v : VecValue A) :
    (dropLast v).used = v.used-1 := by
  unfold dropLast
  split
  · rfl
  · simp_all

theorem drop_valid {A : Type} (v : VecValue A) (valid : Valid v) :
    Valid (dropLast v) := by
  unfold Valid at *
  rw [drop_count,drop_cells]
  omega

theorem peek_inactive {A : Type} (v : VecValue A) (i : Nat) (inactive : v.used ≤ i) :
    peek v i = none := by simp [peek,Nat.not_lt.mpr inactive]

theorem existing_element {A : Type} (cells : List A) (i : Nat)
    (fit : i < cells.length) : ∃ item, cells[i]? = some item := by
  induction cells generalizing i with
  | nil => simp at fit
  | cons x xs ih =>
      cases i with
      | zero => exact ⟨x,rfl⟩
      | succ i =>
          have bound : i < xs.length := by simp at fit; omega
          obtain ⟨item,h⟩ := ih i bound
          exact ⟨item,by simpa using h⟩

theorem peek_active {A : Type} (v : VecValue A) (i : Nat)
    (valid : Valid v) (activeIndex : i < v.used) :
    ∃ item, peek v i = some item ∧ v.cells[i]? = some item := by
  unfold Valid at valid
  have fit : i < v.cells.length := by omega
  obtain ⟨item,h⟩ := existing_element v.cells i fit
  exact ⟨item,by simp [peek,activeIndex,h],h⟩

theorem push_then_drop {A : Type} (v : VecValue A) (item : A)
    (spare : v.used < v.cells.length) :
    active (dropLast (tryPush v item)) = active v := by
  unfold active
  rw [drop_count,drop_cells,(push_growth v item spare).1]
  simp [tryPush,spare,replace_prior_prefix]

#print axioms types_roundtrip
#print axioms types_ignore_caps
#print axioms caps_roundtrip
#print axioms caps_ignore_types
#print axioms takeTypes_append
#print axioms takeCaps_append
#print axioms key_roundtrip
#print axioms key_injective
#print axioms different_capacity
#print axioms different_type
#print axioms different_declaration
#print axioms family_separation
#print axioms normalized_alias
#print axioms bounded_argument
#print axioms reject_large_literal
#print axioms scoped_binder
#print axioms scoped_global
#print axioms forwarded_capacity
#print axioms replace_length
#print axioms replace_exact
#print axioms replace_frame
#print axioms replace_prior_prefix
#print axioms replace_active_prefix
#print axioms push_full_identity
#print axioms push_growth
#print axioms push_valid
#print axioms push_element
#print axioms push_other_cells
#print axioms push_prefix
#print axioms push_zero
#print axioms drop_cells
#print axioms drop_empty
#print axioms drop_count
#print axioms drop_valid
#print axioms peek_inactive
#print axioms existing_element
#print axioms peek_active
#print axioms push_then_drop

end ConstFunctionCollectionModel
