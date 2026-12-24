import Lean

/-! Independent finite checked constant model. Expressions are already typed and
names already resolved; this models their mathematical evaluation, not the Rust
parser, graph traversal, compiler layout implementation, or proof admission. -/
namespace TypedConstantModel

inductive Width where
  | i8 | i16 | i32 | i64 | u8 | u16 | u32 | u64
  deriving DecidableEq, Repr

def bits : Width → Nat
  | .i8 | .u8 => 8
  | .i16 | .u16 => 16
  | .i32 | .u32 => 32
  | .i64 | .u64 => 64

def signed : Width → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | _ => false

def lower (w : Width) : Int :=
  if signed w then -(2 ^ (bits w - 1)) else 0

def upper (w : Width) : Int :=
  if signed w then 2 ^ (bits w - 1) - 1 else 2 ^ bits w - 1

def fits (w : Width) (n : Int) : Prop := lower w ≤ n ∧ n ≤ upper w

inductive Scalar where
  | int (w : Width) (n : Int)
  | bool (b : Bool)
  deriving DecidableEq, Repr

def checked (w : Width) (n : Int) : Option Scalar :=
  if lower w ≤ n ∧ n ≤ upper w then some (.int w n) else none

theorem checked_exact {w v n} :
    checked w n = some v ↔ fits w n ∧ v = Scalar.int w n := by
  unfold checked fits
  by_cases h : lower w ≤ n ∧ n ≤ upper w <;> simp [h, eq_comm]

theorem checked_reject {w n} :
    checked w n = none ↔ ¬ fits w n := by
  unfold checked fits
  by_cases h : lower w ≤ n ∧ n ≤ upper w <;> simp [h]

theorem no_implicit_width {w w' n} (h : checked w n = some (.int w' n)) : w = w' := by
  have he := (checked_exact.mp h).2
  exact (Scalar.int.inj he).1.symm

def cast (target : Width) : Scalar → Option Scalar
  | .int _ n => checked target n
  | .bool _ => none

theorem cast_preserves_value {w w' n v} :
    cast w' (.int w n) = some v ↔ fits w' n ∧ v = Scalar.int w' n :=
  checked_exact

theorem cast_negative_rejected : cast .u64 (.int .i8 (-1)) = none := by decide

inductive Arith where
  | add | sub | mul | div | rem
  deriving DecidableEq

def divisionGuard (w : Width) (a b : Int) : Prop :=
  b ≠ 0 ∧ ¬ (signed w = true ∧ a = lower w ∧ b = -1)

def arith (op : Arith) (w : Width) (a b : Int) : Option Scalar :=
  match op with
  | .add => checked w (a + b)
  | .sub => checked w (a - b)
  | .mul => checked w (a * b)
  | .div =>
    if b ≠ 0 ∧ ¬ (signed w = true ∧ a = lower w ∧ b = -1)
    then checked w (a.tdiv b) else none
  | .rem =>
    if b ≠ 0 ∧ ¬ (signed w = true ∧ a = lower w ∧ b = -1)
    then checked w (a.tmod b) else none

theorem add_success {w a b v} :
    arith .add w a b = some v ↔ fits w (a+b) ∧ v = Scalar.int w (a+b) :=
  checked_exact

theorem arithmetic_unsigned_overflow :
    arith .add .u8 255 1 = none ∧ arith .sub .u8 0 1 = none ∧
    arith .mul .u16 256 256 = none := by decide

theorem arithmetic_signed_overflow :
    arith .add .i8 127 1 = none ∧ arith .sub .i16 (-32768) 1 = none ∧
    arith .mul .i32 2147483647 2 = none := by decide

theorem div_success {w a b v} :
    arith .div w a b = some v ↔
      divisionGuard w a b ∧ fits w (a.tdiv b) ∧ v = Scalar.int w (a.tdiv b) := by
  unfold arith divisionGuard
  split <;> simp_all [checked_exact]

theorem rem_success {w a b v} :
    arith .rem w a b = some v ↔
      divisionGuard w a b ∧ fits w (a.tmod b) ∧ v = Scalar.int w (a.tmod b) := by
  unfold arith divisionGuard
  split <;> simp_all [checked_exact]

theorem div_rem_reject_zero (w : Width) (a : Int) :
    arith .div w a 0 = none ∧ arith .rem w a 0 = none := by simp [arith]

theorem signed_div_rem_reject_minimum :
    arith .div .i8 (-128) (-1) = none ∧ arith .rem .i8 (-128) (-1) = none := by decide

theorem signed_div_rem_truncate :
    arith .div .i16 (-17) 3 = some (.int .i16 (-5)) ∧
    arith .rem .i16 (-17) 3 = some (.int .i16 (-2)) := by decide

def interpretation (w : Width) (word : BitVec (bits w)) : Int :=
  if signed w then word.toInt else Int.ofNat word.toNat

def shift (left : Bool) (w : Width) (n count : Int) : Option Scalar :=
  if 0 ≤ count ∧ count < Int.ofNat (bits w) then
    let word := BitVec.ofInt (bits w) n
    let result := if left then word.shiftLeft count.toNat
      else if signed w then word.sshiftRight count.toNat else word >>> count.toNat
    checked w (interpretation w result)
  else none

theorem shift_bad_count {left w n count} (h : count < 0 ∨ Int.ofNat (bits w) ≤ count) :
    shift left w n count = none := by
  unfold shift
  have h' : ¬ (0 ≤ count ∧ count < Int.ofNat (bits w)) := by omega
  rw [if_neg h']

theorem shift_word_edges :
    shift true .u8 129 1 = some (.int .u8 2) ∧
    shift false .i8 (-128) 7 = some (.int .i8 (-1)) ∧
    shift false .u8 128 7 = some (.int .u8 1) := by decide

theorem shift_not_checked_add :
    shift true .u8 128 1 = some (.int .u8 0) ∧
    arith .add .u8 128 128 = none := by decide

def lazyAnd : Option Scalar → (Unit → Option Scalar) → Option Scalar
  | some (.bool false), _ => some (.bool false)
  | some (.bool true), rhs =>
    match rhs () with
    | some (.bool b) => some (.bool b)
    | _ => none
  | _, _ => none

def lazyOr : Option Scalar → (Unit → Option Scalar) → Option Scalar
  | some (.bool true), _ => some (.bool true)
  | some (.bool false), rhs =>
    match rhs () with
    | some (.bool b) => some (.bool b)
    | _ => none
  | _, _ => none

theorem lazy_false_and (rhs : Unit → Option Scalar) :
    lazyAnd (some (.bool false)) rhs = some (.bool false) := rfl
theorem lazy_true_or (rhs : Unit → Option Scalar) :
    lazyOr (some (.bool true)) rhs = some (.bool true) := rfl
theorem lazy_required_error :
    lazyAnd (some (.bool true)) (fun _ => none) = none ∧
    lazyOr (some (.bool false)) (fun _ => none) = none := by decide
theorem lazy_wrong_type :
    lazyAnd (some (.bool true)) (fun _ => some (.int .u8 0)) = none := rfl

-- Resolved integer operations require equal width. The expression tree models
-- a typed fragment with checked arithmetic, casts, shifts and lazy Booleans.
def binary (op : Arith) : Option Scalar → Option Scalar → Option Scalar
  | some (.int w a), some (.int w' b) => if w = w' then arith op w a b else none
  | _, _ => none

theorem mixed_width_reject {op w w' a b} (h : w ≠ w') :
    binary op (some (.int w a)) (some (.int w' b)) = none := by simp [binary, h]

inductive Expr where
  | lit (value : Scalar)
  | ref (id : Nat)
  | binary (op : Arith) (a b : Expr)
  | and (a b : Expr)
  | or (a b : Expr)
  | cast (w : Width) (value : Expr)

def literal : Scalar → Option Scalar
  | .int w n => checked w n
  | .bool b => some (.bool b)

def eval (env : Nat → Option Scalar) : Expr → Option Scalar
  | .lit v => literal v
  | .ref id => env id
  | .binary op a b => binary op (eval env a) (eval env b)
  | .and a b => lazyAnd (eval env a) (fun _ => eval env b)
  | .or a b => lazyOr (eval env a) (fun _ => eval env b)
  | .cast w v => (eval env v).bind (cast w)

-- Syntactic dependencies deliberately include dead Boolean branches.
def deps : Expr → List Nat
  | .lit _ => []
  | .ref id => [id]
  | .binary _ a b | .and a b | .or a b => deps a ++ deps b
  | .cast _ v => deps v

theorem eval_congr (e : Expr) (x y : Nat → Option Scalar)
    (h : ∀ i, i ∈ deps e → x i = y i) : eval x e = eval y e := by
  induction e with
  | lit v => rfl
  | ref i => exact h i (by simp [deps])
  | binary op a b ia ib =>
    simp only [eval]
    rw [ia (fun i hi => h i (by simp [deps, hi])),
        ib (fun i hi => h i (by simp [deps, hi]))]
  | and a b ia ib =>
    simp only [eval]
    rw [ia (fun i hi => h i (by simp [deps, hi])),
        ib (fun i hi => h i (by simp [deps, hi]))]
  | or a b ia ib =>
    simp only [eval]
    rw [ia (fun i hi => h i (by simp [deps, hi])),
        ib (fun i hi => h i (by simp [deps, hi]))]
  | cast w v ih =>
    simp only [eval]
    rw [ih (fun i hi => h i (by simpa [deps] using hi))]

-- Replacing resolved references by their typed literal values preserves
-- evaluation when the environment's values satisfy their declared ranges.
def substitute (env : Nat → Option Scalar) : Expr → Expr
  | .lit v => .lit v
  | .ref i => match env i with | some v => .lit v | none => .ref i
  | .binary op a b => .binary op (substitute env a) (substitute env b)
  | .and a b => .and (substitute env a) (substitute env b)
  | .or a b => .or (substitute env a) (substitute env b)
  | .cast w v => .cast w (substitute env v)

theorem substitution_preserves_eval (env : Nat → Option Scalar)
    (valid : ∀ i v, env i = some v → literal v = some v) (e : Expr) :
    eval env (substitute env e) = eval env e := by
  induction e with
  | lit v => rfl
  | ref i =>
    simp only [substitute]
    cases h : env i with
    | none => rfl
    | some v => simp [eval, h, valid i v h]
  | binary op a b ha hb => simp [substitute, eval, ha, hb]
  | and a b ha hb => simp [substitute, eval, ha, hb]
  | or a b ha hb => simp [substitute, eval, ha, hb]
  | cast w v hv => simp [substitute, eval, hv]

theorem dead_dependency_present (i : Nat) :
    i ∈ deps (.and (.lit (.bool false)) (.ref i)) := by simp [deps]

theorem dead_dependency_unevaluated (env : Nat → Option Scalar) (i : Nat) :
    eval env (.and (.lit (.bool false)) (.ref i)) = some (.bool false) := rfl

def ranked (decl : Nat → Expr) (rank : Nat → Nat) : Prop :=
  ∀ i j, j ∈ deps (decl i) → rank j < rank i

def consistent (decl : Nat → Expr) (env : Nat → Option Scalar) : Prop :=
  ∀ i, env i = eval env (decl i)

theorem no_self_dependency {decl rank} (h : ranked decl rank) (i : Nat) :
    i ∉ deps (decl i) := fun hi => Nat.lt_irrefl _ (h i i hi)

theorem no_two_cycle {decl rank} (h : ranked decl rank) {i j}
    (hi : j ∈ deps (decl i)) (hj : i ∈ deps (decl j)) : False :=
  Nat.lt_asymm (h i j hi) (h j i hj)

inductive DependencyPath (decl : Nat → Expr) : Nat → Nat → Prop
  | edge {i j} : j ∈ deps (decl i) → DependencyPath decl i j
  | concat {i j k} : DependencyPath decl i j → DependencyPath decl j k →
      DependencyPath decl i k

theorem path_decreases {decl rank i j} (h : ranked decl rank)
    (path : DependencyPath decl i j) : rank j < rank i := by
  induction path with
  | edge hij => exact h _ _ hij
  | concat _ _ hij hjk => exact Nat.lt_trans hjk hij

theorem no_dependency_cycle {decl rank} (h : ranked decl rank) (i : Nat) :
    ¬ DependencyPath decl i i := fun cycle => Nat.lt_irrefl _ (path_decreases h cycle)

theorem ranked_unique {decl rank x y} (hr : ranked decl rank)
    (hx : consistent decl x) (hy : consistent decl y) (i : Nat) :
    x i = y i := by
  have aux : ∀ n : Nat, ∀ k : Nat, rank k = n → x k = y k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro k hk
      rw [hx k, hy k]
      apply eval_congr
      intro j hj
      exact ih (rank j) (hk ▸ hr k j hj) j rfl
  exact aux (rank i) i rfl

-- A fuel evaluator uses one level per dependency. Sufficient fuel is stable
-- regardless of how much extra fuel is supplied or how IDs were assigned.
def evalFuel (decl : Nat → Expr) : Nat → Nat → Option Scalar
  | 0, _ => none
  | fuel + 1, i => eval (evalFuel decl fuel) (decl i)

theorem sufficient_fuel_stable {decl rank} (hr : ranked decl rank)
    (m n i : Nat) (hm : rank i < m) (hn : rank i < n) :
    evalFuel decl m i = evalFuel decl n i := by
  induction m generalizing n i with
  | zero => omega
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [evalFuel]
      apply eval_congr
      intro j hj
      have h := hr i j hj
      exact ih n j (by omega) (by omega)

def resolved (decl : Nat → Expr) (rank : Nat → Nat) (i : Nat) :=
  evalFuel decl (rank i + 1) i

theorem ranked_evaluation_exists {decl rank} (h : ranked decl rank) :
    consistent decl (resolved decl rank) := by
  intro i
  simp only [resolved, evalFuel]
  apply eval_congr
  intro j hj
  exact sufficient_fuel_stable h (rank i) (rank j + 1) j (h i j hj) (by omega)

theorem ranks_agree {decl x y} (hx : ranked decl x) (hy : ranked decl y) (i : Nat) :
    resolved decl x i = resolved decl y i :=
  ranked_unique hx (ranked_evaluation_exists hx) (ranked_evaluation_exists hy) i

-- Forward reference evaluation is just substitution of the independently
-- determined constant value, even if its source declaration appears later.
def forwardEnv (i : Nat) : Option Scalar :=
  if i = 1 then some (.int .u64 8) else none

theorem forward_reference_value :
    eval forwardEnv (.binary .mul (.ref 1) (.lit (.int .u64 2))) =
      some (.int .u64 16) := by decide

-- Source spelling, local bindings and the resolved constant ID are distinct
-- inputs. Local lookup has priority only in value position; length position
-- never consults the local environment.
def valueLookup (locals globals : Nat → Option Scalar) (name : Nat) : Option Scalar :=
  (locals name).orElse (fun _ => globals name)

theorem local_shadows (locals globals : Nat → Option Scalar) {name v}
    (h : locals name = some v) : valueLookup locals globals name = some v := by
  simp [valueLookup, h, Option.orElse]

theorem absent_local_falls_back (locals globals : Nat → Option Scalar) {name}
    (h : locals name = none) : valueLookup locals globals name = globals name := by
  simp [valueLookup, h, Option.orElse]

def aliasLookup (global : Nat → Option Scalar) (resolve : Nat → Nat) (spelling : Nat) :=
  global (resolve spelling)

theorem aliases_same_identity {global : Nat → Option Scalar} {resolve : Nat → Nat} {a b}
    (h : resolve a = resolve b) : aliasLookup global resolve a = aliasLookup global resolve b := by
  simp [aliasLookup, h]

def capacity (cap : Nat) : Option Scalar → Option Nat
  | some (.int .u64 n) =>
    if 0 ≤ n ∧ n ≤ upper .u64 ∧ n ≤ Int.ofNat cap then some n.toNat else none
  | _ => none

theorem capacity_exact {cap n len} :
    capacity cap (some (.int .u64 n)) = some len ↔
      (0 ≤ n ∧ n ≤ upper .u64 ∧ n ≤ Int.ofNat cap) ∧ len = n.toNat := by
  unfold capacity
  by_cases h : 0 ≤ n ∧ n ≤ upper .u64 ∧ n ≤ Int.ofNat cap <;> simp [h, eq_comm]

theorem capacity_bounds {cap n len} (h : capacity cap (some (.int .u64 n)) = some len) :
    len ≤ cap ∧ Int.ofNat len = n := by
  obtain ⟨⟨hn, _, hc⟩, hl⟩ := capacity_exact.mp h
  subst len
  have he : (n.toNat : Int) = n := Int.toNat_of_nonneg hn
  exact ⟨Int.toNat_le.mpr hc, he⟩

theorem capacity_wrong_type {cap : Nat} {w : Width} {n : Int} (h : w ≠ .u64) :
    capacity cap (some (.int w n)) = none := by
  cases w <;> simp_all [capacity]

theorem capacity_empty : capacity 64 (some (.int .u64 0)) = some 0 := by decide

theorem capacity_max_and_reject :
    capacity 64 (some (.int .u64 64)) = some 64 ∧
    capacity 64 (some (.int .u64 65)) = none ∧
    capacity 64 (some (.int .u64 (-1))) = none := by decide

theorem capacity_not_local_shadow (locals globals : Nat → Option Scalar)
    {cap name n localValue} (hg : globals name = some (.int .u64 n))
    (hl : locals name = some localValue) :
    valueLookup locals globals name = some localValue ∧
    capacity cap (globals name) = capacity cap (some (.int .u64 n)) := by
  simp [valueLookup, hl, hg, Option.orElse]

theorem layout_index_bound {offset cap n len i : Nat}
    (h : capacity cap (some (.int .u64 (Int.ofNat n))) = some len)
    (hi : i < len) : offset + i < offset + len ∧ len ≤ cap :=
  ⟨by omega, (capacity_bounds h).1⟩

end TypedConstantModel
#print axioms TypedConstantModel.checked_exact
#print axioms TypedConstantModel.checked_reject
#print axioms TypedConstantModel.no_implicit_width
#print axioms TypedConstantModel.cast_preserves_value
#print axioms TypedConstantModel.cast_negative_rejected
#print axioms TypedConstantModel.add_success
#print axioms TypedConstantModel.arithmetic_unsigned_overflow
#print axioms TypedConstantModel.arithmetic_signed_overflow
#print axioms TypedConstantModel.div_success
#print axioms TypedConstantModel.rem_success
#print axioms TypedConstantModel.div_rem_reject_zero
#print axioms TypedConstantModel.signed_div_rem_reject_minimum
#print axioms TypedConstantModel.signed_div_rem_truncate
#print axioms TypedConstantModel.shift_bad_count
#print axioms TypedConstantModel.shift_word_edges
#print axioms TypedConstantModel.shift_not_checked_add
#print axioms TypedConstantModel.lazy_false_and
#print axioms TypedConstantModel.lazy_true_or
#print axioms TypedConstantModel.lazy_required_error
#print axioms TypedConstantModel.lazy_wrong_type
#print axioms TypedConstantModel.mixed_width_reject
#print axioms TypedConstantModel.eval_congr
#print axioms TypedConstantModel.substitution_preserves_eval
#print axioms TypedConstantModel.dead_dependency_present
#print axioms TypedConstantModel.dead_dependency_unevaluated
#print axioms TypedConstantModel.no_self_dependency
#print axioms TypedConstantModel.no_two_cycle
#print axioms TypedConstantModel.path_decreases
#print axioms TypedConstantModel.no_dependency_cycle
#print axioms TypedConstantModel.ranked_unique
#print axioms TypedConstantModel.sufficient_fuel_stable
#print axioms TypedConstantModel.ranked_evaluation_exists
#print axioms TypedConstantModel.ranks_agree
#print axioms TypedConstantModel.forward_reference_value
#print axioms TypedConstantModel.local_shadows
#print axioms TypedConstantModel.absent_local_falls_back
#print axioms TypedConstantModel.aliases_same_identity
#print axioms TypedConstantModel.capacity_exact
#print axioms TypedConstantModel.capacity_bounds
#print axioms TypedConstantModel.capacity_wrong_type
#print axioms TypedConstantModel.capacity_empty
#print axioms TypedConstantModel.capacity_max_and_reject
#print axioms TypedConstantModel.capacity_not_local_shadow
#print axioms TypedConstantModel.layout_index_bound
