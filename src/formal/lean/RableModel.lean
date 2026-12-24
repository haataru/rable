import Lean

/-! Independent mathematical models for a narrow fragment of Rable.
    These definitions are not an extraction, translation, or correctness proof
    of the Rust compiler. The model uses mathematical Int and proof-indexed
    Fin arrays, and does not model native machine states. -/

namespace RableModel

def Store := Nat → Int

def update (s : Store) (k : Nat) (v : Int) : Store :=
  fun i => if i = k then v else s i

theorem update_same (s : Store) (k : Nat) (v : Int) :
    update s k v k = v := by
  simp [update]

theorem update_other (s : Store) (k i : Nat) (v : Int) (h : i ≠ k) :
    update s k v i = s i := by
  simp [update, h]

inductive Expr where
  | lit : Int → Expr
  | read : Nat → Expr
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

def eval : Expr → Store → Int
  | .lit n, _ => n
  | .read i, s => s i
  | .add a b, s => eval a s + eval b s
  | .sub a b, s => eval a s - eval b s
  | .mul a b, s => eval a s * eval b s

def subst (k : Nat) (replacement : Expr) : Expr → Expr
  | .lit n => .lit n
  | .read i => if i = k then replacement else .read i
  | .add a b => .add (subst k replacement a) (subst k replacement b)
  | .sub a b => .sub (subst k replacement a) (subst k replacement b)
  | .mul a b => .mul (subst k replacement a) (subst k replacement b)

-- Structural assignment substitution for all expressions, not sample testing.
theorem eval_subst (k : Nat) (r e : Expr) (s : Store) :
    eval (subst k r e) s = eval e (update s k (eval r s)) := by
  induction e with
  | lit n => rfl
  | read i =>
    by_cases h : i = k
    · simp [subst, eval, update, h]
    · simp [subst, eval, update, h]
  | add a b ihA ihB => simp [subst, eval, ihA, ihB]
  | sub a b ihA ihB => simp [subst, eval, ihA, ihB]
  | mul a b ihA ihB => simp [subst, eval, ihA, ihB]

def signed64 (x : Int) : Prop :=
  -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807

def unsigned64 (x : Int) : Prop :=
  0 ≤ x ∧ x ≤ 18446744073709551615

def fits (signed : Bool) (x : Int) : Prop :=
  if signed then signed64 x else unsigned64 x

instance (signed : Bool) (x : Int) : Decidable (fits signed x) := by
  unfold fits signed64 unsigned64
  split <;> infer_instance

def checkedAdd (signed : Bool) (a b : Int) : Option Int :=
  if fits signed a ∧ fits signed b ∧ fits signed (a + b) then some (a + b) else none

theorem checkedAdd_exact (signed : Bool) (a b v : Int) :
    checkedAdd signed a b = some v ↔
      fits signed a ∧ fits signed b ∧ fits signed (a + b) ∧ v = a + b := by
  unfold checkedAdd
  by_cases h : fits signed a ∧ fits signed b ∧ fits signed (a + b)
  · simp [h, eq_comm]
  · have hn : ¬ (fits signed a ∧ fits signed b ∧ fits signed (a + b) ∧ v = a+b) := by
      intro q
      exact h ⟨q.1,q.2.1,q.2.2.1⟩
    simp [h, hn]

theorem signed_increment_small (x : Int) (hx : 0 ≤ x ∧ x < 100) :
    checkedAdd true x 1 = some (x + 1) := by
  apply (checkedAdd_exact true x 1 (x+1)).2
  simp [fits, signed64] <;> omega

-- An assignment executes only when the mathematical RHS is representable.
-- This abstracts away the compiler's separate obligations for every internal
-- arithmetic node, which must also be proved before using this rule.
def checkedAssign (signed : Bool) (k : Nat) (r : Expr) (s : Store) : Option Store :=
  if fits signed (eval r s) then some (update s k (eval r s)) else none

theorem assignment_wp (signed : Bool) (k : Nat) (r observed : Expr)
    (s : Store) (postValue : Int → Prop) :
    (∃ t, checkedAssign signed k r s = some t ∧ postValue (eval observed t)) ↔
      fits signed (eval r s) ∧ postValue (eval (subst k r observed) s) := by
  by_cases h : fits signed (eval r s)
  · constructor
    · rintro ⟨t, ht, post⟩
      have ht' : update s k (eval r s) = t := by
        simpa [checkedAssign,h] using ht
      rw [eval_subst, ht']
      exact ⟨h,post⟩
    · rintro ⟨_,post⟩
      refine ⟨update s k (eval r s), by simp [checkedAssign,h], ?_⟩
      simpa [eval_subst] using post
  · simp [checkedAssign,h]

theorem assignment_fixture :
    ∃ t, checkedAssign true 0 (.add (.read 0) (.lit 1))
      (update (fun _ => 0) 0 2) = some t ∧
      eval (.mul (.read 0) (.read 0)) t = 9 := by
  apply (assignment_wp true 0 (.add (.read 0) (.lit 1))
    (.mul (.read 0) (.read 0)) (update (fun _ => 0) 0 2) (fun v => v = 9)).2
  decide

theorem unsigned_max_increment_rejected :
    checkedAdd false 18446744073709551615 1 = none := by decide

theorem signed_max_increment_rejected :
    checkedAdd true 9223372036854775807 1 = none := by decide

theorem off_by_one_witness :
    ∃ x : Int, 0 ≤ x ∧ x ≤ 1 ∧ checkedAdd true x 1 = some 2 ∧ ¬ (2 : Int) ≤ 1 :=
  ⟨1, by decide⟩

-- A guarded array lookup returns a dependent index only after proving bounds.
def FixedArray (n : Nat) := Fin n → Int

def readAt {n : Nat} (a : FixedArray n) (i : Nat) : Option Int :=
  if h : i < n then some (a ⟨i, h⟩) else none

def writeAt {n : Nat} (a : FixedArray n) (i : Fin n) (v : Int) : FixedArray n :=
  fun j => if j = i then v else a j

theorem guarded_read {n : Nat} (a : FixedArray n) (i : Nat) (h : i < n) :
    readAt a i = some (a ⟨i,h⟩) := by simp [readAt,h]

theorem rejected_read {n : Nat} (a : FixedArray n) (i : Nat) (h : n ≤ i) :
    readAt a i = none := by simp [readAt, Nat.not_lt_of_ge h]

theorem write_same {n : Nat} (a : FixedArray n) (i : Fin n) (v : Int) :
    writeAt a i v i = v := by simp [writeAt]

theorem write_other {n : Nat} (a : FixedArray n) (i j : Fin n) (v : Int)
    (h : j ≠ i) : writeAt a i v j = a j := by simp [writeAt,h]

theorem signed_index_to_nat (n : Nat) (i : Int)
    (h : 0 ≤ i ∧ i < (n : Int)) : i.toNat < n := by omega

theorem negative_signed_index_rejected (n : Nat) (i : Int)
    (h : i < 0) : ¬ (0 ≤ i ∧ i < (n : Int)) := by omega

theorem logical_slice_guard {n start length i : Nat}
    (hs : start + length ≤ n) (hi : i < length) : start + i < n := by omega

-- Partial operations are verified relative to a written entry contract.
def Verified {A B : Type} (pre : A → Prop) (post : A → B → Prop)
    (body : A → Option B) : Prop :=
  ∀ a, pre a → ∃ b, body a = some b ∧ post a b

theorem compose_calls {A B C : Type}
    (preF : A → Prop) (postF : A → B → Prop)
    (preG : B → Prop) (postG : B → C → Prop)
    (post : A → C → Prop)
    (f : A → Option B) (g : B → Option C)
    (vf : Verified preF postF f) (vg : Verified preG postG g)
    (bridge : ∀ a b, preF a → postF a b → preG b)
    (combine : ∀ a b c, preF a → postF a b → postG b c → post a c) :
    Verified preF post (fun a => (f a).bind g) := by
  intro a ha
  obtain ⟨b, hb, hpostF⟩ := vf a ha
  obtain ⟨c, hc, hpostG⟩ := vg b (bridge a b ha hpostF)
  exact ⟨c, by simp [hb,hc], combine a b c ha hpostF hpostG⟩

-- Fixture-specific bridge: an increment in [0,100) feeds a doubling whose
-- declared domain is [0,100]. Verification composes only the two contracts.
def incPre (x : Int) : Prop := 0 ≤ x ∧ x < 100
def incPost (x y : Int) : Prop := y = x + 1
def doublePre (x : Int) : Prop := 0 ≤ x ∧ x ≤ 100
def doublePost (x y : Int) : Prop := y = 2*x

theorem increment_verified :
    Verified incPre incPost (fun x => checkedAdd true x 1) := by
  intro x hx
  exact ⟨x+1, signed_increment_small x hx, rfl⟩

theorem double_verified :
    Verified doublePre doublePost (fun x => checkedAdd true x x) := by
  intro x hx
  refine ⟨2*x, ?_, rfl⟩
  apply (checkedAdd_exact true x x (2*x)).2
  unfold doublePre at hx
  simp [fits,signed64] <;> omega

theorem pipeline_verified :
    Verified incPre (fun x z => z = 2*(x+1))
      (fun x => (checkedAdd true x 1).bind (fun y => checkedAdd true y y)) := by
  apply compose_calls incPre incPost doublePre doublePost
  · exact increment_verified
  · exact double_verified
  · intro a b ha hb
    unfold incPre incPost doublePre at *
    omega
  · intro a b c _ hb hc
    unfold incPost doublePost at *
    omega

theorem pipeline_fixture :
    (checkedAdd true 20 1).bind (fun y => checkedAdd true y y) = some 42 := by decide

-- Total-loop theorem: an inductive invariant and strictly decreasing natural
-- measure imply existence of a final state within the initial measure.
inductive RunLoop {S : Type} (guard : S → Prop) (step : S → S) :
    S → Nat → S → Prop where
  | stop {s : S} : ¬ guard s → RunLoop guard step s 0 s
  | advance {s t : S} {k : Nat} :
      guard s → RunLoop guard step (step s) k t →
      RunLoop guard step s (k+1) t

theorem ranked_loop {S : Type} (guard inv : S → Prop)
    [DecidablePred guard] (step : S → S) (measure : S → Nat)
    (preserve : ∀ s, inv s → guard s → inv (step s))
    (decrease : ∀ s, inv s → guard s → measure (step s) < measure s) :
    ∀ n s, measure s ≤ n → inv s →
      ∃ t k, RunLoop guard step s k t ∧ inv t ∧ ¬ guard t ∧ k ≤ n := by
  intro n
  induction n with
  | zero =>
    intro s hn hs
    have hg : ¬ guard s := by
      intro ht
      have := decrease s hs ht
      omega
    exact ⟨s,0,.stop hg,hs,hg,Nat.le_refl 0⟩
  | succ n ih =>
    intro s hn hs
    by_cases hg : guard s
    · have hmeasure : measure (step s) ≤ n := by
        have := decrease s hs hg
        omega
      obtain ⟨t,k,run,hinv,hstop,hsteps⟩ := ih (step s) hmeasure (preserve s hs hg)
      exact ⟨t,k+1,.advance hg run,hinv,hstop,by omega⟩
    · exact ⟨s,0,.stop hg,hs,hg,Nat.zero_le _⟩

-- Sorted array partition, stated over any bounded table, not a few concrete
-- arrays. All accesses in this model's invariants refer only to indices < n.
def Sorted (n : Nat) (table : Nat → Int) : Prop :=
  ∀ i j, i ≤ j → j < n → table i ≤ table j

def SearchInv (n : Nat) (table : Nat → Int) (needle : Int) (s : Nat × Nat) : Prop :=
  s.1 ≤ s.2 ∧ s.2 ≤ n ∧
  (∀ k, k < s.1 → table k < needle) ∧
  (∀ k, s.2 ≤ k → k < n → needle ≤ table k)

def searchGuard (s : Nat × Nat) : Prop := s.1 < s.2
instance (s : Nat × Nat) : Decidable (searchGuard s) :=
  inferInstanceAs (Decidable (s.1 < s.2))

def midpoint (s : Nat × Nat) : Nat := s.1 + (s.2 - s.1) / 2

def searchStep (table : Nat → Int) (needle : Int) (s : Nat × Nat) : Nat × Nat :=
  if table (midpoint s) < needle then (midpoint s + 1, s.2) else (s.1, midpoint s)

def searchMeasure (s : Nat × Nat) : Nat := s.2 - s.1

theorem midpoint_bounds (s : Nat × Nat) (hg : searchGuard s) :
    s.1 ≤ midpoint s ∧ midpoint s < s.2 := by
  unfold searchGuard at hg
  unfold midpoint
  omega

theorem search_preserves {n : Nat} {table : Nat → Int} {needle : Int}
    (sorted : Sorted n table) (s : Nat × Nat)
    (inv : SearchInv n table needle s) (hg : searchGuard s) :
    SearchInv n table needle (searchStep table needle s) := by
  obtain ⟨hl, hh, hleft, hright⟩ := inv
  obtain ⟨hmlo, hmhi⟩ := midpoint_bounds s hg
  unfold searchStep SearchInv
  by_cases hmid : table (midpoint s) < needle
  · simp only [if_pos hmid]
    refine ⟨by omega, hh, ?_, hright⟩
    intro k hk
    have hsort := sorted k (midpoint s) (by omega) (by omega)
    omega
  · simp only [if_neg hmid]
    refine ⟨hmlo, by omega, hleft, ?_⟩
    intro k hk hn
    have hsort := sorted (midpoint s) k hk hn
    omega

theorem search_decreases (table : Nat → Int) (needle : Int)
    (s : Nat × Nat) (hg : searchGuard s) :
    searchMeasure (searchStep table needle s) < searchMeasure s := by
  obtain ⟨hmlo, hmhi⟩ := midpoint_bounds s hg
  unfold searchStep searchMeasure
  by_cases hmid : table (midpoint s) < needle
  · simp only [if_pos hmid]
    omega
  · simp only [if_neg hmid]
    omega

theorem search_initial (n : Nat) (table : Nat → Int) (needle : Int) :
    SearchInv n table needle (0,n) := by
  unfold SearchInv
  refine ⟨Nat.zero_le _,Nat.le_refl _,?_,?_⟩ <;> intro k hk
  · omega
  · intro hn
    omega

theorem search_partition (n : Nat) (table : Nat → Int) (needle : Int)
    (sorted : Sorted n table) :
    ∃ i k, RunLoop searchGuard (searchStep table needle) (0,n) k (i,i) ∧
      i ≤ n ∧ k ≤ n ∧ (∀ j, j < i → table j < needle) ∧
      (∀ j, i ≤ j → j < n → needle ≤ table j) := by
  have preserve := fun s (inv : SearchInv n table needle s) hg => search_preserves sorted s inv hg
  have decrease := fun s (_ : SearchInv n table needle s) hg =>
    search_decreases table needle s hg
  obtain ⟨t,k,run,hinv,hstop,hsteps⟩ :=
    ranked_loop searchGuard (SearchInv n table needle) (searchStep table needle)
      searchMeasure preserve decrease n (0,n) (by simp [searchMeasure])
      (search_initial n table needle)
  obtain ⟨lo,hi⟩ := t
  obtain ⟨hle,hn,hleft,hright⟩ := hinv
  change ¬ lo < hi at hstop
  have heq : lo = hi := by omega
  subst hi
  exact ⟨lo,k,run,hn,hsteps,hleft,hright⟩

-- Explicit dependent proof terms: source statements intended as a separate
-- comparison set for a future small proof kernel, not copied from another system.
def depIdentity (A : Type) (B : A → Type) :
    (x : A) → B x → B x :=
  fun _ b => b

def depCompose (A : Type) (B C D : A → Type)
    (f : (x : A) → B x → C x) (g : (x : A) → C x → D x) :
    (x : A) → B x → D x :=
  fun x b => g x (f x b)

theorem indexedRefl (A : Type) (B : A → Type) (x : A) (b : B x) :
    b = b := Eq.refl b

theorem natAddZero (n : Nat) : n + 0 = n := by rfl

theorem natZeroAdd (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

#print axioms update_same
#print axioms update_other
#print axioms eval_subst
#print axioms checkedAdd_exact
#print axioms signed_increment_small
#print axioms assignment_wp
#print axioms assignment_fixture
#print axioms unsigned_max_increment_rejected
#print axioms signed_max_increment_rejected
#print axioms off_by_one_witness
#print axioms guarded_read
#print axioms rejected_read
#print axioms write_same
#print axioms write_other
#print axioms signed_index_to_nat
#print axioms negative_signed_index_rejected
#print axioms logical_slice_guard
#print axioms compose_calls
#print axioms increment_verified
#print axioms double_verified
#print axioms pipeline_verified
#print axioms pipeline_fixture
#print axioms ranked_loop
#print axioms midpoint_bounds
#print axioms search_preserves
#print axioms search_decreases
#print axioms search_initial
#print axioms search_partition
#print axioms indexedRefl
#print axioms natAddZero
#print axioms natZeroAdd
#print axioms depIdentity
#print axioms depCompose

end RableModel
