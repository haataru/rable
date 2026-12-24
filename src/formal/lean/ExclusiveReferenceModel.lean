import Lean

/-! Independent mathematical state/effect model for a uniquely owned,
    fixed-array reference. Owner identities are abstract finite indices,
    not addresses. No alias checker, lifetime implementation or ABI model. -/
namespace ExclusiveReferenceModel

def Fixed (n : Nat) := Fin n → Int

def Store (owners n : Nat) := Fin owners → Fixed n

def updateIndex {n : Nat} (a : Fixed n) (i : Fin n) (value : Int) : Fixed n :=
  fun j => if j = i then value else a j

def updateOwner {owners n : Nat} (s : Store owners n)
    (owner : Fin owners) (i : Fin n) (value : Int) : Store owners n :=
  fun other => if other = owner then updateIndex (s owner) i value else s other

theorem selected_update {owners n : Nat} (s : Store owners n)
    (owner : Fin owners) (i : Fin n) (v : Int) :
    updateOwner s owner i v owner i = v := by
  simp [updateOwner,updateIndex]

theorem same_owner_other_index {owners n : Nat} (s : Store owners n)
    (owner : Fin owners) (i j : Fin n) (v : Int) (different : j ≠ i) :
    updateOwner s owner i v owner j = s owner j := by
  simp [updateOwner,updateIndex,different]

theorem disjoint_owner_frame {owners n : Nat} (s : Store owners n)
    (owner other : Fin owners) (i : Fin n) (v : Int) (different : other ≠ owner) :
    updateOwner s owner i v other = s other := by
  simp [updateOwner,different]

theorem disjoint_writes_commute {owners n : Nat} (s : Store owners n)
    (a b : Fin owners) (i j : Fin n) (v w : Int) (distinct : a ≠ b) :
    updateOwner (updateOwner s a i v) b j w =
      updateOwner (updateOwner s b j w) a i v := by
  funext owner index
  by_cases ha : owner = a
  · subst owner
    simp [updateOwner,updateIndex,distinct]
  · by_cases hb : owner = b
    · subst owner
      simp [updateOwner,updateIndex,Ne.symm distinct]
    · simp [updateOwner,ha,hb]

-- A contract for one exclusive write includes the changed element and frame
-- conditions over both the rest of that owner and all disjoint owners.
def WriteContract {owners n : Nat} (before after : Store owners n)
    (owner : Fin owners) (i : Fin n) (v : Int) : Prop :=
  after owner i = v ∧
  (∀ j, j ≠ i → after owner j = before owner j) ∧
  (∀ other, other ≠ owner → after other = before other)

theorem write_contract_holds {owners n : Nat} (before : Store owners n)
    (owner : Fin owners) (i : Fin n) (v : Int) :
    WriteContract before (updateOwner before owner i v) owner i v :=
  ⟨selected_update before owner i v,
    fun j different => same_owner_other_index before owner i j v different,
    fun other different => disjoint_owner_frame before owner other i v different⟩

theorem contract_determines_state {owners n : Nat} (before after : Store owners n)
    (owner : Fin owners) (i : Fin n) (v : Int)
    (contract : WriteContract before after owner i v) :
    after = updateOwner before owner i v := by
  funext other j
  by_cases ho : other = owner
  · subst other
    by_cases hj : j = i
    · subst j
      exact contract.1.trans (selected_update before owner i v).symm
    · exact (contract.2.1 j hj).trans (same_owner_other_index before owner i j v hj).symm
  · have original := congrFun (contract.2.2 other ho) j
    have updated := congrFun (disjoint_owner_frame before owner other i v ho) j
    exact original.trans updated.symm

-- Forward an abstract exclusive reference unchanged to an internal callee.
-- Its effect is applied to the original owner in the caller's store.
def forwardOwner {owners : Nat} (owner : Fin owners) : Fin owners := owner

def forwardedWrite {owners n : Nat} (s : Store owners n)
    (owner : Fin owners) (i : Fin n) (v : Int) : Store owners n :=
  updateOwner s (forwardOwner (forwardOwner owner)) i v

theorem nested_forwarding {owners n : Nat} (s : Store owners n)
    (owner : Fin owners) (i : Fin n) (v : Int) :
    forwardedWrite s owner i v = updateOwner s owner i v := rfl

theorem old_new_snapshot {owners n : Nat} (before : Store owners n)
    (owner : Fin owners) (i : Fin n) (v : Int) :
    let old := before
    let current := forwardedWrite before owner i v
    old owner i = before owner i ∧ current owner i = v :=
  ⟨rfl,selected_update before owner i v⟩

-- This only models the no-alias premise. It does not prove that the
-- compiler can infer whether two source expressions designate one owner.
def SwapState {owners n : Nat} (s : Store owners n)
    (a b : Fin owners) (i : Fin n) : Store owners n :=
  let oldA := s a i
  let oldB := s b i
  updateOwner (updateOwner s a i oldB) b i oldA

theorem swap_selected_disjoint {owners n : Nat} (s : Store owners n)
    (a b : Fin owners) (i : Fin n) (distinct : a ≠ b) :
    SwapState s a b i a i = s b i ∧ SwapState s a b i b i = s a i := by
  constructor
  · simp [SwapState,updateOwner,updateIndex,distinct]
  · simp [SwapState,updateOwner,updateIndex]

theorem swap_other_owner {owners n : Nat} (s : Store owners n)
    (a b other : Fin owners) (i : Fin n) (ha : other ≠ a) (hb : other ≠ b) :
    SwapState s a b i other = s other := by
  simp [SwapState,updateOwner,ha,hb]

-- A missing exact postcondition permits both the old and changed state in
-- the caller's abstract observations; preserving stale facts is invalid.
theorem weak_effect_has_changed_witness :
    ∃ (before after : Store 1 1),
      before 0 0 = 1 ∧ after 0 0 = 9 ∧ before 0 0 ≠ after 0 0 :=
  ⟨fun _ _ => 1, fun _ _ => 9, by decide⟩

def tick {owners n : Nat} (s : Store owners n) (owner : Fin owners) (i : Fin n) :
    Store owners n :=
  updateOwner s owner i (s owner i + 1)

def ticks {owners n : Nat} (s : Store owners n) (owner : Fin owners) (i : Fin n) :
    Nat → Store owners n
  | 0 => s
  | k+1 => tick (ticks s owner i k) owner i

-- Correct loop induction tracks the mutated element. It does not retain
-- its entry equality after applying the mutating call's effect.
theorem loop_effect_invariant {owners n : Nat} (s : Store owners n)
    (owner : Fin owners) (i : Fin n) (k : Nat) :
    ticks s owner i k owner i = s owner i + (k : Int) := by
  induction k with
  | zero => simp [ticks]
  | succ k ih =>
    simp [ticks,tick,selected_update,ih,Int.ofNat_succ]
    omega

theorem loop_other_owner_frame {owners n : Nat} (s : Store owners n)
    (owner other : Fin owners) (i : Fin n) (k : Nat) (different : other ≠ owner) :
    ticks s owner i k other = s other := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ticks,tick,disjoint_owner_frame,different,ih]

theorem loop_stale_entry_refuted :
    let s : Store 1 1 := fun _ _ => 0
    ticks s 0 0 1 0 0 ≠ s 0 0 := by decide

def writeFixture : Store 1 4 := fun _ i =>
  match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 4

theorem direct_write_fixture :
    let after := updateOwner writeFixture 0 2 9
    after 0 0 + after 0 1 + after 0 2 + after 0 3 = 16 := by decide

def twoOwnerFixture : Store 2 1 := fun owner _ => if owner.val = 0 then 2 else 7

theorem disjoint_swap_fixture :
    let after := SwapState twoOwnerFixture 0 1 0
    after 0 0 * 10 + after 1 0 = 72 := by decide

theorem nested_forward_fixture :
    let s : Store 1 1 := fun _ _ => 1
    forwardedWrite s 0 0 8 0 0 = 8 := by decide

theorem loop_fixture :
    let s : Store 1 1 := fun _ _ => 0
    ticks s 0 0 3 0 0 = 3 := by decide

-- Materialize an entire value argument before applying the later effect.
-- A scalar snapshot is one projection of that previously captured value.
def snapshotBeforeWrite {owners n : Nat} (s : Store owners n)
    (owner : Fin owners) (i : Fin n) (v : Int) : Fixed n × Store owners n :=
  (s owner, updateOwner s owner i v)

theorem snapshot_before_write {owners n : Nat} (s : Store owners n)
    (owner : Fin owners) (i : Fin n) (v : Int) :
    let result := snapshotBeforeWrite s owner i v
    result.1 = s owner ∧ result.2 owner i = v :=
  ⟨rfl,selected_update s owner i v⟩

theorem snapshot_order_fixture :
    let s : Store 1 1 := fun _ _ => 2
    let result := snapshotBeforeWrite s 0 0 9
    result.1 0 * 10 + result.2 0 0 = 29 := by decide

-- Reservation compatibility is a stated abstract rule: shared reads can
-- coexist but any mutable access to the same reserved owner conflicts.
inductive Intent where
  | shared | exclusive
  deriving DecidableEq

def Compatible {owners : Nat} (earlier later : Fin owners)
    (reserved requested : Intent) : Prop :=
  earlier ≠ later ∨ (reserved = .shared ∧ requested = .shared)

theorem exclusive_blocks_later_read {owners : Nat} (a : Fin owners) :
    ¬ Compatible a a .exclusive .shared := by simp [Compatible]

theorem exclusive_blocks_later_mutation {owners : Nat} (a : Fin owners) :
    ¬ Compatible a a .exclusive .exclusive := by simp [Compatible]

theorem shared_blocks_later_mutation {owners : Nat} (a : Fin owners) :
    ¬ Compatible a a .shared .exclusive := by simp [Compatible]

theorem shared_allows_later_read {owners : Nat} (a : Fin owners) :
    Compatible a a .shared .shared :=
  Or.inr ⟨rfl,rfl⟩

theorem reservation_disjoint_owner_allows {owners : Nat} (a b : Fin owners)
    (reserved requested : Intent) (different : a ≠ b) :
    Compatible a b reserved requested :=
  Or.inl different

#print axioms snapshot_before_write
#print axioms snapshot_order_fixture
#print axioms exclusive_blocks_later_read
#print axioms exclusive_blocks_later_mutation
#print axioms shared_blocks_later_mutation
#print axioms shared_allows_later_read
#print axioms reservation_disjoint_owner_allows

#print axioms selected_update
#print axioms same_owner_other_index
#print axioms disjoint_owner_frame
#print axioms disjoint_writes_commute
#print axioms write_contract_holds
#print axioms contract_determines_state
#print axioms nested_forwarding
#print axioms old_new_snapshot
#print axioms swap_selected_disjoint
#print axioms swap_other_owner
#print axioms weak_effect_has_changed_witness
#print axioms loop_effect_invariant
#print axioms loop_other_owner_frame
#print axioms loop_stale_entry_refuted
#print axioms direct_write_fixture
#print axioms disjoint_swap_fixture
#print axioms nested_forward_fixture
#print axioms loop_fixture

end ExclusiveReferenceModel
