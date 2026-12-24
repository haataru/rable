import Lean

/-! Independent finite-array model of exclusive dynamic-slice writeback.
    The extent is an immutable mathematical value; owner identity is an
    abstract index, not an address. This is not a proof of the Rust compiler. -/
namespace ExclusiveSliceModel

def Fixed (n : Nat) := Fin n → Int

structure View (n : Nat) where
  start : Nat
  len : Nat
  extent : start + len ≤ n
  capped : len ≤ 64

def capture (n lo hi : Nat) (ordered : lo ≤ hi) (bounded : hi ≤ n)
    (capped : hi - lo ≤ 64) : View n :=
  ⟨lo, hi - lo, by omega, capped⟩

theorem physical_bound {n : Nat} (s : View n) (i : Nat) (inside : i < s.len) :
    s.start + i < n := by
  have extent := s.extent
  omega

def physical {n : Nat} (s : View n) (i : Fin s.len) : Fin n :=
  ⟨s.start + i.val, physical_bound s i.val i.isLt⟩

def snapshot {n : Nat} (a : Fixed n) (s : View n) : Fixed s.len :=
  fun i => a (physical s i)

def InView {n : Nat} (s : View n) (j : Fin n) : Prop :=
  s.start ≤ j.val ∧ j.val < s.start + s.len

instance {n : Nat} (s : View n) (j : Fin n) : Decidable (InView s j) :=
  inferInstanceAs (Decidable (_ ∧ _))

def relative {n : Nat} (s : View n) (j : Fin n) (inside : InView s j) : Fin s.len :=
  ⟨j.val-s.start, by
    have low := inside.1
    have high := inside.2
    omega⟩

theorem physical_inside {n : Nat} (s : View n) (i : Fin s.len) :
    InView s (physical s i) := by
  simp [InView,physical]

theorem relative_physical {n : Nat} (s : View n) (i : Fin s.len) :
    relative s (physical s i) (physical_inside s i) = i := by
  apply Fin.ext
  simp [relative,physical]
  omega

theorem physical_relative {n : Nat} (s : View n) (j : Fin n) (inside : InView s j) :
    physical s (relative s j inside) = j := by
  apply Fin.ext
  have low := inside.1
  simp [physical,relative]
  omega

-- Exact writeback maps only active logical cells into the caller's backing.
def splice {n : Nat} (a : Fixed n) (s : View n) (v : Fixed s.len) : Fixed n :=
  fun j => if h : InView s j then v (relative s j h) else a j

theorem splice_inside {n : Nat} (a : Fixed n) (s : View n) (v : Fixed s.len) :
    snapshot (splice a s v) s = v := by
  funext i
  simp [snapshot,splice,physical_inside,relative_physical]

theorem splice_outside {n : Nat} (a : Fixed n) (s : View n) (v : Fixed s.len)
    (j : Fin n) (outside : j.val < s.start ∨ s.start+s.len ≤ j.val) :
    splice a s v j = a j := by
  have notInside : ¬ InView s j := by
    simp [InView]
    omega
  simp [splice,notInside]

theorem splice_snapshot_identity {n : Nat} (a : Fixed n) (s : View n) :
    splice a s (snapshot a s) = a := by
  funext j
  by_cases inside : InView s j
  · simp [splice,snapshot,inside,physical_relative]
  · simp [splice,inside]

theorem repeated_splice_last_wins {n : Nat} (a : Fixed n) (s : View n)
    (v w : Fixed s.len) : splice (splice a s v) s w = splice a s w := by
  funext j
  by_cases inside : InView s j <;> simp [splice,inside]

theorem empty_splice_identity {n : Nat} (a : Fixed n) (s : View n)
    (empty : s.len = 0) (v : Fixed s.len) : splice a s v = a := by
  funext j
  have outside : j.val < s.start ∨ s.start+s.len ≤ j.val := by omega
  exact splice_outside a s v j outside

def replace {n : Nat} (a : Fixed n) (i : Fin n) (value : Int) : Fixed n :=
  fun j => if j = i then value else a j

def write {n : Nat} (a : Fixed n) (s : View n) (i : Fin s.len) (value : Int) : Fixed n :=
  splice a s (replace (snapshot a s) i value)

theorem write_selected {n : Nat} (a : Fixed n) (s : View n) (i : Fin s.len)
    (value : Int) : snapshot (write a s i value) s i = value := by
  simp [write,splice_inside,replace]

theorem write_other_active {n : Nat} (a : Fixed n) (s : View n) (i j : Fin s.len)
    (value : Int) (different : j ≠ i) :
    snapshot (write a s i value) s j = snapshot a s j := by
  simp [write,splice_inside,replace,different]

theorem write_outside {n : Nat} (a : Fixed n) (s : View n) (i : Fin s.len)
    (value : Int) (j : Fin n) (outside : j.val < s.start ∨ s.start+s.len ≤ j.val) :
    write a s i value j = a j :=
  splice_outside a s (replace (snapshot a s) i value) j outside

def effect {n : Nat} (a : Fixed n) (s : View n) (v : Fixed s.len) : Fixed n × View n :=
  (splice a s v, s)

theorem effect_extent_invariant {n : Nat} (a : Fixed n) (s : View n) (v : Fixed s.len) :
    (effect a s v).2.start = s.start ∧ (effect a s v).2.len = s.len := ⟨rfl,rfl⟩

theorem old_snapshot_current {n : Nat} (a : Fixed n) (s : View n) (i : Fin s.len)
    (v : Int) :
    let old := snapshot a s
    let current := snapshot (write a s i v) s
    old i = a (physical s i) ∧ current i = v := ⟨rfl,write_selected a s i v⟩

def forward {n : Nat} (s : View n) : View n := s

theorem forward_extent {n : Nat} (s : View n) :
    (forward s).start = s.start ∧ (forward s).len = s.len := ⟨rfl,rfl⟩

theorem forward_write {n : Nat} (a : Fixed n) (s : View n)
    (i : Fin s.len) (v : Int) :
    write a (forward (forward s)) i v = write a s i v := rfl

def Store (owners n : Nat) := Fin owners → Fixed n

def updateOwner {owners n : Nat} (state : Store owners n) (owner : Fin owners)
    (s : View n) (values : Fixed s.len) : Store owners n :=
  fun other => if other = owner then splice (state owner) s values else state other

theorem owner_frame {owners n : Nat} (state : Store owners n) (owner other : Fin owners)
    (s : View n) (values : Fixed s.len) (different : other ≠ owner) :
    updateOwner state owner s values other = state other := by
  simp [updateOwner,different]

theorem owner_selected_view {owners n : Nat} (state : Store owners n) (owner : Fin owners)
    (s : View n) (values : Fixed s.len) :
    snapshot (updateOwner state owner s values owner) s = values := by
  simp [updateOwner,splice_inside]

theorem disjoint_owner_updates_commute {owners n : Nat} (state : Store owners n)
    (a b : Fin owners) (s t : View n) (x : Fixed s.len) (y : Fixed t.len)
    (different : a ≠ b) :
    updateOwner (updateOwner state a s x) b t y =
      updateOwner (updateOwner state b t y) a s x := by
  funext owner i
  by_cases ha : owner = a
  · subst owner
    simp [updateOwner,different]
  · by_cases hb : owner = b
    · subst owner
      simp [updateOwner,Ne.symm different]
    · simp [updateOwner,ha,hb]

def fixture : Fixed 4 := fun i =>
  match i.val with | 0 => 10 | 1 => 20 | 2 => 30 | _ => 40

def fixtureView : View 4 := capture 4 1 3 (by decide) (by decide) (by decide)

theorem writeback_fixture :
    let after := write fixture fixtureView ⟨1,by decide⟩ 9
    after 0 = 10 ∧ after 1 = 20 ∧ after 2 = 9 ∧ after 3 = 40 ∧
      after 0 + after 1 + after 2 + after 3 = 79 := by decide

theorem forwarding_fixture :
    let after := write fixture (forward fixtureView) ⟨0,by decide⟩ 7
    after 0 + after 1 + after 2 + after 3 = 87 := by decide

theorem relative_not_backing_fixture :
    fixtureView.start + 2 < 4 ∧ ¬ (2 < fixtureView.len) := by decide

theorem stale_old_fixture :
    let after := write fixture fixtureView ⟨0,by decide⟩ 7
    snapshot after fixtureView ⟨0,by decide⟩ ≠ snapshot fixture fixtureView ⟨0,by decide⟩ := by decide

theorem empty_endpoint_fixture :
    let s := capture 4 4 4 (by decide) (by decide) (by decide)
    let after := splice fixture s (snapshot fixture s)
    after 0 + after 1 + after 2 + after 3 = 100 := by decide

def pairFixture : Store 2 3 := fun owner i =>
  if owner.val = 0 then
    match i.val with | 0 => 5 | 1 => 13 | _ => 9
  else
    match i.val with | 0 => 3 | 1 => 0 | _ => 4

theorem mixed_owner_fixture :
    let s := capture 3 1 2 (by decide) (by decide) (by decide)
    let after := updateOwner pairFixture 1 s (snapshot (pairFixture 0) s)
    after 0 0 + after 0 1 + after 0 2 + after 1 0 + after 1 1 + after 1 2 = 47 := by decide

theorem full_cap_fixture :
    let a : Fixed 65 := fun i => Int.ofNat (i.val+1)
    let s := capture 65 1 65 (by decide) (by decide) (by decide)
    let after := write a s ⟨63,by decide⟩ 42
    after 0 + after 64 = 43 := by decide

theorem oversized_view_impossible : ¬ ∃ s : View 65, s.len = 65 := by
  intro h
  obtain ⟨s, size⟩ := h
  have cap := s.capped
  omega

#print axioms physical_bound
#print axioms physical_inside
#print axioms relative_physical
#print axioms physical_relative
#print axioms splice_inside
#print axioms splice_outside
#print axioms splice_snapshot_identity
#print axioms repeated_splice_last_wins
#print axioms empty_splice_identity
#print axioms write_selected
#print axioms write_other_active
#print axioms write_outside
#print axioms effect_extent_invariant
#print axioms old_snapshot_current
#print axioms forward_extent
#print axioms forward_write
#print axioms owner_frame
#print axioms owner_selected_view
#print axioms disjoint_owner_updates_commute
#print axioms writeback_fixture
#print axioms forwarding_fixture
#print axioms relative_not_backing_fixture
#print axioms stale_old_fixture
#print axioms empty_endpoint_fixture
#print axioms mixed_owner_fixture
#print axioms full_cap_fixture
#print axioms oversized_view_impossible

end ExclusiveSliceModel
