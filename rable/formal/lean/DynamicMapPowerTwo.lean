import Lean

/-! Reusable arithmetic for mathematically bounded aligned map layouts.
    This file does not enlarge the existing executable profile. Its
    absolute address lemmas require independently established alignment,
    representability and disjointness of allocation regions. -/
namespace DynamicMapPowerTwo

def positiveCapacity (cap : Nat) : Prop :=
  ∃ k : Nat, k ≤ 12 ∧ cap = 2^k

def capacity (cap : Nat) : Prop := cap = 0 ∨ positiveCapacity cap
def extent (cap : Nat) : Nat := 24 * cap
def slot (i : Nat) : Nat := 24 * i
def lane (i l : Nat) : Nat := slot i + 8*l

theorem positive_cap_bounds (cap : Nat) (h : positiveCapacity cap) :
    0 < cap ∧ cap ≤ 4096 := by
  obtain ⟨k, hk, rfl⟩ := h
  constructor
  · exact Nat.pow_pos (by decide)
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) hk

theorem cap_bound (cap : Nat) (h : capacity cap) : cap ≤ 4096 := by
  rcases h with rfl | h
  · decide
  · exact (positive_cap_bounds cap h).2

theorem extent_checked (cap : Nat) (h : capacity cap) :
    extent cap ≤ 98304 ∧ extent cap < 2^64 ∧ extent cap % 8 = 0 := by
  have hc := cap_bound cap h
  unfold extent
  omega

theorem two_live_one_temporary_budget (a b c : Nat)
    (ha : capacity a) (hb : capacity b) (hc : capacity c) :
    extent a + extent b + extent c ≤ 294912 ∧
    extent a + extent b + extent c < 2^64 := by
  have ba := (extent_checked a ha).1
  have bb := (extent_checked b hb).1
  have bc := (extent_checked c hc).1
  omega

theorem extent_word (cap : Nat) (h : capacity cap) :
    (BitVec.ofNat 64 (extent cap)).toNat = extent cap := by
  simp [Nat.mod_eq_of_lt (extent_checked cap h).2.1]

theorem zero_no_slot (i : Nat) : ¬ i < 0 := by omega

theorem mask_mod (key : BitVec 64) (cap : Nat) (h : positiveCapacity cap) :
    key &&& BitVec.ofNat 64 (cap - 1) = key % BitVec.ofNat 64 cap := by
  obtain ⟨k, hk, rfl⟩ := h
  have bound : 2^k ≤ 4096 := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hc : 2^k < 2^64 := by omega
  have hm : 2^k - 1 < 2^64 := by omega
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_umod, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hm]

theorem home_in_bounds (key cap : Nat) (h : positiveCapacity cap) :
    key % cap < cap :=
  Nat.mod_lt key (positive_cap_bounds cap h).1

-- The unmasked sum is already bounded, so one conditional subtraction
-- is exactly modulo. No unsigned wrap is needed to form it.
theorem cyclic_sum_fits (home delta cap : Nat) (h : capacity cap)
    (hh : home < cap) (hd : delta < cap) : home + delta < 8192 ∧ home + delta < 2^64 := by
  have hc := cap_bound cap h
  omega

theorem cyclic_in_bounds (home delta cap : Nat) (hh : home < cap) (hd : delta < cap) :
    (if home + delta < cap then home + delta else home + delta - cap) < cap := by
  split <;> omega

theorem cyclic_mod (home delta cap : Nat) (hh : home < cap) (hd : delta < cap) :
    (if home + delta < cap then home + delta else home + delta - cap) =
    (home + delta) % cap := by
  split
  · rename_i h
    exact (Nat.mod_eq_of_lt h).symm
  · rename_i h
    rw [Nat.mod_eq_sub_mod (by omega : cap ≤ home + delta),
      Nat.mod_eq_of_lt (by omega : home + delta - cap < cap)]

theorem cyclic_distinct (home cap a b : Nat)
    (ha : a < cap) (hb : b < cap) (different : a ≠ b) :
    (if home + a < cap then home + a else home + a - cap) ≠
    (if home + b < cap then home + b else home + b - cap) := by
  split <;> split <;> omega

theorem slot_end_within (cap i : Nat) (hi : i < cap) :
    slot i + 24 ≤ extent cap := by unfold slot extent; omega

theorem lane_byte_in_bounds (cap i l k : Nat) (hi : i < cap)
    (hl : l < 3) (hk : k < 8) : lane i l + k < extent cap := by
  unfold lane slot extent
  omega

theorem lane_aligned (i l : Nat) : lane i l % 8 = 0 := by
  unfold lane slot
  omega

theorem distinct_slots (i j k t : Nat) (different : i ≠ j)
    (hk : k < 24) (ht : t < 24) : slot i + k ≠ slot j + t := by
  unfold slot
  omega

theorem distinct_lanes (i l m k t : Nat) (different : l ≠ m)
    (hk : k < 8) (ht : t < 8) : lane i l + k ≠ lane i m + t := by
  unfold lane
  omega

structure Region where
  start : Nat
  bytes : Nat

def contains (r : Region) (address : Nat) : Prop :=
  r.start ≤ address ∧ address < r.start + r.bytes
instance (r : Region) (address : Nat) : Decidable (contains r address) := by
  unfold contains
  infer_instance

def disjoint (a b : Region) : Prop :=
  a.bytes = 0 ∨ b.bytes = 0 ∨ a.start + a.bytes ≤ b.start ∨ b.start + b.bytes ≤ a.start

def regionOf (base cap : Nat) : Region := ⟨base, extent cap⟩

-- A strict end bound intentionally requires even the one-past-end
-- address to be representable. It is an assumption on actual placement.
def valid (base cap : Nat) : Prop :=
  capacity cap ∧ base % 8 = 0 ∧ base + extent cap < 2^64

theorem disjoint_no_common (a b : Region) (hd : disjoint a b)
    (address : Nat) (ha : contains a address) : ¬ contains b address := by
  unfold disjoint at hd
  unfold contains at *
  omega

theorem address_within (base cap i l k : Nat) (hi : i < cap)
    (hl : l < 3) (hk : k < 8) :
    contains (regionOf base cap) (base + lane i l + k) := by
  have h := lane_byte_in_bounds cap i l k hi hl hk
  unfold contains regionOf
  dsimp
  omega

theorem address_fits_word (base cap i l k : Nat) (hv : valid base cap)
    (hi : i < cap) (hl : l < 3) (hk : k < 8) :
    base + lane i l + k < 2^64 := by
  have h := lane_byte_in_bounds cap i l k hi hl hk
  exact Nat.lt_trans (by omega : base + lane i l + k < base + extent cap) hv.2.2

theorem address_aligned (base cap i l : Nat) (hv : valid base cap) :
    (base + lane i l) % 8 = 0 := by
  have h := lane_aligned i l
  have hb := hv.2.1
  omega

theorem separate_lane_bytes (a ca b cb i l k j m t : Nat)
    (hd : disjoint (regionOf a ca) (regionOf b cb))
    (hi : i < ca) (hl : l < 3) (hk : k < 8)
    (hj : j < cb) (hm : m < 3) (ht : t < 8) :
    a + lane i l + k ≠ b + lane j m + t := by
  intro eq
  have ha := address_within a ca i l k hi hl hk
  have hb := address_within b cb j m t hj hm ht
  rw [← eq] at hb
  exact disjoint_no_common _ _ hd _ ha hb

-- A mathematical byte map, not a physical allocator. Allocation/retirement
-- are functional updates with explicit half-open region and frame premise.
abbrev Memory := Nat → Option (Fin 256)

def zeroRegion (m : Memory) (r : Region) (address : Nat) : Option (Fin 256) :=
  if contains r address then some 0 else m address

def clearRegion (m : Memory) (r : Region) (address : Nat) : Option (Fin 256) :=
  if contains r address then none else m address

theorem zero_exact (m : Memory) (r : Region) (address : Nat) (ha : contains r address) :
    zeroRegion m r address = some 0 := by simp [zeroRegion, ha]

theorem zero_frame (m : Memory) (r : Region) (address : Nat) (ha : ¬ contains r address) :
    zeroRegion m r address = m address := by simp [zeroRegion, ha]

theorem clear_frame (m : Memory) (r : Region) (address : Nat) (ha : ¬ contains r address) :
    clearRegion m r address = m address := by simp [clearRegion, ha]

theorem zero_preserves_separate (m : Memory) (old fresh : Region)
    (hd : disjoint old fresh) (address : Nat) (ha : contains old address) :
    zeroRegion m fresh address = m address :=
  zero_frame m fresh address (disjoint_no_common old fresh hd address ha)

theorem clear_preserves_separate (m : Memory) (kept retired : Region)
    (hd : disjoint kept retired) (address : Nat) (ha : contains kept address) :
    clearRegion m retired address = m address :=
  clear_frame m retired address (disjoint_no_common kept retired hd address ha)

theorem growth_preparation_frame (m : Memory) (old peer fresh : Region)
    (ho : disjoint old fresh) (hp : disjoint peer fresh)
    (address : Nat) (ha : contains old address ∨ contains peer address) :
    zeroRegion m fresh address = m address := by
  rcases ha with ha | ha
  · exact zero_preserves_separate m old fresh ho address ha
  · exact zero_preserves_separate m peer fresh hp address ha

theorem growth_abort_frame (m : Memory) (old peer fresh : Region)
    (ho : disjoint old fresh) (hp : disjoint peer fresh)
    (address : Nat) (ha : contains old address ∨ contains peer address) :
    clearRegion (zeroRegion m fresh) fresh address = m address := by
  have hc : ¬ contains fresh address := by
    rcases ha with ha | ha
    · exact disjoint_no_common old fresh ho address ha
    · exact disjoint_no_common peer fresh hp address ha
  simp [clearRegion, zeroRegion, hc]

theorem abort_restores_absent_region (m : Memory) (fresh : Region)
    (absent : ∀ address, contains fresh address → m address = none) :
    clearRegion (zeroRegion m fresh) fresh = m := by
  funext address
  by_cases ha : contains fresh address
  · simp [clearRegion, ha, absent address ha]
  · simp [clearRegion, zeroRegion, ha]

theorem retire_preserves_new_peer (m : Memory) (fresh peer old : Region)
    (hf : disjoint fresh old) (hp : disjoint peer old)
    (address : Nat) (ha : contains fresh address ∨ contains peer address) :
    clearRegion m old address = m address := by
  rcases ha with ha | ha
  · exact clear_preserves_separate m fresh old hf address ha
  · exact clear_preserves_separate m peer old hp address ha

#print axioms positive_cap_bounds
#print axioms cap_bound
#print axioms extent_checked
#print axioms two_live_one_temporary_budget
#print axioms extent_word
#print axioms zero_no_slot
#print axioms mask_mod
#print axioms home_in_bounds
#print axioms cyclic_sum_fits
#print axioms cyclic_in_bounds
#print axioms cyclic_mod
#print axioms cyclic_distinct
#print axioms slot_end_within
#print axioms lane_byte_in_bounds
#print axioms lane_aligned
#print axioms distinct_slots
#print axioms distinct_lanes
#print axioms disjoint_no_common
#print axioms address_within
#print axioms address_fits_word
#print axioms address_aligned
#print axioms separate_lane_bytes
#print axioms zero_exact
#print axioms zero_frame
#print axioms clear_frame
#print axioms zero_preserves_separate
#print axioms clear_preserves_separate
#print axioms growth_preparation_frame
#print axioms growth_abort_frame
#print axioms abort_restores_absent_region
#print axioms retire_preserves_new_peer
end DynamicMapPowerTwo
