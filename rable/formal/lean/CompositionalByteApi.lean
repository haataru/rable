import Lean

/-! Independent logical model of the proposed bounded owned byte API.
    No allocation implementation or external transition is modeled.
    A Boolean response represents the two abstract ordinary reserve outcomes. -/
namespace CompositionalByteApi

structure Owner where
  identity : Nat
  bytes : List UInt8
  capacity : Nat
  deriving DecidableEq, Repr

def PrimitiveLimit : Nat := 1048576
def ProfileLimit : Nat := 64
def MaxU64 : Nat := 18446744073709551615

def WellFormed (v : Owner) : Prop :=
  v.bytes.length ≤ v.capacity ∧ v.capacity ≤ ProfileLimit

def SameOwner (a b : Owner) : Prop := a.identity = b.identity

def primitiveReserve (v : Owner) (target : Nat) (accepted : Bool) : Bool × Owner :=
  if target ≤ v.capacity then (true, v)
  else if target ≤ PrimitiveLimit ∧ accepted = true then
    (true, { v with capacity := target })
  else (false, v)

theorem primitive_noop (v : Owner) (target : Nat) (accepted : Bool)
    (h : target ≤ v.capacity) :
    primitiveReserve v target accepted = (true, v) := by
  simp [primitiveReserve, h]

theorem primitive_growth (v : Owner) (target : Nat)
    (h : v.capacity < target) (hb : target ≤ PrimitiveLimit) :
    primitiveReserve v target true = (true, { v with capacity := target }) := by
  simp [primitiveReserve, Nat.not_le.mpr h, hb]

theorem primitive_denial (v : Owner) (target : Nat) (h : v.capacity < target) :
    primitiveReserve v target false = (false, v) := by
  simp [primitiveReserve, Nat.not_le.mpr h]

theorem primitive_failure_frame (v : Owner) (target : Nat) (accepted : Bool)
    (h : (primitiveReserve v target accepted).1 = false) :
    (primitiveReserve v target accepted).2 = v := by
  unfold primitiveReserve at *
  split at h
  · contradiction
  · rename_i hsmall
    simp [hsmall] at *
    split at h
    · contradiction
    · rename_i denied
      simp [denied]

theorem primitive_preserves_identity_and_bytes (v : Owner) (target : Nat) (accepted : Bool) :
    SameOwner (primitiveReserve v target accepted).2 v ∧
    (primitiveReserve v target accepted).2.bytes = v.bytes := by
  unfold primitiveReserve
  split
  · simp [SameOwner]
  · split <;> simp [SameOwner]

/- A proof profile is a separate predicate over all allowed responses.
   In particular, proof refusal is not an ordinary primitive false. -/
def ProfileSafeReserve (v : Owner) (target : Nat) : Prop :=
  ∀ accepted : Bool, WellFormed (primitiveReserve v target accepted).2

theorem in_bound_primitive_profile (v : Owner) (target : Nat)
    (hw : WellFormed v) (hb : target ≤ ProfileLimit) :
    ProfileSafeReserve v target := by
  intro accepted
  by_cases hsmall : target ≤ v.capacity
  · rw [primitive_noop v target accepted hsmall]
    exact hw
  · have hg : v.capacity < target := Nat.lt_of_not_ge hsmall
    have hp : target ≤ PrimitiveLimit := by
      unfold ProfileLimit PrimitiveLimit at *
      omega
    cases accepted
    · rw [primitive_denial v target hg]
      exact hw
    · rw [primitive_growth v target hg hp]
      unfold WellFormed at *
      simp
      omega

theorem above_profile_primitive_success (v : Owner) (target : Nat)
    (hw : WellFormed v) (large : ProfileLimit < target)
    (withinPrimitive : target ≤ PrimitiveLimit) :
    primitiveReserve v target true = (true, { v with capacity := target }) ∧
    ¬ ProfileSafeReserve v target := by
  have grow : v.capacity < target := by
    exact Nat.lt_of_le_of_lt hw.2 large
  constructor
  · exact primitive_growth v target grow withinPrimitive
  · intro hs
    have post := hs true
    rw [primitive_growth v target grow withinPrimitive] at post
    exact (Nat.not_le.mpr large) post.2

-- Above the older semantic ceiling the primitive itself refuses; this is
-- not the same proposition as a typed profile's independent admission rule.
theorem above_primitive_limit_failure (v : Owner) (target : Nat) (accepted : Bool)
    (hw : WellFormed v) (large : PrimitiveLimit < target) :
    primitiveReserve v target accepted = (false, v) := by
  have hg : v.capacity < target := by
    have hcap := hw.2
    unfold ProfileLimit PrimitiveLimit at *
    omega
  simp [primitiveReserve, Nat.not_le.mpr hg, Nat.not_le.mpr large]

inductive Status where
  | ok
  | capacityLimit
  | denied
  | overflow
  | full
  deriving DecidableEq, Repr

def statusCode : Status → Nat
  | .ok => 0
  | .capacityLimit => 1
  | .denied => 2
  | .overflow => 3
  | .full => 4

theorem status_code_injective : ∀ a b, statusCode a = statusCode b → a = b := by
  intro a b h
  cases a <;> cases b <;> simp [statusCode] at h <;> rfl

-- The explicitly bounded library chooses its policy before calling the
-- unchanged abstract primitive. Limit is a real wrapper status, not proof refusal.
def reserveTotal (v : Owner) (target : Nat) (accepted : Bool) : Status × Owner :=
  if ProfileLimit < target then (.capacityLimit, v)
  else
    let r := primitiveReserve v target accepted
    (if r.1 then .ok else .denied, r.2)

theorem bounded_limit (v : Owner) (target : Nat) (accepted : Bool)
    (h : ProfileLimit < target) : reserveTotal v target accepted = (.capacityLimit, v) := by
  simp [reserveTotal, h]

theorem bounded_noop (v : Owner) (target : Nat) (accepted : Bool)
    (hw : WellFormed v) (h : target ≤ v.capacity) :
    reserveTotal v target accepted = (.ok, v) := by
  have ht := Nat.le_trans h hw.2
  simp [reserveTotal, Nat.not_lt.mpr ht, primitive_noop v target accepted h]

theorem bounded_growth_success (v : Owner) (target : Nat)
    (h : v.capacity < target) (hb : target ≤ ProfileLimit) :
    reserveTotal v target true = (.ok, { v with capacity := target }) := by
  have hp : target ≤ PrimitiveLimit := by
    unfold ProfileLimit PrimitiveLimit at *
    omega
  simp [reserveTotal, Nat.not_lt.mpr hb, primitive_growth v target h hp]

theorem bounded_growth_denied (v : Owner) (target : Nat)
    (h : v.capacity < target) (hb : target ≤ ProfileLimit) :
    reserveTotal v target false = (.denied, v) := by
  simp [reserveTotal, Nat.not_lt.mpr hb, primitive_denial v target h]

-- This exhaustive relation covers every possible ordinary reserve response.
theorem bounded_outcomes (v : Owner) (target : Nat) (accepted : Bool)
    (hw : WellFormed v) :
    (reserveTotal v target accepted).1 = .capacityLimit ↔ ProfileLimit < target := by
  by_cases h : ProfileLimit < target
  · simp [bounded_limit v target accepted h, h]
  · have hb := Nat.le_of_not_gt h
    by_cases small : target ≤ v.capacity
    · simp [bounded_noop v target accepted hw small, h]
    · have hg := Nat.lt_of_not_ge small
      cases accepted
      · simp [bounded_growth_denied v target hg hb, h]
      · simp [bounded_growth_success v target hg hb, h]

theorem bounded_success_iff (v : Owner) (target : Nat) (accepted : Bool)
    (hw : WellFormed v) :
    (reserveTotal v target accepted).1 = .ok ↔
      target ≤ ProfileLimit ∧ (target ≤ v.capacity ∨ accepted = true) := by
  by_cases h : ProfileLimit < target
  · simp [bounded_limit v target accepted h, Nat.not_le.mpr h]
  · have hb := Nat.le_of_not_gt h
    by_cases small : target ≤ v.capacity
    · simp [bounded_noop v target accepted hw small, hb, small]
    · have hg := Nat.lt_of_not_ge small
      cases accepted
      · simp [bounded_growth_denied v target hg hb, hb, small]
      · simp [bounded_growth_success v target hg hb, hb, small]

theorem bounded_denied_iff (v : Owner) (target : Nat) (accepted : Bool)
    (hw : WellFormed v) :
    (reserveTotal v target accepted).1 = .denied ↔
      target ≤ ProfileLimit ∧ v.capacity < target ∧ accepted = false := by
  by_cases h : ProfileLimit < target
  · simp [bounded_limit v target accepted h, Nat.not_le.mpr h]
  · have hb := Nat.le_of_not_gt h
    by_cases small : target ≤ v.capacity
    · simp [bounded_noop v target accepted hw small, Nat.not_lt.mpr small]
    · have hg := Nat.lt_of_not_ge small
      cases accepted
      · simp [bounded_growth_denied v target hg hb, hb, hg]
      · simp [bounded_growth_success v target hg hb]

theorem bounded_failure_frame (v : Owner) (target : Nat) (accepted : Bool)
    (h : (reserveTotal v target accepted).1 ≠ .ok) :
    (reserveTotal v target accepted).2 = v := by
  by_cases large : ProfileLimit < target
  · simp [reserveTotal, large]
  · have denied : (primitiveReserve v target accepted).1 = false := by
      cases hp : (primitiveReserve v target accepted).1
      · rfl
      · simp [reserveTotal, large, hp] at h
    simp [reserveTotal, large, primitive_failure_frame v target accepted denied]
theorem bounded_status_domain (v : Owner) (target : Nat) (accepted : Bool) :
    (reserveTotal v target accepted).1 = .ok ∨
    (reserveTotal v target accepted).1 = .capacityLimit ∨
    (reserveTotal v target accepted).1 = .denied := by
  by_cases large : ProfileLimit < target
  · simp [reserveTotal, large]
  · cases hp : (primitiveReserve v target accepted).1 <;> simp [reserveTotal, large, hp]
theorem bounded_success_capacity (v : Owner) (target : Nat) (accepted : Bool)
    (hw : WellFormed v) (ok : (reserveTotal v target accepted).1 = .ok) :
    (reserveTotal v target accepted).2.capacity = max v.capacity target := by
  obtain ⟨hb, h⟩ := (bounded_success_iff v target accepted hw).1 ok
  by_cases small : target ≤ v.capacity
  · simp [bounded_noop v target accepted hw small, Nat.max_eq_left small]
  · have hg := Nat.lt_of_not_ge small
    have acceptedTrue : accepted = true := h.resolve_left small
    subst accepted
    simp [bounded_growth_success v target hg hb, Nat.max_eq_right (Nat.le_of_lt hg)]

theorem bounded_preserves_identity_and_bytes (v : Owner) (target : Nat) (accepted : Bool) :
    SameOwner (reserveTotal v target accepted).2 v ∧
    (reserveTotal v target accepted).2.bytes = v.bytes := by
  by_cases large : ProfileLimit < target
  · simp [reserveTotal, large, SameOwner]
  · simpa [reserveTotal, large] using primitive_preserves_identity_and_bytes v target accepted

theorem bounded_preserves_profile (v : Owner) (target : Nat) (accepted : Bool)
    (hw : WellFormed v) : WellFormed (reserveTotal v target accepted).2 := by
  by_cases h : ProfileLimit < target
  · rw [bounded_limit v target accepted h]
    exact hw
  · have hb := Nat.le_of_not_gt h
    simpa [reserveTotal, h] using in_bound_primitive_profile v target hw hb accepted

theorem bounded_policy_is_not_primitive_refusal (v : Owner) (target : Nat)
    (hw : WellFormed v) (large : ProfileLimit < target)
    (withinPrimitive : target ≤ PrimitiveLimit) :
    reserveTotal v target true = (.capacityLimit, v) ∧
    (primitiveReserve v target true).1 = true ∧
    ¬ ProfileSafeReserve v target := by
  obtain ⟨primitive, unsafeProfile⟩ := above_profile_primitive_success v target hw large withinPrimitive
  exact ⟨bounded_limit v target true large, by simp [primitive], unsafeProfile⟩

-- Nat is mathematical: the subtraction guard is the source-visible
-- unsigned arithmetic check before forming the requested total.
def reserveMore (v : Owner) (additional : Nat) (accepted : Bool) : Status × Owner :=
  if MaxU64 - v.bytes.length < additional then (.overflow, v)
  else reserveTotal v (v.bytes.length + additional) accepted

theorem checked_addition_guard (v : Owner) (additional : Nat) (hw : WellFormed v) :
    MaxU64 - v.bytes.length < additional ↔ MaxU64 < v.bytes.length + additional := by
  have len := hw.1
  have cap := hw.2
  unfold MaxU64 ProfileLimit at *
  omega

theorem additional_overflow_frame (v : Owner) (additional : Nat) (accepted : Bool)
    (hw : WellFormed v) (large : MaxU64 < v.bytes.length + additional) :
    reserveMore v additional accepted = (.overflow, v) := by
  simp [reserveMore, (checked_addition_guard v additional hw).2 large]

theorem additional_no_wrap (v : Owner) (additional : Nat) (accepted : Bool)
    (hw : WellFormed v) (good : v.bytes.length + additional ≤ MaxU64) :
    reserveMore v additional accepted = reserveTotal v (v.bytes.length + additional) accepted := by
  have h : ¬ MaxU64 - v.bytes.length < additional := by
    intro bad
    exact (Nat.not_lt.mpr good) ((checked_addition_guard v additional hw).1 bad)
  simp [reserveMore, h]

theorem additional_failure_frame (v : Owner) (additional : Nat) (accepted : Bool)
    (h : (reserveMore v additional accepted).1 ≠ .ok) :
    (reserveMore v additional accepted).2 = v := by
  by_cases overflow : MaxU64 - v.bytes.length < additional
  · simp [reserveMore, overflow]
  · simp [reserveMore, overflow] at h ⊢
    exact bounded_failure_frame v (v.bytes.length + additional) accepted h
theorem additional_policy_limit (v : Owner) (additional : Nat) (accepted : Bool)
    (hw : WellFormed v) (good : v.bytes.length + additional ≤ MaxU64)
    (large : ProfileLimit < v.bytes.length + additional) :
    reserveMore v additional accepted = (.capacityLimit, v) := by
  rw [additional_no_wrap v additional accepted hw good]
  exact bounded_limit v (v.bytes.length + additional) accepted large

def push (v : Owner) (byte : UInt8) : Status × Owner :=
  if v.bytes.length < v.capacity then (.ok, { v with bytes := v.bytes ++ [byte] })
  else (.full, v)

theorem push_success (v : Owner) (byte : UInt8) (h : v.bytes.length < v.capacity) :
    push v byte = (.ok, { v with bytes := v.bytes ++ [byte] }) := by
  simp [push, h]

theorem push_full_frame (v : Owner) (byte : UInt8) (h : v.capacity ≤ v.bytes.length) :
    push v byte = (.full, v) := by
  simp [push, Nat.not_lt.mpr h]

theorem push_success_iff (v : Owner) (byte : UInt8) :
    (push v byte).1 = .ok ↔ v.bytes.length < v.capacity := by
  by_cases h : v.bytes.length < v.capacity <;> simp [push, h]

theorem push_failure_frame (v : Owner) (byte : UInt8) (h : (push v byte).1 ≠ .ok) :
    (push v byte).2 = v := by
  by_cases hsmall : v.bytes.length < v.capacity
  · simp [push, hsmall] at h
  · simp [push, hsmall]

theorem push_preserves_identity_and_capacity (v : Owner) (byte : UInt8) :
    SameOwner (push v byte).2 v ∧ (push v byte).2.capacity = v.capacity := by
  unfold push
  split <;> simp [SameOwner]

theorem push_preserves_profile (v : Owner) (byte : UInt8) (hw : WellFormed v) :
    WellFormed (push v byte).2 := by
  by_cases h : v.bytes.length < v.capacity
  · simp [push, h, WellFormed, hw.2]
    omega
  · simp [push, h, hw]


-- A hypothetical future growing wrapper reuses the bounded reserve and
-- non-growing push relations. The first ResourceProgram does not admit this
-- wrapper merely by checking the mathematical model.
def tryPush (v : Owner) (byte : UInt8) (accepted : Bool) : Status × Owner :=
  if v.bytes.length < v.capacity then push v byte
  else
    let r := reserveMore v 1 accepted
    if r.1 = .ok then push r.2 byte else r

theorem growing_push_spare (v : Owner) (byte : UInt8) (accepted : Bool)
    (h : v.bytes.length < v.capacity) :
    tryPush v byte accepted = (.ok, { v with bytes := v.bytes ++ [byte] }) := by
  simp [tryPush, h, push_success v byte h]

theorem growing_push_limit (v : Owner) (byte : UInt8) (accepted : Bool)
    (hw : WellFormed v) (atLimit : v.bytes.length = ProfileLimit) :
    tryPush v byte accepted = (.capacityLimit, v) := by
  have full : v.bytes.length = v.capacity := by
    have hl := hw.1
    have hc := hw.2
    omega
  have notSpare : ¬v.bytes.length < v.capacity := by omega
  have good : v.bytes.length + 1 ≤ MaxU64 := by
    unfold ProfileLimit MaxU64 at *
    omega
  have large : ProfileLimit < v.bytes.length + 1 := by omega
  simp [tryPush, notSpare, additional_policy_limit v 1 accepted hw good large]

theorem growing_push_success (v : Owner) (byte : UInt8) (hw : WellFormed v)
    (full : v.bytes.length = v.capacity) (space : v.bytes.length < ProfileLimit) :
    tryPush v byte true = (.ok, { v with capacity := v.bytes.length + 1, bytes := v.bytes ++ [byte] }) := by
  have notSpare : ¬v.bytes.length < v.capacity := by omega
  have good : v.bytes.length + 1 ≤ MaxU64 := by
    unfold ProfileLimit MaxU64 at *
    omega
  have grow : v.capacity < v.bytes.length + 1 := by omega
  have bound : v.bytes.length + 1 ≤ ProfileLimit := by omega
  simp [tryPush, notSpare, additional_no_wrap v 1 true hw good,
        bounded_growth_success v (v.bytes.length + 1) grow bound, push]

theorem growing_push_denied (v : Owner) (byte : UInt8) (hw : WellFormed v)
    (full : v.bytes.length = v.capacity) (space : v.bytes.length < ProfileLimit) :
    tryPush v byte false = (.denied, v) := by
  have notSpare : ¬v.bytes.length < v.capacity := by omega
  have good : v.bytes.length + 1 ≤ MaxU64 := by
    unfold ProfileLimit MaxU64 at *
    omega
  have grow : v.capacity < v.bytes.length + 1 := by omega
  have bound : v.bytes.length + 1 ≤ ProfileLimit := by omega
  simp [tryPush, notSpare, additional_no_wrap v 1 false hw good,
        bounded_growth_denied v (v.bytes.length + 1) grow bound]

theorem growing_push_failure_frame (v : Owner) (byte : UInt8) (accepted : Bool)
    (hw : WellFormed v) (h : (tryPush v byte accepted).1 ≠ .ok) :
    (tryPush v byte accepted).2 = v := by
  by_cases spare : v.bytes.length < v.capacity
  · simp [growing_push_spare v byte accepted spare] at h
  · have full : v.bytes.length = v.capacity := by
      have hl := hw.1
      omega
    by_cases atLimit : v.bytes.length = ProfileLimit
    · simp [growing_push_limit v byte accepted hw atLimit]
    · have space : v.bytes.length < ProfileLimit := by
        have hc := hw.2
        omega
      cases accepted
      · simp [growing_push_denied v byte hw full space]
      · simp [growing_push_success v byte hw full space] at h

theorem growing_push_preserves_profile (v : Owner) (byte : UInt8) (accepted : Bool)
    (hw : WellFormed v) : WellFormed (tryPush v byte accepted).2 := by
  by_cases spare : v.bytes.length < v.capacity
  · simpa [tryPush, spare] using push_preserves_profile v byte hw
  · have full : v.bytes.length = v.capacity := by
      have hl := hw.1
      omega
    by_cases atLimit : v.bytes.length = ProfileLimit
    · simp [growing_push_limit v byte accepted hw atLimit, hw]
    · have space : v.bytes.length < ProfileLimit := by
        have hc := hw.2
        omega
      cases accepted
      · simp [growing_push_denied v byte hw full space, hw]
      · simp [growing_push_success v byte hw full space, WellFormed]
        omega

theorem growing_push_exact_success (v : Owner) (byte : UInt8) (accepted : Bool)
    (hw : WellFormed v) (h : (tryPush v byte accepted).1 = .ok) :
    SameOwner (tryPush v byte accepted).2 v ∧ (tryPush v byte accepted).2.bytes = v.bytes ++ [byte] := by
  by_cases spare : v.bytes.length < v.capacity
  · simp [growing_push_spare v byte accepted spare, SameOwner]
  · have full : v.bytes.length = v.capacity := by
      have hl := hw.1
      omega
    by_cases atLimit : v.bytes.length = ProfileLimit
    · simp [growing_push_limit v byte accepted hw atLimit] at h
    · have space : v.bytes.length < ProfileLimit := by
        have hc := hw.2
        omega
      cases accepted
      · simp [growing_push_denied v byte hw full space] at h
      · simp [growing_push_success v byte hw full space, SameOwner]
def read (v : Owner) (i : Nat) : Option UInt8 := v.bytes[i]?

theorem read_none_exact (v : Owner) (i : Nat) : read v i = none ↔ v.bytes.length ≤ i := by
  simp [read]

theorem read_initialized_bound (v : Owner) (i : Nat) (byte : UInt8)
    (h : read v i = some byte) : i < v.bytes.length := by
  by_cases small : i < v.bytes.length
  · exact small
  · have large := Nat.le_of_not_gt small
    rw [(read_none_exact v i).2 large] at h
    contradiction

theorem spare_capacity_not_readable (v : Owner) (i : Nat)
    (notInitialized : v.bytes.length ≤ i) (_ : i < v.capacity) : read v i = none :=
  (read_none_exact v i).2 notInitialized

theorem reserve_read_frame (v : Owner) (target : Nat) (accepted : Bool) (i : Nat) :
    read (reserveTotal v target accepted).2 i = read v i := by
  unfold read
  rw [(bounded_preserves_identity_and_bytes v target accepted).2]

theorem push_old_index (v : Owner) (byte : UInt8) (i : Nat)
    (h : i < v.bytes.length) : read (push v byte).2 i = read v i := by
  unfold read push
  split
  · exact List.getElem?_append_left h
  · rfl

theorem push_new_index (v : Owner) (byte : UInt8) (h : v.bytes.length < v.capacity) :
    read (push v byte).2 v.bytes.length = some byte := by
  rw [push_success v byte h]
  unfold read
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

-- A frame stands for any distinct retained peer. These local operations
-- have no authority over it, including on failure.
structure PairState where
  focus : Owner
  peer : Owner
  deriving DecidableEq, Repr

def reserveFocus (s : PairState) (target : Nat) (accepted : Bool) : Status × PairState :=
  let r := reserveTotal s.focus target accepted
  (r.1, { s with focus := r.2 })

def pushFocus (s : PairState) (byte : UInt8) : Status × PairState :=
  let r := push s.focus byte
  (r.1, { s with focus := r.2 })

theorem reserve_peer_frame (s : PairState) (target : Nat) (accepted : Bool) :
    (reserveFocus s target accepted).2.peer = s.peer := rfl

theorem push_peer_frame (s : PairState) (byte : UInt8) :
    (pushFocus s byte).2.peer = s.peer := rfl

theorem reserve_entire_failure_frame (s : PairState) (target : Nat) (accepted : Bool)
    (h : (reserveFocus s target accepted).1 ≠ .ok) :
    (reserveFocus s target accepted).2 = s := by
  change (reserveTotal s.focus target accepted).1 ≠ .ok at h
  change { focus := (reserveTotal s.focus target accepted).2, peer := s.peer } = s
  rw [bounded_failure_frame s.focus target accepted h]

theorem push_entire_failure_frame (s : PairState) (byte : UInt8)
    (h : (pushFocus s byte).1 ≠ .ok) : (pushFocus s byte).2 = s := by
  change (push s.focus byte).1 ≠ .ok at h
  change { focus := (push s.focus byte).2, peer := s.peer } = s
  rw [push_failure_frame s.focus byte h]

theorem reserve_keeps_distinct_peer (s : PairState) (target : Nat) (accepted : Bool)
    (distinct : ¬ SameOwner s.focus s.peer) :
    ¬ SameOwner (reserveFocus s target accepted).2.focus (reserveFocus s target accepted).2.peer := by
  intro same
  change (reserveTotal s.focus target accepted).2.identity = s.peer.identity at same
  have retained := (bounded_preserves_identity_and_bytes s.focus target accepted).1
  unfold SameOwner at retained distinct
  exact distinct (retained.symm.trans same)

theorem push_keeps_distinct_peer (s : PairState) (byte : UInt8)
    (distinct : ¬ SameOwner s.focus s.peer) :
    ¬ SameOwner (pushFocus s byte).2.focus (pushFocus s byte).2.peer := by
  intro same
  change (push s.focus byte).2.identity = s.peer.identity at same
  have retained := (push_preserves_identity_and_capacity s.focus byte).1
  unfold SameOwner at retained distinct
  exact distinct (retained.symm.trans same)
-- Logical identity is minted even when the sequence and capacity are empty.
-- Transfer does not mint a new identity; equal contents are not provenance.
def newEmpty (next : Nat) : Owner × Nat :=
  ({ identity := next, bytes := [], capacity := 0 }, next + 1)

def transfer (v : Owner) : Owner := v

theorem empty_fresh_wellformed (next : Nat) :
    WellFormed (newEmpty next).1 ∧ (newEmpty next).1.identity = next ∧
    (newEmpty next).2 = next + 1 := by
  simp [newEmpty, WellFormed, ProfileLimit]

theorem empty_not_in_retired_lineage (next : Nat) (lineage : List Nat)
    (h : ∀ i ∈ lineage, i < next) : (newEmpty next).1.identity ∉ lineage := by
  intro member
  exact Nat.lt_irrefl next (h next member)

theorem consecutive_empty_owners_distinct (next : Nat) :
    (newEmpty next).1.bytes = (newEmpty (newEmpty next).2).1.bytes ∧
    (newEmpty next).1.capacity = (newEmpty (newEmpty next).2).1.capacity ∧
    ¬ SameOwner (newEmpty next).1 (newEmpty (newEmpty next).2).1 := by
  simp [newEmpty, SameOwner]

theorem transfer_keeps_owner (v : Owner) :
    SameOwner (transfer v) v ∧ (transfer v).bytes = v.bytes ∧ (transfer v).capacity = v.capacity := by
  simp [SameOwner, transfer]

theorem transferred_empty_is_not_fresh (next : Nat) :
    (transfer (newEmpty next).1).identity < (newEmpty next).2 := by
  simp [transfer, newEmpty]

#print axioms primitive_noop
#print axioms primitive_growth
#print axioms primitive_denial
#print axioms primitive_failure_frame
#print axioms primitive_preserves_identity_and_bytes
#print axioms in_bound_primitive_profile
#print axioms above_profile_primitive_success
#print axioms above_primitive_limit_failure
#print axioms status_code_injective
#print axioms bounded_limit
#print axioms bounded_noop
#print axioms bounded_growth_success
#print axioms bounded_growth_denied
#print axioms bounded_outcomes
#print axioms bounded_success_iff
#print axioms bounded_denied_iff
#print axioms bounded_failure_frame
#print axioms bounded_status_domain
#print axioms bounded_success_capacity
#print axioms bounded_preserves_identity_and_bytes
#print axioms bounded_preserves_profile
#print axioms bounded_policy_is_not_primitive_refusal
#print axioms checked_addition_guard
#print axioms additional_overflow_frame
#print axioms additional_no_wrap
#print axioms additional_failure_frame
#print axioms additional_policy_limit
#print axioms push_success
#print axioms push_full_frame
#print axioms push_success_iff
#print axioms push_failure_frame
#print axioms push_preserves_identity_and_capacity
#print axioms push_preserves_profile
#print axioms growing_push_spare
#print axioms growing_push_limit
#print axioms growing_push_success
#print axioms growing_push_denied
#print axioms growing_push_failure_frame
#print axioms growing_push_preserves_profile
#print axioms growing_push_exact_success
#print axioms read_none_exact
#print axioms read_initialized_bound
#print axioms spare_capacity_not_readable
#print axioms reserve_read_frame
#print axioms push_old_index
#print axioms push_new_index
#print axioms reserve_peer_frame
#print axioms push_peer_frame
#print axioms reserve_entire_failure_frame
#print axioms push_entire_failure_frame
#print axioms reserve_keeps_distinct_peer
#print axioms push_keeps_distinct_peer
#print axioms empty_fresh_wellformed
#print axioms empty_not_in_retired_lineage
#print axioms consecutive_empty_owners_distinct
#print axioms transfer_keeps_owner
#print axioms transferred_empty_is_not_fresh

end CompositionalByteApi
