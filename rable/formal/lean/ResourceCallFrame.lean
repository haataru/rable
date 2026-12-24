import Lean

/-! A pure logical resource map for one abstract call boundary.
    Keys are logical identities, not addresses or source binding slots.
    The frame tags describe authority over one resource during the call. -/
namespace ResourceCallFrame

inductive Scope where
  | caller
  | taken
  | shared
  | exclusive
  deriving DecidableEq, Repr

structure Payload where
  bytes : List UInt8
  capacity : Nat
  deriving DecidableEq, Repr

def Payload.Valid (p : Payload) : Prop :=
  p.bytes.length ≤ p.capacity ∧ p.capacity ≤ 64

structure Entry where
  scope : Scope
  payload : Payload
  deriving DecidableEq, Repr

structure State where
  next : Nat
  entries : Nat → Option Entry

def Valid (s : State) : Prop :=
  ∀ id e, s.entries id = some e → id < s.next ∧ e.payload.Valid

def replace (s : State) (id : Nat) (e : Option Entry) : State :=
  { s with entries := fun k => if k = id then e else s.entries k }

theorem replace_here (s : State) (id : Nat) (e : Option Entry) :
    (replace s id e).entries id = e := by
  simp [replace]

theorem replace_peer (s : State) (id peer : Nat) (e : Option Entry)
    (different : peer ≠ id) :
    (replace s id e).entries peer = s.entries peer := by
  simp [replace, different]

theorem replace_valid (s : State) (id : Nat) (e : Option Entry)
    (hs : Valid s) (hv : ∀ a, e = some a → id < s.next ∧ a.payload.Valid) :
    Valid (replace s id e) := by
  intro k a h
  by_cases same : k = id
  · subst k
    rw [replace_here] at h
    exact hv a h
  · rw [replace_peer s id k e same] at h
    exact hs k a h

-- Caller visibility is separate from the identity stored in the map.
def callerView (s : State) (id : Nat) : Option Payload :=
  match s.entries id with
  | some ⟨.caller, payload⟩ => some payload
  | _ => none

def retag (s : State) (id : Nat) (p : Payload) (scope : Scope) : State :=
  replace s id (some ⟨scope, p⟩)

def mint (s : State) : State :=
  { next := s.next + 1,
    entries := (replace s s.next (some ⟨.taken, ⟨[], 0⟩⟩)).entries }

theorem valid_fresh_slot (s : State) (hs : Valid s) :
    s.entries s.next = none := by
  cases h : s.entries s.next with
  | none => rfl
  | some e => exact False.elim (Nat.lt_irrefl _ (hs _ e h).1)

theorem mint_valid (s : State) (hs : Valid s) : Valid (mint s) := by
  intro id e h
  change (replace s s.next (some ⟨.taken, ⟨[], 0⟩⟩)).entries id = some e at h
  by_cases same : id = s.next
  · subst id
    rw [replace_here] at h
    cases h
    simp [mint, Payload.Valid]
  · rw [replace_peer _ _ _ _ same] at h
    have old := hs id e h
    exact ⟨Nat.lt.step old.1, old.2⟩

theorem mint_preserves_lower_entries (s : State) (id : Nat) (h : id < s.next) :
    (mint s).entries id = s.entries id := by
  exact replace_peer s s.next id _ (Nat.ne_of_lt h)

theorem mint_exposes_exact_new_resource (s : State) :
    (mint s).entries s.next = some ⟨.taken, ⟨[], 0⟩⟩ ∧
    (mint s).next = s.next + 1 := by
  exact ⟨replace_here _ _ _, rfl⟩

-- Legal abstract steps. Put requires a live exclusive borrow; the payload
-- transition itself is constrained by a separately proved library contract.
-- Neither transfer nor borrow nor drop changes the high-water marker.
inductive Step (entryNext : Nat) : State → State → Prop where
  | take (s : State) (id : Nat) (p : Payload)
      (h : s.entries id = some ⟨.caller, p⟩) :
      Step entryNext s (retag s id p .taken)
  | borrowShared (s : State) (id : Nat) (p : Payload)
      (h : s.entries id = some ⟨.caller, p⟩) :
      Step entryNext s (retag s id p .shared)
  | borrowExclusive (s : State) (id : Nat) (p : Payload)
      (h : s.entries id = some ⟨.caller, p⟩) :
      Step entryNext s (retag s id p .exclusive)
  | put (s : State) (id : Nat) (old new : Payload)
      (h : s.entries id = some ⟨.exclusive, old⟩) (hn : new.Valid) :
      Step entryNext s (retag s id new .exclusive)
  | updateTaken (s : State) (id : Nat) (old new : Payload)
      (h : s.entries id = some ⟨.taken, old⟩) (hn : new.Valid) :
      Step entryNext s (retag s id new .taken)
  | endShared (s : State) (id : Nat) (p : Payload)
      (h : s.entries id = some ⟨.shared, p⟩) :
      Step entryNext s (retag s id p .caller)
  | endExclusive (s : State) (id : Nat) (p : Payload)
      (h : s.entries id = some ⟨.exclusive, p⟩) :
      Step entryNext s (retag s id p .caller)
  | consume (s : State) (id : Nat) (p : Payload)
      (h : s.entries id = some ⟨.taken, p⟩) :
      Step entryNext s (replace s id none)
  | returnTransfer (s : State) (id : Nat) (p : Payload)
      (h : s.entries id = some ⟨.taken, p⟩) (origin : id < entryNext) :
      Step entryNext s (retag s id p .caller)
  | create (s : State) : Step entryNext s (mint s)
  | returnFresh (s : State) (id : Nat) (p : Payload)
      (h : s.entries id = some ⟨.taken, p⟩) (fresh : entryNext ≤ id) :
      Step entryNext s (retag s id p .caller)

theorem retag_valid (s : State) (id : Nat) (old : Entry) (p : Payload)
    (scope : Scope) (hs : Valid s) (h : s.entries id = some old) (hp : p.Valid) :
    Valid (retag s id p scope) := by
  apply replace_valid _ _ _ hs
  intro a ha
  cases ha
  exact ⟨(hs id old h).1, hp⟩

theorem step_valid (entryNext : Nat) (s t : State)
    (hs : Valid s) (h : Step entryNext s t) : Valid t := by
  cases h with
  | take id p h => exact retag_valid _ _ _ _ _ hs h (hs _ _ h).2
  | borrowShared id p h => exact retag_valid _ _ _ _ _ hs h (hs _ _ h).2
  | borrowExclusive id p h => exact retag_valid _ _ _ _ _ hs h (hs _ _ h).2
  | put id old new h hn => exact retag_valid _ _ _ _ _ hs h hn
  | updateTaken id old new h hn => exact retag_valid _ _ _ _ _ hs h hn
  | endShared id p h => exact retag_valid _ _ _ _ _ hs h (hs _ _ h).2
  | endExclusive id p h => exact retag_valid _ _ _ _ _ hs h (hs _ _ h).2
  | consume id p h =>
    apply replace_valid _ _ _ hs
    intro a ha
    contradiction
  | returnTransfer id p h origin => exact retag_valid _ _ _ _ _ hs h (hs _ _ h).2
  | create => exact mint_valid _ hs
  | returnFresh id p h fresh => exact retag_valid _ _ _ _ _ hs h (hs _ _ h).2

theorem step_highwater_monotone (entryNext : Nat) (s t : State)
    (h : Step entryNext s t) : s.next ≤ t.next := by
  cases h <;> simp [retag, replace, mint]

-- Every update of an existing identity requires its old entry; mint is
-- restricted to the high-water slot. Thus a removed low identity cannot
-- reappear in any subsequent legal step.
theorem replace_existing_preserves_absence (s : State) (id focus : Nat)
    (old : Entry) (new : Option Entry)
    (absent : s.entries id = none) (live : s.entries focus = some old) :
    (replace s focus new).entries id = none := by
  by_cases same : id = focus
  · subst focus
    rw [absent] at live
    contradiction
  · exact (replace_peer _ _ _ _ same).trans absent

theorem retired_stays_absent (entryNext : Nat) (s t : State) (id : Nat)
    (older : id < s.next) (absent : s.entries id = none)
    (h : Step entryNext s t) : t.entries id = none := by
  cases h <;> first
  | exact (mint_preserves_lower_entries _ id older).trans absent
  | exact replace_existing_preserves_absence _ _ _ _ _ absent (by assumption)
  | apply replace_existing_preserves_absence _ _ _ _ _ absent
    assumption

inductive Trace (entryNext : Nat) : State → State → Prop where
  | nil (s : State) : Trace entryNext s s
  | snoc (s t u : State) : Trace entryNext s t → Step entryNext t u → Trace entryNext s u

theorem trace_valid (entryNext : Nat) (s t : State) (h : Trace entryNext s t)
    (hs : Valid s) : Valid t := by
  induction h with
  | nil => exact hs
  | snoc b c prev last ih => exact step_valid _ _ _ ih last

theorem trace_highwater_monotone (entryNext : Nat) (s t : State)
    (h : Trace entryNext s t) : s.next ≤ t.next := by
  induction h with
  | nil => exact Nat.le_refl _
  | snoc b c prev last ih => exact Nat.le_trans ih (step_highwater_monotone _ _ _ last)

theorem trace_retired_stays_absent (entryNext : Nat) (s t : State)
    (h : Trace entryNext s t) (id : Nat)
    (older : id < s.next) (absent : s.entries id = none) : t.entries id = none := by
  induction h with
  | nil => exact absent
  | snoc b c prev last ih =>
    exact retired_stays_absent _ _ _ id
      (Nat.lt_of_lt_of_le older (trace_highwater_monotone _ _ _ prev)) ih last

theorem take_hides_and_preserves_identity (s : State) (id : Nat) (p : Payload) :
    callerView (retag s id p .taken) id = none ∧
    (retag s id p .taken).entries id = some ⟨.taken, p⟩ := by
  constructor
  · simp [callerView, retag, replace]
  · exact replace_here _ _ _

theorem transfer_return_exposes_final_payload (s : State) (id : Nat) (p : Payload) :
    callerView (retag s id p .caller) id = some p := by
  simp [callerView, retag, replace]

theorem transfer_return_not_fresh (entryNext id : Nat) (h : id < entryNext) :
    ¬ entryNext ≤ id := Nat.not_le.mpr h

theorem consume_hides_owner (s : State) (id : Nat) :
    callerView (replace s id none) id = none ∧
    (replace s id none).entries id = none := by
  simp [callerView, replace]

theorem borrow_mutate_return_frame (s : State) (id peer : Nat) (old new : Payload)
    (different : peer ≠ id) :
    let borrowed := retag s id old .exclusive
    let changed := retag borrowed id new .exclusive
    let returned := retag changed id new .caller
    callerView returned id = some new ∧
    returned.entries peer = s.entries peer ∧ returned.next = s.next := by
  simp [callerView, retag, replace, different]

theorem borrow_shared_roundtrip (s : State) (id : Nat) (p : Payload)
    (h : s.entries id = some ⟨.caller, p⟩) :
    (retag (retag s id p .shared) id p .caller).entries = s.entries := by
  funext k
  by_cases same : k = id
  · subst k
    simp [retag, replace, h]
  · simp [retag, replace, same]

theorem take_mutate_return_frame (s : State) (id peer : Nat) (old new : Payload)
    (different : peer ≠ id) :
    let taken := retag s id old .taken
    let changed := retag taken id new .taken
    let returned := retag changed id new .caller
    callerView returned id = some new ∧
    returned.entries peer = s.entries peer ∧ returned.next = s.next := by
  simp [callerView, retag, replace, different]

theorem fresh_return_preserves_old_peer (s : State) (peer : Nat) (h : peer < s.next) :
    let returned := retag (mint s) s.next ⟨[], 0⟩ .caller
    callerView returned s.next = some ⟨[], 0⟩ ∧
    returned.entries peer = s.entries peer ∧ returned.next = s.next + 1 := by
  have different := Nat.ne_of_lt h
  simp [callerView, retag, mint, replace, different]

-- The only step that can populate a vacant key is mint at exactly its
-- entry high-water. This statement does not require the payload to remain
-- empty after subsequent ordinary updates.
theorem new_identity_only_mint (entryNext : Nat) (s t : State) (id : Nat) (e : Entry)
    (absent : s.entries id = none) (present : t.entries id = some e)
    (h : Step entryNext s t) :
    id = s.next ∧ t.next = s.next + 1 := by
  cases h
  case create =>
    constructor
    · by_cases same : id = s.next
      · exact same
      · change (replace s s.next (some ⟨.taken, ⟨[], 0⟩⟩)).entries id = some e at present
        rw [replace_peer _ _ _ _ same, absent] at present
        contradiction
    · rfl
  all_goals
    change (replace _ _ _).entries id = some e at present
    have impossible : some e = none := present.symm.trans
      (replace_existing_preserves_absence _ _ _ _ _ absent (by assumption))
    contradiction

-- If a key first appears during a finite permitted trace, an actual
-- generation step witnesses its creation (not merely a content change).
theorem trace_birth (entryNext : Nat) (s t : State) (h : Trace entryNext s t)
    (id : Nat) (e : Entry) (absent : s.entries id = none)
    (present : t.entries id = some e) :
    ∃ before after : State, Trace entryNext s before ∧
      Step entryNext before after ∧ id = before.next ∧
      after.next = before.next + 1 := by
  induction h generalizing e with
  | nil => rw [absent] at present; contradiction
  | snoc b c prev last ih =>
    cases mid : b.entries id with
    | none =>
      have birth := new_identity_only_mint _ _ _ _ _ mid present last
      exact ⟨b, c, prev, last, birth⟩
    | some old => exact ih old mid

theorem fresh_return_has_birth (s t : State) (id : Nat) (e : Entry)
    (hs : Valid s) (fresh : s.next ≤ id)
    (trace : Trace s.next s t) (present : t.entries id = some e) :
    ∃ before after : State, Trace s.next s before ∧
      Step s.next before after ∧ id = before.next ∧
      after.next = before.next + 1 := by
  have absent : s.entries id = none := by
    cases he : s.entries id with
    | none => rfl
    | some old => exact False.elim ((Nat.not_lt.mpr fresh) (hs id old he).1)
  exact trace_birth _ _ _ trace id e absent present

theorem consumed_never_returns (entryNext : Nat) (s t : State) (id : Nat)
    (h : id < s.next) (trace : Trace entryNext (replace s id none) t) :
    callerView t id = none ∧ t.entries id = none := by
  have absent := trace_retired_stays_absent _ _ _ trace id h (replace_here _ _ _)
  simp [callerView, absent]

theorem shared_cannot_have_exclusive_authority (s : State) (id : Nat) (p q : Payload)
    (h : s.entries id = some ⟨.shared, p⟩) :
    s.entries id ≠ some ⟨.exclusive, q⟩ := by
  rw [h]
  intro equal
  cases equal

theorem failed_borrow_mutation_entire_map_frame (s : State) (id : Nat) (p : Payload)
    (h : s.entries id = some ⟨.caller, p⟩) :
    (retag (retag (retag s id p .exclusive) id p .exclusive) id p .caller).entries =
      s.entries := by
  funext k
  by_cases same : k = id
  · subst k
    simp [retag, replace, h]
  · simp [retag, replace, same]

-- Witness the three normal call shapes by legal steps, not by arbitrary
-- map replacements; non-successful operations use unchanged payload.
theorem exclusive_borrow_legal_trace (s : State) (id : Nat) (old new : Payload)
    (live : s.entries id = some ⟨.caller, old⟩) (hn : new.Valid) :
    Trace s.next s (retag (retag (retag s id old .exclusive) id new .exclusive) id new .caller) := by
  apply Trace.snoc
  · apply Trace.snoc
    · exact Trace.snoc _ _ _ (Trace.nil _) (Step.borrowExclusive _ _ _ live)
    · exact Step.put _ _ _ _ (replace_here _ _ _) hn
  · exact Step.endExclusive _ _ _ (replace_here _ _ _)

theorem transfer_legal_trace (s : State) (id : Nat) (old new : Payload)
    (live : s.entries id = some ⟨.caller, old⟩) (older : id < s.next) (hn : new.Valid) :
    Trace s.next s (retag (retag (retag s id old .taken) id new .taken) id new .caller) := by
  apply Trace.snoc
  · apply Trace.snoc
    · exact Trace.snoc _ _ _ (Trace.nil _) (Step.take _ _ _ live)
    · exact Step.updateTaken _ _ _ _ (replace_here _ _ _) hn
  · exact Step.returnTransfer _ _ _ (replace_here _ _ _) older

theorem fresh_return_legal_trace (s : State) :
    Trace s.next s (retag (mint s) s.next ⟨[], 0⟩ .caller) := by
  apply Trace.snoc
  · exact Trace.snoc _ _ _ (Trace.nil _) (Step.create _)
  · exact Step.returnFresh _ _ _ (mint_exposes_exact_new_resource s).1 (Nat.le_refl _)

theorem consume_legal_trace (s : State) (id : Nat) (p : Payload)
    (live : s.entries id = some ⟨.caller, p⟩) :
    Trace s.next s (replace (retag s id p .taken) id none) := by
  apply Trace.snoc
  · exact Trace.snoc _ _ _ (Trace.nil _) (Step.take _ _ _ live)
  · exact Step.consume _ _ _ (replace_here _ _ _)

#print axioms replace_here
#print axioms replace_peer
#print axioms replace_valid
#print axioms valid_fresh_slot
#print axioms mint_valid
#print axioms mint_preserves_lower_entries
#print axioms mint_exposes_exact_new_resource
#print axioms retag_valid
#print axioms step_valid
#print axioms step_highwater_monotone
#print axioms replace_existing_preserves_absence
#print axioms retired_stays_absent
#print axioms trace_valid
#print axioms trace_highwater_monotone
#print axioms trace_retired_stays_absent
#print axioms take_hides_and_preserves_identity
#print axioms transfer_return_exposes_final_payload
#print axioms transfer_return_not_fresh
#print axioms consume_hides_owner
#print axioms borrow_mutate_return_frame
#print axioms borrow_shared_roundtrip
#print axioms take_mutate_return_frame
#print axioms fresh_return_preserves_old_peer

#print axioms new_identity_only_mint
#print axioms trace_birth
#print axioms fresh_return_has_birth
#print axioms consumed_never_returns
#print axioms shared_cannot_have_exclusive_authority
#print axioms failed_borrow_mutation_entire_map_frame

#print axioms exclusive_borrow_legal_trace
#print axioms transfer_legal_trace
#print axioms fresh_return_legal_trace
#print axioms consume_legal_trace

end ResourceCallFrame
