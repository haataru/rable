import Utf8OwnerModel

/-! Independent linear-binding model for the first owning UTF-8 Result.
A slot is a logical binding, not a physical native storage slot. A wrapper
contains exactly one tagged owner; transfer invalidates an old binding and
preserves the allocation identity. A Pending wrapper permits only its
consuming match. Other ownership operations require Ready (no pending
wrapper). No allocation or destructor implementation is modeled.
-/
namespace OwningUtf8ResultModel
open Utf8OwnerModel

inductive Tag where
  | ok | err
  deriving DecidableEq, Repr

inductive Tagged where
  | ok (owner : Owner)
  | err (owner : Owner)
  deriving DecidableEq, Repr

def Tagged.owner : Tagged → Owner
  | .ok o | .err o => o

def Tagged.kind : Tagged → Tag
  | .ok _ => .ok
  | .err _ => .err

-- Decide from the present complete initialized sequence, not a previous
-- query or logical capacity. The unsuccessful branch returns the original
-- Bytes owner rather than dropping it or constructing another allocation.
def choose (o : Owner) : Tagged :=
  if valid o.contents then .ok {o with phase := .text} else .err o

theorem ok_iff_valid (o : Owner) :
    (choose o).kind = .ok ↔ Grammar o.contents := by
  constructor
  · intro h
    unfold choose at h
    split at h
    · rename_i predicate
      exact scanner_sound _ predicate
    · contradiction
  · intro h
    simp [choose, Tagged.kind,grammar_complete _ h]

theorem err_iff_invalid (o : Owner) :
    (choose o).kind = .err ↔ ¬ Grammar o.contents := by
  constructor
  · intro h validGrammar
    have result := (ok_iff_valid o).mpr validGrammar
    rw [h] at result
    contradiction
  · intro invalid
    by_cases h : valid o.contents = true
    · exact False.elim (invalid (scanner_sound _ h))
    · simp [choose, Tagged.kind, h]

theorem choose_ok_exact (o : Owner) (grammar : Grammar o.contents) :
    choose o = .ok {o with phase := .text} := by
  simp [choose, grammar_complete _ grammar]

theorem choose_err_exact (o : Owner) (bad : ¬ Grammar o.contents) :
    choose o = .err o := by
  have invalid : valid o.contents ≠ true := by
    intro h
    exact bad (scanner_sound _ h)
  simp [choose, invalid]

theorem choose_storage_frame (o : Owner) :
    (choose o).owner.id = o.id ∧ (choose o).owner.capacity = o.capacity ∧
    (choose o).owner.contents = o.contents := by
  unfold choose
  split <;> exact ⟨rfl,rfl,rfl⟩

theorem chosen_phase (o : Owner) (phase : o.phase = .bytes) :
    match choose o with
    | .ok text => text.phase = .text ∧ Grammar text.contents
    | .err bytes => bytes.phase = .bytes ∧ ¬ Grammar bytes.contents := by
  by_cases good : valid o.contents = true
  · rw [choose_ok_exact o (scanner_sound _ good)]
    exact ⟨rfl,scanner_sound _ good⟩
  · have bad : ¬ Grammar o.contents := fun h => good (grammar_complete _ h)
    rw [choose_err_exact o bad]
    exact ⟨phase,bad⟩

theorem empty_is_ok (id cap : Nat) :
    choose {id,capacity := cap,contents := [],phase := .bytes} =
    .ok {id,capacity := cap,contents := [],phase := .text} :=
  choose_ok_exact _ Grammar.empty

-- Concrete RFC byte cases are included independently of native code.
theorem concrete_invalid_byte_is_err (id cap : Nat) :
    choose {id,capacity := cap,contents := [255],phase := .bytes} =
    .err {id,capacity := cap,contents := [255],phase := .bytes} := by
  simp [choose, valid.eq_def, ascii, two, three, four, continuation, inRange]

theorem concrete_valid_multibyte_is_ok (id cap : Nat) :
    choose {id,capacity := cap,contents := [226,130,172],phase := .bytes} =
    .ok {id,capacity := cap,contents := [226,130,172],phase := .text} := by
  simp [choose, valid.eq_def, ascii, two, three, four, continuation, inRange]

inductive Slot where
  | vacant
  | live (owner : Owner)
  | wrapped (result : Tagged)
  deriving DecidableEq, Repr

def Slot.id : Slot → Option Nat
  | .vacant => none
  | .live o => some o.id
  | .wrapped t => some t.owner.id

def Bindings (n : Nat) := Fin n → Slot

structure State (n : Nat) where
  slots : Bindings n
  pending : Option (Fin n)

def UniqueOwners {n : Nat} (slots : Bindings n) : Prop :=
  ∀ i j id, (slots i).id = some id → (slots j).id = some id → i = j

-- Move between two logical names: the old binding is vacant, the new one
-- stores the sole payload. The separate identity theorem is parameterized
-- by the new slot's preserved allocation identity.
def move {n : Nat} (slots : Bindings n) (src dst : Fin n) (newSlot : Slot) : Bindings n :=
  fun i => if i = src then .vacant else if i = dst then newSlot else slots i

theorem move_source {n : Nat} (slots : Bindings n) (src dst : Fin n) (newSlot : Slot) :
    move slots src dst newSlot src = .vacant := by simp [move]

theorem move_destination {n : Nat} (slots : Bindings n) (src dst : Fin n)
    (newSlot : Slot) (different : src ≠ dst) :
    move slots src dst newSlot dst = newSlot := by simp [move, Ne.symm different]

theorem move_peer {n : Nat} (slots : Bindings n) (src dst peer : Fin n)
    (newSlot : Slot) (hsrc : peer ≠ src) (hdst : peer ≠ dst) :
    move slots src dst newSlot peer = slots peer := by simp [move,hsrc,hdst]

theorem move_unique {n : Nat} (slots : Bindings n) (src dst : Fin n)
    (newSlot : Slot) (id : Nat) (different : src ≠ dst)
    (unique : UniqueOwners slots) (sourceId : (slots src).id = some id)
    (destinationId : newSlot.id = some id) :
    UniqueOwners (move slots src dst newSlot) := by
  intro i j k hi hj
  have iLive : i ≠ src := by
    intro eq
    subst i
    simp [move, Slot.id] at hi
  have jLive : j ≠ src := by
    intro eq
    subst j
    simp [move, Slot.id] at hj
  by_cases iDest : i = dst
  · subst i
    rw [move_destination slots src dst newSlot different, destinationId] at hi
    have key : id = k := Option.some.inj hi
    by_cases jDest : j = dst
    · exact jDest.symm
    · rw [move_peer slots src dst j newSlot jLive jDest] at hj
      have impossible := unique src j k (by simpa [key] using sourceId) hj
      exact False.elim (jLive impossible.symm)
  · by_cases jDest : j = dst
    · subst j
      rw [move_destination slots src dst newSlot different, destinationId] at hj
      have key : id = k := Option.some.inj hj
      rw [move_peer slots src dst i newSlot iLive iDest] at hi
      have impossible := unique i src k hi (by simpa [key] using sourceId)
      exact False.elim (iLive impossible)
    · rw [move_peer slots src dst i newSlot iLive iDest] at hi
      rw [move_peer slots src dst j newSlot jLive jDest] at hj
      exact unique i j k hi hj

def Ready {n : Nat} (s : State n) : Prop := s.pending = none

instance {n : Nat} (s : State n) : Decidable (Ready s) := by
  unfold Ready
  infer_instance

def CanConvert {n : Nat} (s : State n) (src wrapper : Fin n) (o : Owner) : Prop :=
  Ready s ∧ src ≠ wrapper ∧ s.slots src = .live o ∧
    s.slots wrapper = .vacant ∧ o.phase = .bytes ∧ validStorage o = true

instance {n : Nat} (s : State n) (src wrapper : Fin n) (o : Owner) :
    Decidable (CanConvert s src wrapper o) := by
  unfold CanConvert
  infer_instance

def converted {n : Nat} (s : State n) (src wrapper : Fin n) (o : Owner) : State n :=
  {slots := move s.slots src wrapper (.wrapped (choose o)), pending := some wrapper}

def tryConvert {n : Nat} (s : State n) (src wrapper : Fin n) : Option (State n) :=
  match s.slots src with
  | .live o => if CanConvert s src wrapper o then some (converted s src wrapper o) else none
  | _ => none

theorem convert_exact {n : Nat} (s out : State n) (src wrapper : Fin n)
    (h : tryConvert s src wrapper = some out) :
    ∃ o, CanConvert s src wrapper o ∧ out = converted s src wrapper o := by
  cases hsrc : s.slots src with
  | vacant => simp [tryConvert,hsrc] at h
  | wrapped t => simp [tryConvert,hsrc] at h
  | live o =>
    simp only [tryConvert,hsrc] at h
    split at h
    · rename_i guard
      exact ⟨o,guard,(Option.some.inj h).symm⟩
    · contradiction

theorem convert_accepts {n : Nat} (s : State n) (src wrapper : Fin n) (o : Owner)
    (allowed : CanConvert s src wrapper o) :
    tryConvert s src wrapper = some (converted s src wrapper o) := by
  simp [tryConvert, allowed.2.2.1, allowed]

theorem convert_pending_payload {n : Nat} (s out : State n) (src wrapper : Fin n)
    (h : tryConvert s src wrapper = some out) :
    ∃ o, s.slots src = .live o ∧ o.phase = .bytes ∧
      out.pending = some wrapper ∧ out.slots src = .vacant ∧
      out.slots wrapper = .wrapped (choose o) := by
  obtain ⟨o, allowed, result⟩ := convert_exact s out src wrapper h
  obtain ⟨_, distinct, source, _, phase, _⟩ := allowed
  rw [result]
  exact ⟨o,source,phase,rfl,move_source _ _ _ _,move_destination _ _ _ _ distinct⟩

theorem convert_unique {n : Nat} (s out : State n) (src wrapper : Fin n)
    (unique : UniqueOwners s.slots) (h : tryConvert s src wrapper = some out) :
    UniqueOwners out.slots := by
  obtain ⟨o, allowed, result⟩ := convert_exact s out src wrapper h
  obtain ⟨_,distinct,source,_,_,_⟩ := allowed
  rw [result]
  apply move_unique _ src wrapper _ o.id distinct unique
  · simp [source, Slot.id]
  · simp [Slot.id, (choose_storage_frame o).1]

theorem convert_peer_frame {n : Nat} (s out : State n) (src wrapper peer : Fin n)
    (h : tryConvert s src wrapper = some out)
    (ps : peer ≠ src) (pw : peer ≠ wrapper) :
    out.slots peer = s.slots peer := by
  obtain ⟨o,_,result⟩ := convert_exact s out src wrapper h
  rw [result]
  exact move_peer _ _ _ _ _ ps pw

def CanMatch {n : Nat} (s : State n) (wrapper dst : Fin n) (t : Tagged) : Prop :=
  s.pending = some wrapper ∧ wrapper ≠ dst ∧
  s.slots wrapper = .wrapped t ∧ s.slots dst = .vacant

instance {n : Nat} (s : State n) (wrapper dst : Fin n) (t : Tagged) :
    Decidable (CanMatch s wrapper dst t) := by
  unfold CanMatch
  infer_instance

-- Exhaustive match selects the one live payload with its active typestate.
-- Its branch tag is returned as an observation of selection, never an owner.
def matched {n : Nat} (s : State n) (wrapper dst : Fin n) (t : Tagged) : Tag × State n :=
  (t.kind, {slots := move s.slots wrapper dst (.live t.owner), pending := none})

def consumeMatch {n : Nat} (s : State n) (wrapper dst : Fin n) : Option (Tag × State n) :=
  match s.slots wrapper with
  | .wrapped t => if CanMatch s wrapper dst t then some (matched s wrapper dst t) else none
  | _ => none

theorem match_exact {n : Nat} (s out : State n) (wrapper dst : Fin n) (branch : Tag)
    (h : consumeMatch s wrapper dst = some (branch,out)) :
    ∃ t, CanMatch s wrapper dst t ∧ (branch,out) = matched s wrapper dst t := by
  cases hs : s.slots wrapper with
  | vacant => simp [consumeMatch,hs] at h
  | live o => simp [consumeMatch,hs] at h
  | wrapped t =>
    simp only [consumeMatch,hs] at h
    split at h
    · rename_i guard
      exact ⟨t,guard,(Option.some.inj h).symm⟩
    · contradiction

theorem match_accepts {n : Nat} (s : State n) (wrapper dst : Fin n) (t : Tagged)
    (allowed : CanMatch s wrapper dst t) :
    consumeMatch s wrapper dst = some (matched s wrapper dst t) := by
  simp [consumeMatch, allowed.2.2.1, allowed]

theorem match_consumes_one {n : Nat} (s out : State n) (wrapper dst : Fin n)
    (branch : Tag) (h : consumeMatch s wrapper dst = some (branch,out)) :
    ∃ t, s.slots wrapper = .wrapped t ∧ branch = t.kind ∧
      out.pending = none ∧ out.slots wrapper = .vacant ∧
      out.slots dst = .live t.owner := by
  obtain ⟨t,allowed,produced⟩ := match_exact s out wrapper dst branch h
  obtain ⟨_,distinct,source,_⟩ := allowed
  have b : branch = t.kind := congrArg Prod.fst produced
  have state : out = (matched s wrapper dst t).2 := congrArg Prod.snd produced
  rw [state]
  exact ⟨t,source,b,rfl,move_source _ _ _ _,move_destination _ _ _ _ distinct⟩

theorem match_unique {n : Nat} (s out : State n) (wrapper dst : Fin n)
    (branch : Tag) (unique : UniqueOwners s.slots)
    (h : consumeMatch s wrapper dst = some (branch,out)) :
    UniqueOwners out.slots := by
  obtain ⟨t,allowed,produced⟩ := match_exact s out wrapper dst branch h
  obtain ⟨_,distinct,source,_⟩ := allowed
  have state : out = (matched s wrapper dst t).2 := congrArg Prod.snd produced
  rw [state]
  apply move_unique _ wrapper dst _ t.owner.id distinct unique
  · simp [source, Slot.id]
  · rfl

theorem match_peer_frame {n : Nat} (s out : State n) (wrapper dst peer : Fin n)
    (branch : Tag) (h : consumeMatch s wrapper dst = some (branch,out))
    (pw : peer ≠ wrapper) (pd : peer ≠ dst) :
    out.slots peer = s.slots peer := by
  obtain ⟨t,_,produced⟩ := match_exact s out wrapper dst branch h
  have state : out = (matched s wrapper dst t).2 := congrArg Prod.snd produced
  rw [state]
  exact move_peer _ _ _ _ _ pw pd

theorem convert_selected_branch {n : Nat} (s pending out : State n)
    (src wrapper dst : Fin n) (branch : Tag)
    (conversion : tryConvert s src wrapper = some pending)
    (selection : consumeMatch pending wrapper dst = some (branch,out)) :
    ∃ o, s.slots src = .live o ∧ o.phase = .bytes ∧
      out.slots dst = .live (choose o).owner ∧
      (branch = .ok ↔ Grammar o.contents) ∧
      (branch = .err ↔ ¬ Grammar o.contents) := by
  obtain ⟨o,old,phase,_,_,wrapped⟩ := convert_pending_payload s pending src wrapper conversion
  obtain ⟨t,selected,kind,_,_,dest⟩ := match_consumes_one pending out wrapper dst branch selection
  have same : t = choose o := Slot.wrapped.inj (selected.symm.trans wrapped)
  subst t
  exact ⟨o,old,phase,dest, by rw [kind]; exact ok_iff_valid o,
    by rw [kind]; exact err_iff_invalid o⟩

theorem no_rematch_ready {n : Nat} (s : State n) (wrapper dst : Fin n)
    (ready : Ready s) : consumeMatch s wrapper dst = none := by
  cases hs : s.slots wrapper <;> simp [consumeMatch, hs, CanMatch, Ready] at ready ⊢
  simp [ready]

theorem no_convert_pending {n : Nat} (s : State n) (src wrapper pending : Fin n)
    (waiting : s.pending = some pending) : tryConvert s src wrapper = none := by
  cases hs : s.slots src <;> simp [tryConvert,hs,CanConvert,Ready,waiting]

-- Explicit typed cleanup. Dropping cannot consume a pending wrapper or a
-- live owner of the other phase. There is no implicit destructor here.
def clear {n : Nat} (slots : Bindings n) (p : Fin n) : Bindings n :=
  fun i => if i = p then .vacant else slots i

def dropOwner {n : Nat} (s : State n) (place : Fin n) (expected : Phase) : Option (State n) :=
  match s.slots place with
  | .live o => if Ready s ∧ o.phase = expected then some {s with slots := clear s.slots place} else none
  | _ => none

theorem drop_correct_phase {n : Nat} (s : State n) (place : Fin n) (o : Owner)
    (ready : Ready s) (live : s.slots place = .live o) :
    dropOwner s place o.phase = some {s with slots := clear s.slots place} := by
  simp [dropOwner,ready,live]

theorem drop_exact {n : Nat} (s out : State n) (place : Fin n) (expected : Phase)
    (h : dropOwner s place expected = some out) :
    out.slots place = .vacant ∧
    (∀ peer, peer ≠ place → out.slots peer = s.slots peer) := by
  cases hs : s.slots place with
  | vacant => simp [dropOwner,hs] at h
  | wrapped t => simp [dropOwner,hs] at h
  | live o =>
    simp only [dropOwner,hs] at h
    split at h
    · rw [← Option.some.inj h]
      exact ⟨by simp [clear],fun peer distinct => by simp [clear,distinct]⟩
    · contradiction

theorem drop_wrong_phase_denied {n : Nat} (s : State n) (place : Fin n)
    (expected : Phase) (o : Owner) (live : s.slots place = .live o)
    (wrong : o.phase ≠ expected) :
    dropOwner s place expected = none := by simp [dropOwner,live,wrong]

theorem drop_unique {n : Nat} (s out : State n) (place : Fin n) (expected : Phase)
    (unique : UniqueOwners s.slots) (h : dropOwner s place expected = some out) :
    UniqueOwners out.slots := by
  obtain ⟨cleared,frame⟩ := drop_exact s out place expected h
  intro i j id hi hj
  have hiOther : i ≠ place := by
    intro same
    subst i
    simp [cleared, Slot.id] at hi
  have hjOther : j ≠ place := by
    intro same
    subst j
    simp [cleared, Slot.id] at hj
  rw [frame i hiOther] at hi
  rw [frame j hjOther] at hj
  exact unique i j id hi hj

theorem no_drop_pending {n : Nat} (s : State n) (place pending : Fin n)
    (expected : Phase) (waiting : s.pending = some pending) :
    dropOwner s place expected = none := by
  cases hs : s.slots place <;> simp [dropOwner,hs,Ready,waiting]

-- The inverse is allowed only on an extracted live Text owner. It returns
-- the exact same storage phase-retagged to Bytes.
def inverse {n : Nat} (s : State n) (src dst : Fin n) : Option (State n) :=
  match s.slots src with
  | .live o => if Ready s ∧ src ≠ dst ∧ s.slots dst = .vacant ∧
      o.phase = .text ∧ validStorage o = true ∧ valid o.contents = true then
      some {slots := move s.slots src dst (.live {o with phase := .bytes}), pending := none}
    else none
  | _ => none

theorem inverse_exact {n : Nat} (s out : State n) (src dst : Fin n)
    (h : inverse s src dst = some out) :
    ∃ o, s.slots src = .live o ∧ o.phase = .text ∧ Grammar o.contents ∧
      out.slots src = .vacant ∧ out.slots dst = .live {o with phase := .bytes} := by
  cases hs : s.slots src with
  | vacant => simp [inverse,hs] at h
  | wrapped t => simp [inverse,hs] at h
  | live o =>
    simp only [inverse,hs] at h
    split at h
    · rename_i guard
      rw [← Option.some.inj h]
      exact ⟨o,rfl,guard.2.2.2.1,scanner_sound _ guard.2.2.2.2.2,
        move_source _ _ _ _,move_destination _ _ _ _ guard.2.1⟩
    · contradiction

theorem inverse_move {n : Nat} (s out : State n) (src dst : Fin n)
    (h : inverse s src dst = some out) :
    ∃ o, s.slots src = .live o ∧ src ≠ dst ∧
      out.slots = move s.slots src dst (.live {o with phase := .bytes}) := by
  cases hs : s.slots src with
  | vacant => simp [inverse,hs] at h
  | wrapped t => simp [inverse,hs] at h
  | live o =>
    simp only [inverse,hs] at h
    split at h
    · rename_i guard
      rw [← Option.some.inj h]
      exact ⟨o,rfl,guard.2.1,rfl⟩
    · contradiction

theorem inverse_unique {n : Nat} (s out : State n) (src dst : Fin n)
    (unique : UniqueOwners s.slots) (h : inverse s src dst = some out) :
    UniqueOwners out.slots := by
  obtain ⟨o,source,distinct,produced⟩ := inverse_move s out src dst h
  rw [produced]
  apply move_unique _ src dst _ o.id distinct unique
  · simp [source, Slot.id]
  · rfl

theorem inverse_peer_frame {n : Nat} (s out : State n) (src dst peer : Fin n)
    (h : inverse s src dst = some out) (ps : peer ≠ src) (pd : peer ≠ dst) :
    out.slots peer = s.slots peer := by
  obtain ⟨o,_,_,produced⟩ := inverse_move s out src dst h
  rw [produced]
  exact move_peer _ _ _ _ _ ps pd

theorem no_inverse_pending {n : Nat} (s : State n) (src dst pending : Fin n)
    (waiting : s.pending = some pending) : inverse s src dst = none := by
  cases hs : s.slots src <;> simp [inverse,hs,Ready,waiting]

theorem no_inverse_bytes {n : Nat} (s : State n) (src dst : Fin n) (o : Owner)
    (live : s.slots src = .live o) (phase : o.phase = .bytes) :
    inverse s src dst = none := by simp [inverse,live,phase]

-- Both branches select exactly one payload, can bind it to the old now
-- vacant source name, and explicitly discharge it with the matching drop.
theorem convert_match_cleanup {n : Nat} (s pending : State n) (src wrapper : Fin n)
    (h : tryConvert s src wrapper = some pending) :
    ∃ branch matchedState dropped,
      consumeMatch pending wrapper src = some (branch,matchedState) ∧
      (∃ o, matchedState.slots src = .live o ∧ dropOwner matchedState src o.phase = some dropped) ∧
      dropped.pending = none ∧ dropped.slots src = .vacant ∧ dropped.slots wrapper = .vacant := by
  obtain ⟨o, allowed, produced⟩ := convert_exact s pending src wrapper h
  have distinct := allowed.2.1
  let t := choose o
  have admitted : CanMatch pending wrapper src t := by
    rw [produced]
    exact ⟨rfl,Ne.symm distinct,move_destination _ _ _ _ distinct,move_source _ _ _ _⟩
  let pair := matched pending wrapper src t
  let dropped : State n := {pair.2 with slots := clear pair.2.slots src}
  have bound : pair.2.slots src = .live t.owner := move_destination _ _ _ _ (Ne.symm distinct)
  have ready : Ready pair.2 := rfl
  refine ⟨pair.1,pair.2,dropped,?_,?_,rfl,?_,?_⟩
  · exact match_accepts _ _ _ _ admitted
  · exact ⟨t.owner,bound,drop_correct_phase _ _ _ ready bound⟩
  · simp [dropped,clear]
  · simp [dropped,clear,pair,matched,Ne.symm distinct,move]

end OwningUtf8ResultModel

#print axioms OwningUtf8ResultModel.ok_iff_valid
#print axioms OwningUtf8ResultModel.err_iff_invalid
#print axioms OwningUtf8ResultModel.choose_ok_exact
#print axioms OwningUtf8ResultModel.choose_err_exact
#print axioms OwningUtf8ResultModel.choose_storage_frame
#print axioms OwningUtf8ResultModel.chosen_phase
#print axioms OwningUtf8ResultModel.empty_is_ok
#print axioms OwningUtf8ResultModel.move_source
#print axioms OwningUtf8ResultModel.move_destination
#print axioms OwningUtf8ResultModel.move_peer
#print axioms OwningUtf8ResultModel.move_unique
#print axioms OwningUtf8ResultModel.convert_exact
#print axioms OwningUtf8ResultModel.convert_accepts
#print axioms OwningUtf8ResultModel.convert_pending_payload
#print axioms OwningUtf8ResultModel.convert_unique
#print axioms OwningUtf8ResultModel.convert_peer_frame
#print axioms OwningUtf8ResultModel.match_exact
#print axioms OwningUtf8ResultModel.match_accepts
#print axioms OwningUtf8ResultModel.match_consumes_one
#print axioms OwningUtf8ResultModel.match_unique
#print axioms OwningUtf8ResultModel.match_peer_frame
#print axioms OwningUtf8ResultModel.no_rematch_ready
#print axioms OwningUtf8ResultModel.no_convert_pending
#print axioms OwningUtf8ResultModel.drop_correct_phase
#print axioms OwningUtf8ResultModel.drop_exact
#print axioms OwningUtf8ResultModel.no_drop_pending
#print axioms OwningUtf8ResultModel.inverse_exact
#print axioms OwningUtf8ResultModel.no_inverse_pending
#print axioms OwningUtf8ResultModel.no_inverse_bytes
#print axioms OwningUtf8ResultModel.convert_match_cleanup
#print axioms OwningUtf8ResultModel.convert_selected_branch
#print axioms OwningUtf8ResultModel.drop_wrong_phase_denied
#print axioms OwningUtf8ResultModel.drop_unique
#print axioms OwningUtf8ResultModel.inverse_move
#print axioms OwningUtf8ResultModel.inverse_unique
#print axioms OwningUtf8ResultModel.inverse_peer_frame
#print axioms OwningUtf8ResultModel.concrete_invalid_byte_is_err
#print axioms OwningUtf8ResultModel.concrete_valid_multibyte_is_ok
