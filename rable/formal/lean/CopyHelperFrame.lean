import Lean

/-! Independent mathematics of copy-only helper frame composition.
    A family of types denotes ordinary complete copy values. Neither the
    type family nor the abstract owner list denotes physical storage or
    an executable compiler admission. -/
namespace CopyHelperFrame

abbrev Packed {Shape : Type} (Value : Shape → Type) := Sigma Value

structure Slot {Shape : Type} (Value : Shape → Type) where
  shape : Shape
  value : Option (Value shape)

def initialSlot {Shape : Type} {Value : Shape → Type} (p : Packed Value) : Slot Value :=
  ⟨p.1, some p.2⟩

def Slot.read {Shape : Type} {Value : Shape → Type} (slot : Slot Value) :
    Option (Packed Value) :=
  slot.value.map (fun v => ⟨slot.shape, v⟩)

inductive Actual {Shape : Type} (Value : Shape → Type) where
  | literal (value : Packed Value)
  | local (index : Nat)

def actual {Shape : Type} {Value : Shape → Type} (slots : List (Slot Value)) :
    Actual Value → Option (Packed Value)
  | .literal v => some v
  | .local i => (slots[i]?).bind Slot.read

def capture {Shape : Type} {Value : Shape → Type} (slots : List (Slot Value)) :
    List (Actual Value) → Option (List (Packed Value))
  | [] => some []
  | a :: rest => do
    let v ← actual slots a
    let vs ← capture slots rest
    pure (v :: vs)

def captureTyped {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (slots : List (Slot Value)) (args : List (Actual Value)) (signature : List Shape) :
    Option (List (Packed Value)) :=
  match capture slots args with
  | none => none
  | some vs => if vs.map Sigma.fst = signature then some vs else none

theorem initial_read {Shape : Type} {Value : Shape → Type} (p : Packed Value) :
    (initialSlot p).read = some p := by
  cases p
  rfl

theorem capture_cons_exact {Shape : Type} {Value : Shape → Type}
    (slots : List (Slot Value)) (a : Actual Value) (args : List (Actual Value))
    (v : Packed Value) (rest : List (Packed Value))
    (head : actual slots a = some v) (tail : capture slots args = some rest) :
    capture slots (a :: args) = some (v :: rest) := by
  simp [capture, head, tail]

theorem capture_uninitialized {Shape : Type} {Value : Shape → Type}
    (slots : List (Slot Value)) (i : Nat) (shape : Shape) (rest : List (Actual Value))
    (vacant : slots[i]? = some ⟨shape, none⟩) :
    capture slots (.local i :: rest) = none := by
  simp [capture, actual, vacant, Slot.read]

theorem capture_missing {Shape : Type} {Value : Shape → Type}
    (slots : List (Slot Value)) (i : Nat) (rest : List (Actual Value))
    (missing : slots[i]? = none) : capture slots (.local i :: rest) = none := by
  simp [capture, actual, missing]

theorem capture_length {Shape : Type} {Value : Shape → Type}
    (slots : List (Slot Value)) (args : List (Actual Value)) (vs : List (Packed Value))
    (h : capture slots args = some vs) : vs.length = args.length := by
  induction args generalizing vs with
  | nil => simp [capture] at h; simp [← h]
  | cons a rest ih =>
    cases ha : actual slots a with
    | none => simp [capture, ha] at h
    | some v =>
      cases hr : capture slots rest with
      | none => simp [capture, ha, hr] at h
      | some rs =>
        have equal : v :: rs = vs := by simpa [capture,ha,hr] using h
        rw [← equal]
        simp [ih rs hr]

theorem capture_index_exact {Shape : Type} {Value : Shape → Type}
    (slots : List (Slot Value)) (args : List (Actual Value)) (vs : List (Packed Value))
    (h : capture slots args = some vs) (i : Nat) :
    vs[i]? = (args[i]?).bind (actual slots) := by
  induction args generalizing vs i with
  | nil => simp [capture] at h; subst vs; simp
  | cons a rest ih =>
    cases ha : actual slots a with
    | none => simp [capture,ha] at h
    | some v =>
      cases hr : capture slots rest with
      | none => simp [capture,ha,hr] at h
      | some rs =>
        have equal : v :: rs = vs := by simpa [capture,ha,hr] using h
        rw [← equal]
        cases i with
        | zero => simp [ha]
        | succ i => exact ih rs hr i

theorem capture_typed_exact {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (slots : List (Slot Value)) (args : List (Actual Value)) (signature : List Shape)
    (vs : List (Packed Value)) (h : captureTyped slots args signature = some vs) :
    capture slots args = some vs ∧ vs.map Sigma.fst = signature := by
  unfold captureTyped at h
  cases hv : capture slots args with
  | none => simp [hv] at h
  | some values =>
    by_cases types : values.map Sigma.fst = signature
    · have eq : values = vs := by simpa [hv, types] using h
      subst vs
      exact ⟨rfl,types⟩
    · simp [hv, types] at h

theorem capture_typed_reject_shape {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (slots : List (Slot Value)) (args : List (Actual Value)) (signature : List Shape)
    (vs : List (Packed Value)) (h : capture slots args = some vs)
    (wrong : vs.map Sigma.fst ≠ signature) : captureTyped slots args signature = none := by
  simp [captureTyped, h, wrong]

inductive Alternative {Shape : Type} (Value : Shape → Type) where
  | literal (value : Packed Value)
  | param (index : Nat)

inductive Rule {Shape : Type} (Value : Shape → Type) where
  | unit
  | copy (shape : Shape) (alternatives : List (Alternative Value))

def Matches {Shape : Type} {Value : Shape → Type}
    (captured : List (Packed Value)) (result : Packed Value) : Alternative Value → Prop
  | .literal v => v = result
  | .param i => captured[i]? = some result

def Allowed {Shape : Type} {Value : Shape → Type}
    (captured : List (Packed Value)) : Rule Value → Option (Packed Value) → Prop
  | .unit, none => True
  | .copy shape alternatives, some p =>
    p.1 = shape ∧ ∃ a ∈ alternatives, Matches captured p a
  | _, _ => False

theorem captured_parameter_result_exact {Shape : Type} {Value : Shape → Type}
    (captured : List (Packed Value)) (shape : Shape) (i : Nat) (p : Packed Value)
    (h : Allowed captured (.copy shape [.param i]) (some p)) :
    p.1 = shape ∧ captured[i]? = some p := by
  obtain ⟨hs, a, member, matchResult⟩ := h
  have eq : a = .param i := by simpa using member
  subst a
  exact ⟨hs, matchResult⟩

theorem literal_result_exact {Shape : Type} {Value : Shape → Type}
    (captured : List (Packed Value)) (shape : Shape) (p q : Packed Value)
    (h : Allowed captured (.copy shape [.literal p]) (some q)) :
    q.1 = shape ∧ q = p := by
  obtain ⟨hs, a, member, matchResult⟩ := h
  have eq : a = .literal p := by simpa using member
  subst a
  exact ⟨hs, Eq.symm matchResult⟩

theorem unit_no_payload {Shape : Type} {Value : Shape → Type}
    (captured : List (Packed Value)) (p : Packed Value) :
    ¬ Allowed captured .unit (some p) := id

theorem copy_no_missing_payload {Shape : Type} {Value : Shape → Type}
    (captured : List (Packed Value)) (shape : Shape) (alts : List (Alternative Value)) :
    ¬ Allowed captured (.copy shape alts) none := id

def DestinationFits {Shape : Type} {Value : Shape → Type}
    (slots : List (Slot Value)) : Option Nat → Rule Value → Prop
  | none, .unit => True
  | some i, .copy shape _ => ∃ slot, slots[i]? = some slot ∧ slot.shape = shape
  | _, _ => False

def writeReturn {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (slots : List (Slot Value)) :
    Option Nat → Option (Packed Value) → Option (List (Slot Value))
  | none, none => some slots
  | some i, some p =>
    match slots[i]? with
    | none => none
    | some old => if old.shape = p.1 then some (slots.set i (initialSlot p)) else none
  | _, _ => none

theorem result_write_exact {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (slots : List (Slot Value)) (i : Nat) (p : Packed Value) (old : Slot Value)
    (occupied : slots[i]? = some old) (shape : old.shape = p.1) :
    writeReturn slots (some i) (some p) = some (slots.set i (initialSlot p)) := by
  simp [writeReturn, occupied, shape]

theorem result_write_wrong_shape {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (slots : List (Slot Value)) (i : Nat) (p : Packed Value) (old : Slot Value)
    (occupied : slots[i]? = some old) (shape : old.shape ≠ p.1) :
    writeReturn slots (some i) (some p) = none := by
  simp [writeReturn, occupied, shape]

theorem result_write_cell_frame {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (slots : List (Slot Value)) (i j : Nat) (p : Packed Value) (post : List (Slot Value))
    (different : j ≠ i) (h : writeReturn slots (some i) (some p) = some post) :
    post[j]? = slots[j]? := by
  unfold writeReturn at h
  cases hs : slots[i]? with
  | none => simp [hs] at h
  | some old =>
    by_cases shape : old.shape = p.1
    · have eq : slots.set i (initialSlot p) = post := by simpa [hs,shape] using h
      rw [← eq, List.getElem?_set]
      simp [different, Ne.symm different]
    · simp [hs,shape] at h

theorem result_write_selected {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (slots : List (Slot Value)) (i : Nat) (p : Packed Value) (post : List (Slot Value))
    (h : writeReturn slots (some i) (some p) = some post) :
    post[i]? = some (initialSlot p) ∧ post.length = slots.length := by
  unfold writeReturn at h
  cases hs : slots[i]? with
  | none => simp [hs] at h
  | some old =>
    by_cases shape : old.shape = p.1
    · have eq : slots.set i (initialSlot p) = post := by simpa [hs,shape] using h
      have inside : i < slots.length := by
        by_cases bound : i < slots.length
        · exact bound
        · have absent : slots[i]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt bound)
          rw [absent] at hs
          contradiction
      rw [← eq]
      simp [List.getElem?_set, inside, List.length_set]
    · simp [hs,shape] at h

theorem allowed_destination_can_write {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (slots : List (Slot Value)) (captured : List (Packed Value)) (dest : Option Nat)
    (rule : Rule Value) (result : Option (Packed Value))
    (fits : DestinationFits slots dest rule) (allowed : Allowed captured rule result) :
    ∃ updated, writeReturn slots dest result = some updated := by
  cases rule with
  | unit =>
    cases dest <;> cases result <;> simp [DestinationFits,Allowed,writeReturn] at fits allowed ⊢
  | copy shape alts =>
    cases dest with
    | none => contradiction
    | some i =>
      cases result with
      | none => contradiction
      | some p =>
        obtain ⟨old, present, oldShape⟩ := fits
        exact ⟨_, result_write_exact slots i p old present (oldShape.trans allowed.1.symm)⟩

-- An owner carries its complete typed initialized sequence and capacity.
-- Only this local mathematical value is in the frame; no resource value
-- may occur in the separate copy slots or captured argument list.
structure Owner {Shape : Type} (Value : Shape → Type) where
  identity : Nat
  shape : Shape
  initialized : List (Value shape)
  capacity : Nat
  valid : initialized.length ≤ capacity

def emptyOwner {Shape : Type} {Value : Shape → Type} (i : Nat) (s : Shape) : Owner Value :=
  ⟨i,s,[],0,by simp⟩

structure Continuation {Shape : Type} (Value : Shape → Type) where
  caller : Nat
  destination : Option Nat
  rule : Rule Value

structure Frame {Shape : Type} (Value : Shape → Type) where
  activation : Nat
  copies : List (Slot Value)
  captured : List (Packed Value)
  owners : List (Owner Value)
  continuation : Option (Continuation Value)

structure State {Shape : Type} (Value : Shape → Type) where
  frames : List (Frame Value)
  nextActivation : Nat
  nextOwner : Nat

def rootState {Shape : Type} {Value : Shape → Type} (slots : List (Slot Value)) : State Value :=
  ⟨[⟨0,slots,[],[],none⟩],1,0⟩

def enter {Shape : Type} {Value : Shape → Type} (s : State Value) (caller : Frame Value)
    (captured : List (Packed Value)) (locals : List Shape)
    (dest : Option Nat) (rule : Rule Value) : State Value :=
  let slots := captured.map initialSlot ++ locals.map (fun sh => (⟨sh,none⟩ : Slot Value))
  { s with
    frames := ⟨s.nextActivation,slots,captured,[],some ⟨caller.activation,dest,rule⟩⟩ :: s.frames
    nextActivation := s.nextActivation + 1 }

def mint {Shape : Type} {Value : Shape → Type} (s : State Value) (active : Frame Value)
    (rest : List (Frame Value)) (shape : Shape) : State Value :=
  { s with frames := { active with owners := emptyOwner s.nextOwner shape :: active.owners } :: rest
           nextOwner := s.nextOwner + 1 }

def retire {Shape : Type} {Value : Shape → Type} (s : State Value) (active : Frame Value)
    (rest : List (Frame Value)) (left right : List (Owner Value)) : State Value :=
  { s with frames := { active with owners := left ++ right } :: rest }

def installCopies {Shape : Type} {Value : Shape → Type} (s : State Value)
    (active : Frame Value) (rest : List (Frame Value)) (copies : List (Slot Value)) : State Value :=
  { s with frames := { active with copies := copies } :: rest }

-- Abstract active-owner payload update. Primitive sequence mathematics
-- determines the new initialized values; this boundary only models the
-- exact identity/type and the surrounding frame.
def updateOwner {Shape : Type} {Value : Shape → Type} (s : State Value) (active : Frame Value)
    (rest : List (Frame Value)) (left right : List (Owner Value)) (owner : Owner Value) : State Value :=
  { s with frames := { active with owners := left ++ owner :: right } :: rest }

-- Entry and return are relational: actual source/body checking is separate.
inductive Call {Shape : Type} {Value : Shape → Type} [DecidableEq Shape] :
    State Value → State Value → Prop where
  | checked (s : State Value) (caller : Frame Value) (rest : List (Frame Value))
      (frames : s.frames = caller :: rest)
      (args : List (Actual Value)) (signature locals : List Shape)
      (captured : List (Packed Value)) (dest : Option Nat) (rule : Rule Value)
      (values : captureTyped caller.copies args signature = some captured)
      (fits : DestinationFits caller.copies dest rule) :
      Call s (enter s caller captured locals dest rule)

inductive Return {Shape : Type} {Value : Shape → Type} [DecidableEq Shape] :
    State Value → Option (Packed Value) → State Value → Prop where
  | checked (s : State Value) (child caller : Frame Value) (rest : List (Frame Value))
      (frames : s.frames = child :: caller :: rest)
      (cont : Continuation Value) (saved : child.continuation = some cont)
      (callerId : cont.caller = caller.activation)
      (clean : child.owners = [])
      (result : Option (Packed Value))
      (allowed : Allowed child.captured cont.rule result)
      (copies : List (Slot Value))
      (written : writeReturn caller.copies cont.destination result = some copies) :
      Return s result (installCopies s caller rest copies)

inductive Step {Shape : Type} {Value : Shape → Type} [DecidableEq Shape] :
    State Value → State Value → Prop where
  | call (s t : State Value) (h : Call s t) : Step s t
  | ret (s t : State Value) (result : Option (Packed Value)) (h : Return s result t) : Step s t
  | create (s : State Value) (active : Frame Value) (rest : List (Frame Value))
      (frames : s.frames = active :: rest) (shape : Shape) :
      Step s (mint s active rest shape)
  | consume (s : State Value) (active : Frame Value) (rest : List (Frame Value))
      (frames : s.frames = active :: rest) (left right : List (Owner Value)) (owner : Owner Value)
      (owners : active.owners = left ++ owner :: right) :
      Step s (retire s active rest left right)
  | write (s : State Value) (active : Frame Value) (rest : List (Frame Value))
      (frames : s.frames = active :: rest) (i : Nat) (p : Packed Value)
      (copies : List (Slot Value))
      (written : writeReturn active.copies (some i) (some p) = some copies) :
      Step s (installCopies s active rest copies)
  | update (s : State Value) (active : Frame Value) (rest : List (Frame Value))
      (frames : s.frames = active :: rest)
      (left right : List (Owner Value)) (owner newOwner : Owner Value)
      (owners : active.owners = left ++ owner :: right)
      (identity : newOwner.identity = owner.identity)
      (shape : newOwner.shape = owner.shape) :
      Step s (updateOwner s active rest left right newOwner)

theorem call_suspends_exact_caller {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (s t : State Value) (h : Call s t) :
    ∃ child, t.frames = child :: s.frames ∧ child.owners = [] ∧
      child.activation = s.nextActivation ∧ t.nextOwner = s.nextOwner := by
  cases h
  exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem call_captures_ordered_parameters {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (s t : State Value) (h : Call s t) :
    ∃ (caller child : Frame Value) (rest : List (Frame Value)) (args : List (Actual Value))
      (signature locals : List Shape),
      s.frames = caller :: rest ∧ t.frames = child :: s.frames ∧
      capture caller.copies args = some child.captured ∧
      child.captured.map Sigma.fst = signature ∧
      child.copies = child.captured.map initialSlot ++ locals.map (fun sh => ⟨sh,none⟩) := by
  cases h with
  | checked caller rest frames args signature locals captured dest rule captureOK fits =>
    have exactCapture := capture_typed_exact caller.copies args signature captured captureOK
    exact ⟨caller,_,rest,args,signature,locals,frames,rfl,exactCapture.1,exactCapture.2,rfl⟩

theorem return_requires_clean_and_preserves_owners {Shape : Type}
    {Value : Shape → Type} [DecidableEq Shape] (s t : State Value)
    (result : Option (Packed Value)) (h : Return s result t) :
    ∃ child caller rest post,
      s.frames = child :: caller :: rest ∧ child.owners = [] ∧
      t.frames = post :: rest ∧ post.owners = caller.owners ∧
      post.captured = caller.captured ∧ post.activation = caller.activation ∧
      post.continuation = caller.continuation ∧
      t.nextActivation = s.nextActivation ∧ t.nextOwner = s.nextOwner := by
  cases h with
  | checked child caller rest frames cont saved callerId clean resultArg allowed copies written =>
    exact ⟨child,caller,rest,_,frames,clean,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem return_exact_continuation {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (s t : State Value) (result : Option (Packed Value)) (h : Return s result t) :
    ∃ child caller rest post cont,
      s.frames = child :: caller :: rest ∧ child.continuation = some cont ∧
      cont.caller = caller.activation ∧ Allowed child.captured cont.rule result ∧
      writeReturn caller.copies cont.destination result = some post.copies ∧
      t.frames = post :: rest := by
  cases h with
  | checked child caller rest frames cont saved callerId clean resultArg allowed copies written =>
    exact ⟨child,caller,rest,_,cont,frames,saved,callerId,allowed,written,rfl⟩

theorem unit_return_entire_caller_frame {Shape : Type} {Value : Shape → Type}
    [DecidableEq Shape] (s t : State Value) (h : Return s none t) :
    ∃ child caller rest, s.frames = child :: caller :: rest ∧ t.frames = caller :: rest := by
  cases h with
  | checked child caller rest frames cont saved callerId clean resultArg allowed copies written =>
    cases hd : cont.destination with
    | none =>
      have equal : caller.copies = copies := by simpa [writeReturn, hd] using written
      subst copies
      exact ⟨child,caller,rest,frames,by cases caller; rfl⟩
    | some i => simp [writeReturn,hd] at written

def activationIds {Shape : Type} {Value : Shape → Type} (s : State Value) : List Nat :=
  s.frames.map Frame.activation

def ownerIds {Shape : Type} {Value : Shape → Type} (s : State Value) : List Nat :=
  s.frames.flatMap (fun f => f.owners.map Owner.identity)

def LiveBelow (ids : List Nat) (next : Nat) : Prop :=
  ids.Nodup ∧ ∀ i ∈ ids, i < next

def Valid {Shape : Type} {Value : Shape → Type} (s : State Value) : Prop :=
  LiveBelow (activationIds s) s.nextActivation ∧ LiveBelow (ownerIds s) s.nextOwner

theorem root_valid {Shape : Type} {Value : Shape → Type} (slots : List (Slot Value)) :
    Valid (rootState slots) := by simp [Valid, LiveBelow, rootState, activationIds, ownerIds]

-- Every transition either preserves/removes live IDs without changing
-- their generation marker or mints exactly the previous marker.
def IdProgress (oldIds newIds : List Nat) (oldNext newNext : Nat) : Prop :=
  (List.Sublist newIds oldIds ∧ newNext = oldNext) ∨
  (newIds = oldNext :: oldIds ∧ newNext = oldNext + 1)

theorem progress_preserves_live_below {oldIds newIds : List Nat} {oldNext newNext : Nat}
    (valid : LiveBelow oldIds oldNext) (h : IdProgress oldIds newIds oldNext newNext) :
    LiveBelow newIds newNext := by
  rcases h with ⟨sub, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨sub.nodup valid.1, fun i member => valid.2 i (sub.subset member)⟩
  · constructor
    · apply List.nodup_cons.mpr
      exact ⟨fun member => Nat.lt_irrefl _ (valid.2 _ member), valid.1⟩
    · intro i member
      rcases List.mem_cons.mp member with rfl | old
      · omega
      · exact Nat.lt.step (valid.2 _ old)

theorem progress_monotone {oldIds newIds : List Nat} {oldNext newNext : Nat}
    (h : IdProgress oldIds newIds oldNext newNext) : oldNext ≤ newNext := by
  rcases h with ⟨_, eq⟩ | ⟨_, eq⟩ <;> omega

theorem progress_absent_retired {oldIds newIds : List Nat} {oldNext newNext : Nat} {i : Nat}
    (h : IdProgress oldIds newIds oldNext newNext) (older : i < oldNext)
    (absent : i ∉ oldIds) : i ∉ newIds := by
  rcases h with ⟨sub,_⟩ | ⟨eq,_⟩
  · exact fun member => absent (sub.subset member)
  · rw [eq]
    simp [Nat.ne_of_lt older, absent]

theorem progress_new_identity {oldIds newIds : List Nat} {oldNext newNext : Nat} {i : Nat}
    (h : IdProgress oldIds newIds oldNext newNext) (absent : i ∉ oldIds)
    (present : i ∈ newIds) : i = oldNext := by
  rcases h with ⟨sub,_⟩ | ⟨eq,_⟩
  · exact False.elim (absent (sub.subset present))
  · rw [eq] at present
    rcases List.mem_cons.mp present with same | old
    · exact same
    · exact False.elim (absent old)

theorem remove_middle_sublist {α : Type} (left right : List α) (x : α) :
    List.Sublist (left ++ right) (left ++ x :: right) := by
  induction left with
  | nil => exact List.Sublist.cons _ (List.Sublist.refl _)
  | cons a rest ih => exact List.Sublist.cons₂ a ih

theorem step_ids {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (s t : State Value) (h : Step s t) :
    IdProgress (activationIds s) (activationIds t) s.nextActivation t.nextActivation ∧
    IdProgress (ownerIds s) (ownerIds t) s.nextOwner t.nextOwner := by
  cases h with
  | call t h =>
    cases h
    constructor
    · right; simp [enter, activationIds]
    · left; simp [enter, ownerIds]
  | ret t result h =>
    cases h with
    | checked child caller rest frames cont saved callerId clean resultArg allowed copies written =>
      constructor
      · left; simp [installCopies, activationIds, frames]
      · left; simp [installCopies, ownerIds, frames, clean]
  | create active rest frames shape =>
    constructor
    · left; simp [mint, activationIds, frames]
    · right; simp [mint, ownerIds, frames, emptyOwner]
  | consume active rest frames left right owner owners =>
    constructor
    · left; simp [retire, activationIds, frames]
    · left
      constructor
      · simp [retire, ownerIds, frames, owners, List.map_append, List.append_assoc]
      · rfl
  | write active rest frames i p copies written =>
    constructor
    · left; simp [installCopies, activationIds, frames]
    · left; simp [installCopies, ownerIds, frames]
  | update active rest frames left right owner newOwner owners identity shape =>
    constructor
    · left; simp [updateOwner, activationIds, frames]
    · left; simp [updateOwner, ownerIds, frames, owners, identity, List.map_append]

theorem step_valid {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (s t : State Value) (valid : Valid s) (h : Step s t) : Valid t := by
  have ids := step_ids s t h
  exact ⟨progress_preserves_live_below valid.1 ids.1, progress_preserves_live_below valid.2 ids.2⟩

inductive Trace {Shape : Type} {Value : Shape → Type} [DecidableEq Shape] :
    State Value → State Value → Prop where
  | nil (s : State Value) : Trace s s
  | snoc (s t u : State Value) : Trace s t → Step t u → Trace s u

theorem trace_valid {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (s t : State Value) (h : Trace s t) (valid : Valid s) : Valid t := by
  induction h with
  | nil => exact valid
  | snoc t u prev last ih => exact step_valid _ _ ih last

theorem trace_monotone {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (s t : State Value) (h : Trace s t) :
    s.nextActivation ≤ t.nextActivation ∧ s.nextOwner ≤ t.nextOwner := by
  induction h with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | snoc t u prev last ih =>
    have ids := step_ids t u last
    exact ⟨Nat.le_trans ih.1 (progress_monotone ids.1),
      Nat.le_trans ih.2 (progress_monotone ids.2)⟩

theorem retired_activation_never_reappears {Shape : Type} {Value : Shape → Type}
    [DecidableEq Shape] (s t : State Value) (h : Trace s t) (i : Nat)
    (older : i < s.nextActivation) (absent : i ∉ activationIds s) :
    i ∉ activationIds t := by
  induction h with
  | nil => exact absent
  | snoc t u prev last ih =>
    exact progress_absent_retired (step_ids t u last).1
      (Nat.lt_of_lt_of_le older (trace_monotone s t prev).1) ih

theorem retired_owner_never_reappears {Shape : Type} {Value : Shape → Type}
    [DecidableEq Shape] (s t : State Value) (h : Trace s t) (i : Nat)
    (older : i < s.nextOwner) (absent : i ∉ ownerIds s) :
    i ∉ ownerIds t := by
  induction h with
  | nil => exact absent
  | snoc t u prev last ih =>
    exact progress_absent_retired (step_ids t u last).2
      (Nat.lt_of_lt_of_le older (trace_monotone s t prev).2) ih

-- Exact suffix of suspended frames, including typed initialized slots,
-- captured values, complete owners and continuation metadata.
def Suspended {Shape : Type} {Value : Shape → Type}
    (frames saved : List (Frame Value)) : Prop :=
  ∃ top above, frames = top :: above ++ saved

theorem suspended_replace_top {Shape : Type} {Value : Shape → Type}
    (old new : Frame Value) (tail saved : List (Frame Value))
    (h : Suspended (old :: tail) saved) : Suspended (new :: tail) saved := by
  obtain ⟨top, above, eq⟩ := h
  have rest : tail = above ++ saved := (List.cons.inj eq).2
  exact ⟨new,above,congrArg (List.cons new) rest⟩

theorem suspended_pop_two_update {Shape : Type} {Value : Shape → Type}
    (child caller updated : Frame Value) (rest saved : List (Frame Value))
    (h : Suspended (child :: caller :: rest) saved)
    (depth : saved.length < (updated :: rest).length) :
    Suspended (updated :: rest) saved := by
  obtain ⟨top, above, eq⟩ := h
  have tail : caller :: rest = above ++ saved := (List.cons.inj eq).2
  cases above with
  | nil =>
    simp at tail
    have lengths := congrArg List.length tail
    simp at lengths depth
    omega
  | cons a remaining =>
    have eqRest : rest = remaining ++ saved := (List.cons.inj tail).2
    exact ⟨updated,remaining,congrArg (List.cons updated) eqRest⟩

/-- While at least one active frame remains above the saved caller suffix,
    each legal step preserves that entire suffix. A return may modify its
    immediate predecessor, but not a frame below that predecessor. -/
theorem step_preserves_suspended {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (s t : State Value) (saved : List (Frame Value)) (h : Step s t)
    (before : Suspended s.frames saved) (stillAbove : saved.length < t.frames.length) :
    Suspended t.frames saved := by
  cases h with
  | call t h =>
    obtain ⟨child, exactFrames, _, _, _⟩ := call_suspends_exact_caller s t h
    obtain ⟨top, above, eq⟩ := before
    exact ⟨child,top :: above, by rw [exactFrames, eq]; rfl⟩
  | ret t result h =>
    cases h with
    | checked child caller rest frames cont savedCont callerId clean resultArg allowed copies written =>
      rw [frames] at before
      exact suspended_pop_two_update child caller _ rest saved before stillAbove
  | create active rest frames shape =>
    rw [frames] at before
    exact suspended_replace_top active _ rest saved before
  | consume active rest frames left right owner owners =>
    rw [frames] at before
    exact suspended_replace_top active _ rest saved before
  | write active rest frames i p copies written =>
    rw [frames] at before
    exact suspended_replace_top active _ rest saved before
  | update active rest frames left right owner newOwner owners identity shape =>
    rw [frames] at before
    exact suspended_replace_top active _ rest saved before

-- A finite nested-helper trace that does not resume a protected suffix.
inductive AboveTrace {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (saved : List (Frame Value)) : State Value → State Value → Prop where
  | nil (s : State Value) (h : Suspended s.frames saved) : AboveTrace saved s s
  | snoc (s t u : State Value)
      (prev : AboveTrace saved s t) (last : Step t u)
      (stillAbove : saved.length < u.frames.length) : AboveTrace saved s u

theorem trace_preserves_suspended {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (saved : List (Frame Value)) (s t : State Value) (h : AboveTrace saved s t) :
    Suspended t.frames saved := by
  induction h with
  | nil held => exact held
  | snoc t u prev last depth ih => exact step_preserves_suspended t u saved last ih depth

theorem call_establishes_suspended_suffix {Shape : Type} {Value : Shape → Type}
    [DecidableEq Shape] (s t : State Value) (h : Call s t) :
    Suspended t.frames s.frames := by
  obtain ⟨child, exactFrames, _, _, _⟩ := call_suspends_exact_caller s t h
  exact ⟨child,[],by simpa using exactFrames⟩

theorem active_work_preserves_original_caller {Shape : Type} {Value : Shape → Type}
    [DecidableEq Shape] (caller entry beforeReturn : State Value)
    (hCall : Call caller entry) (body : AboveTrace caller.frames entry beforeReturn) :
    Suspended entry.frames caller.frames ∧ Suspended beforeReturn.frames caller.frames :=
  ⟨call_establishes_suspended_suffix caller entry hCall,
    trace_preserves_suspended caller.frames entry beforeReturn body⟩

theorem trace_new_activation_has_birth {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (s t : State Value) (h : Trace s t) (i : Nat)
    (absent : i ∉ activationIds s) (present : i ∈ activationIds t) :
    ∃ before after : State Value, Trace s before ∧ Step before after ∧ i = before.nextActivation := by
  induction h with
  | nil => exact False.elim (absent present)
  | snoc t u prev last ih =>
    by_cases earlier : i ∈ activationIds t
    · exact ih earlier
    · exact ⟨t,u,prev,last,progress_new_identity (step_ids t u last).1 earlier present⟩

theorem trace_new_owner_has_birth {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (s t : State Value) (h : Trace s t) (i : Nat)
    (absent : i ∉ ownerIds s) (present : i ∈ ownerIds t) :
    ∃ before after : State Value, Trace s before ∧ Step before after ∧ i = before.nextOwner := by
  induction h with
  | nil => exact False.elim (absent present)
  | snoc t u prev last ih =>
    by_cases earlier : i ∈ ownerIds t
    · exact ih earlier
    · exact ⟨t,u,prev,last,progress_new_identity (step_ids t u last).2 earlier present⟩

-- Entry metadata is immutable while its activation remains live, even
-- though the active frame can change copy locals and its owned resources.
structure Header {Shape : Type} (Value : Shape → Type) where
  activation : Nat
  captured : List (Packed Value)
  continuation : Option (Continuation Value)

def header {Shape : Type} {Value : Shape → Type} (f : Frame Value) : Header Value :=
  ⟨f.activation,f.captured,f.continuation⟩

def headers {Shape : Type} {Value : Shape → Type} (s : State Value) : List (Header Value) :=
  s.frames.map header

theorem header_activation_ids {Shape : Type} {Value : Shape → Type} (s : State Value) :
    (headers s).map Header.activation = activationIds s := by
  simp [headers, header, activationIds, List.map_map, Function.comp_def]

theorem step_header_changes {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (s t : State Value) (h : Step s t) :
    headers t = headers s ∨ (∃ h, headers t = h :: headers s) ∨
      (∃ h, headers s = h :: headers t) := by
  cases h with
  | call t h =>
    cases h
    exact Or.inr (Or.inl ⟨_,rfl⟩)
  | ret t result h =>
    cases h with
    | checked child caller rest frames cont saved callerId clean resultArg allowed copies written =>
      right
      right
      exact ⟨header child, by simp [headers, header, installCopies, frames]⟩
  | create active rest frames shape =>
    left; simp [headers,header,mint,frames]
  | consume active rest frames left right owner owners =>
    left; simp [headers,header,retire,frames]
  | write active rest frames i p copies written =>
    left; simp [headers,header,installCopies,frames]
  | update active rest frames left right owner newOwner owners identity shape =>
    left; simp [headers,header,updateOwner,frames]

theorem step_keeps_live_header {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (s t : State Value) (h : Step s t) (valid : Valid s) (entry : Header Value)
    (member : entry ∈ headers s) (live : entry.activation ∈ activationIds t) :
    entry ∈ headers t := by
  rcases step_header_changes s t h with same | pushed | popped
  · rw [same]; exact member
  · obtain ⟨new, eq⟩ := pushed
    rw [eq]
    exact List.mem_cons.mpr (Or.inr member)
  · obtain ⟨old, eq⟩ := popped
    rw [eq] at member
    rcases List.mem_cons.mp member with removed | kept
    · subst entry
      have ids := congrArg (List.map Header.activation) eq
      simp [header_activation_ids] at ids
      have distinct := valid.1.1
      rw [ids] at distinct
      exact False.elim ((List.nodup_cons.mp distinct).1 live)
    · exact kept

theorem trace_keeps_live_header {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (s t : State Value) (h : Trace s t) (valid : Valid s) (entry : Header Value)
    (member : entry ∈ headers s) (live : entry.activation ∈ activationIds t) :
    entry ∈ headers t := by
  have startsLive : entry.activation ∈ activationIds s := by
    rw [← header_activation_ids]
    exact List.mem_map.mpr ⟨entry,member,rfl⟩
  have older := valid.1.2 _ startsLive
  induction h with
  | nil => exact member
  | snoc t u prev last ih =>
    have prevLive : entry.activation ∈ activationIds t := by
      by_cases existsAlready : entry.activation ∈ activationIds t
      · exact existsAlready
      · have tooOld : entry.activation < t.nextActivation :=
          Nat.lt_of_lt_of_le older (trace_monotone s t prev).1
        exact False.elim (progress_absent_retired (step_ids t u last).1 tooOld existsAlready live)
    exact step_keeps_live_header t u last (trace_valid s t prev valid) entry (ih prevLive) live

theorem unique_header_activation {Shape : Type} {Value : Shape → Type}
    (hs : List (Header Value)) (unique : (hs.map Header.activation).Nodup)
    (a b : Header Value) (ha : a ∈ hs) (hb : b ∈ hs)
    (same : a.activation = b.activation) : a = b := by
  induction hs with
  | nil => simp at ha
  | cons top rest ih =>
    have uniq := List.nodup_cons.mp unique
    rcases List.mem_cons.mp ha with ae | am
    · subst a
      rcases List.mem_cons.mp hb with be | bm
      · exact be.symm
      · have h : b.activation ∈ rest.map Header.activation := List.mem_map.mpr ⟨b,bm,rfl⟩
        rw [← same] at h
        exact False.elim (uniq.1 h)
    · rcases List.mem_cons.mp hb with be | bm
      · subst b
        have h : a.activation ∈ rest.map Header.activation := List.mem_map.mpr ⟨a,am,rfl⟩
        rw [same] at h
        exact False.elim (uniq.1 h)
      · exact ih uniq.2 am bm

theorem active_header_retains_captured {Shape : Type} {Value : Shape → Type} [DecidableEq Shape]
    (s t : State Value) (h : Trace s t) (valid : Valid s) (original current : Frame Value)
    (old : original ∈ s.frames) (now : current ∈ t.frames)
    (same : original.activation = current.activation) :
    current.captured = original.captured ∧ current.continuation = original.continuation := by
  have oldHeader : header original ∈ headers s := List.mem_map.mpr ⟨original,old,rfl⟩
  have currentHeader : header current ∈ headers t := List.mem_map.mpr ⟨current,now,rfl⟩
  have live : (header original).activation ∈ activationIds t := by
    rw [← header_activation_ids]
    exact List.mem_map.mpr ⟨header current,currentHeader,same.symm⟩
  have kept := trace_keeps_live_header s t h valid (header original) oldHeader live
  have unique := (trace_valid s t h valid).1.1
  rw [← header_activation_ids] at unique
  have eq := unique_header_activation _ unique _ _ kept currentHeader same
  exact ⟨(congrArg Header.captured eq).symm,(congrArg Header.continuation eq).symm⟩

-- In particular, a caller may use the same local as an argument and
-- result destination: the pre-call capture is the original value.
theorem capture_before_result_overwrite {Shape : Type} {Value : Shape → Type}
    [DecidableEq Shape] (slots post : List (Slot Value)) (i : Nat)
    (old new : Packed Value) (initial : slots[i]? = some (initialSlot old))
    (written : writeReturn slots (some i) (some new) = some post) :
    capture slots [.local i] = some [old] ∧ actual post (.local i) = some new := by
  constructor
  · simp [capture, actual, initial, initial_read]
  · have selected := (result_write_selected slots i new post written).1
    simp [actual, selected, initial_read]

theorem copy_return_exact_destination {Shape : Type} {Value : Shape → Type}
    [DecidableEq Shape] (s t : State Value) (p : Packed Value) (h : Return s (some p) t) :
    ∃ (child caller post : Frame Value) (rest : List (Frame Value)) (i : Nat),
      s.frames = child :: caller :: rest ∧ t.frames = post :: rest ∧
      child.owners = [] ∧ post.owners = caller.owners ∧
      post.copies[i]? = some (initialSlot p) ∧ post.copies.length = caller.copies.length ∧
      (∀ j : Nat, j ≠ i → post.copies[j]? = caller.copies[j]?) := by
  cases h with
  | checked child caller rest frames cont saved callerId clean resultArg allowed copies written =>
    cases hd : cont.destination with
    | none => simp [writeReturn,hd] at written
    | some i =>
      rw [hd] at written
      have selected := result_write_selected caller.copies i p copies written
      exact ⟨child,caller,_,rest,i,frames,rfl,clean,rfl,selected.1,selected.2,
        fun j different => result_write_cell_frame caller.copies i j p copies different written⟩

theorem live_parameter_result_is_original_capture {Shape : Type} {Value : Shape → Type}
    [DecidableEq Shape] (s t : State Value) (h : Trace s t) (valid : Valid s)
    (original current : Frame Value) (old : original ∈ s.frames) (now : current ∈ t.frames)
    (same : original.activation = current.activation) (shape : Shape) (i : Nat) (p : Packed Value)
    (permitted : Allowed current.captured (.copy shape [.param i]) (some p)) :
    p.1 = shape ∧ original.captured[i]? = some p := by
  have captured := (active_header_retains_captured s t h valid original current old now same).1
  have result := captured_parameter_result_exact current.captured shape i p permitted
  rwa [captured] at result

#print axioms initial_read
#print axioms capture_cons_exact
#print axioms capture_uninitialized
#print axioms capture_missing
#print axioms capture_length
#print axioms capture_index_exact
#print axioms capture_typed_exact
#print axioms capture_typed_reject_shape
#print axioms captured_parameter_result_exact
#print axioms literal_result_exact
#print axioms unit_no_payload
#print axioms copy_no_missing_payload
#print axioms result_write_exact
#print axioms result_write_wrong_shape
#print axioms result_write_cell_frame
#print axioms result_write_selected
#print axioms allowed_destination_can_write
#print axioms call_suspends_exact_caller
#print axioms call_captures_ordered_parameters
#print axioms return_requires_clean_and_preserves_owners
#print axioms return_exact_continuation
#print axioms unit_return_entire_caller_frame
#print axioms root_valid
#print axioms progress_preserves_live_below
#print axioms progress_monotone
#print axioms progress_absent_retired
#print axioms progress_new_identity
#print axioms remove_middle_sublist
#print axioms step_ids
#print axioms step_valid
#print axioms trace_valid
#print axioms trace_monotone
#print axioms retired_activation_never_reappears
#print axioms retired_owner_never_reappears
#print axioms suspended_replace_top
#print axioms suspended_pop_two_update
#print axioms step_preserves_suspended
#print axioms trace_preserves_suspended
#print axioms call_establishes_suspended_suffix
#print axioms active_work_preserves_original_caller
#print axioms trace_new_activation_has_birth
#print axioms trace_new_owner_has_birth
#print axioms header_activation_ids
#print axioms step_header_changes
#print axioms step_keeps_live_header
#print axioms trace_keeps_live_header
#print axioms unique_header_activation
#print axioms active_header_retains_captured
#print axioms capture_before_result_overwrite
#print axioms copy_return_exact_destination
#print axioms live_parameter_result_is_original_capture

end CopyHelperFrame
