import Lean

/-! Independent finite-state chunked input-loop model. The only initial
assumption is successful reservation of one empty owner. A normal host
read may return any nonempty finite prefix up to the requested count,
EOF or Error. Empty Data is not a successful response. No assumption of
a full read, future response, timing, blocking termination or allocation
success is encoded in the transition relation.
-/
namespace BulkStreamLoopModel

abbrev Byte := Fin 256

inductive Reply where
  | data (chunk : List Byte)
  | eof
  | error
  deriving DecidableEq, Repr

structure Event where
  requested : Nat
  reply : Reply
  deriving DecidableEq, Repr

inductive Phase where
  | running
  | exhausted
  | eof
  | error
  deriving DecidableEq, Repr

structure State where
  owner : Nat
  capacity : Nat
  limit : Nat
  attempts : Nat
  contents : List Byte
  history : List Event
  phase : Phase
  deriving DecidableEq, Repr

def init (owner limit : Nat) : State :=
  {owner, capacity := limit, limit, attempts := 0, contents := [], history := [], phase := if limit = 0 then .exhausted else .running}

def payload : Reply → List Byte
  | .data chunk => chunk
  | .eof | .error => []

def project : List Event → List Byte
  | [] => []
  | event :: tail => payload event.reply ++ project tail

theorem project_append (a b : List Event) :
    project (a ++ b) = project a ++ project b := by
  induction a with
  | nil => rfl
  | cons event tail ih => simp [project, ih, List.append_assoc]

def Reply.Valid (reply : Reply) (requested : Nat) : Prop :=
  match reply with
  | .data chunk => 0 < chunk.length ∧ chunk.length ≤ requested
  | .eof | .error => True

instance (reply : Reply) (requested : Nat) : Decidable (reply.Valid requested) := by
  cases reply <;> unfold Reply.Valid <;> infer_instance

def enabled (s : State) (requested : Nat) : Prop :=
  s.phase = .running ∧ 0 < requested ∧ requested ≤ s.limit - s.contents.length

instance (s : State) (requested : Nat) : Decidable (enabled s requested) := by
  unfold enabled
  infer_instance

def isData (event : Event) : Bool :=
  match event.reply with
  | .data _ => true
  | .eof | .error => false

def allData (events : List Event) : Prop := events.all isData = true

-- A terminal read can occur only at the end of the trace. All prior
-- observations are successful positive-length chunks.
def traceShape (s : State) : Prop :=
  match s.phase with
  | .running | .exhausted => allData s.history
  | .eof => ∃ before requested, s.history = before ++ [{requested, reply := .eof}] ∧ allData before
  | .error => ∃ before requested, s.history = before ++ [{requested, reply := .error}] ∧ allData before

def phaseBounds (s : State) : Prop :=
  match s.phase with
  | .running => s.attempts ≤ s.contents.length ∧ s.contents.length < s.limit
  | .exhausted => s.attempts ≤ s.contents.length ∧ s.contents.length = s.limit
  | .eof | .error => s.attempts ≤ s.contents.length + 1 ∧ s.contents.length < s.limit

-- The equality to the projected successful-prefix trace is stronger than
-- an extent bound. The request bound follows from phaseBounds, not from
-- enumerating possible byte lists or assuming the host fills a request.
structure Invariant (s : State) : Prop where
  capacityExact : s.capacity = s.limit
  lengthBound : s.contents.length ≤ s.limit
  traceCount : s.attempts = s.history.length
  prefixExact : s.contents = project s.history
  shape : traceShape s
  phaseCount : phaseBounds s

def respond (s : State) (requested : Nat) (reply : Reply) : State :=
  match reply with
  | .data chunk =>
      {s with attempts := s.attempts + 1, contents := s.contents ++ chunk, history := s.history ++ [{requested, reply}], phase := if s.contents.length + chunk.length = s.limit then .exhausted else .running}
  | .eof =>
      {s with attempts := s.attempts + 1, history := s.history ++ [{requested, reply}], phase := .eof}
  | .error =>
      {s with attempts := s.attempts + 1, history := s.history ++ [{requested, reply}], phase := .error}

-- One guarded normal response transition. Invalid requests, empty/oversize
-- successful replies and all requests after termination have no transition.
def step (s : State) (event : Event) : Option State :=
  if enabled s event.requested ∧ event.reply.Valid event.requested then
    some (respond s event.requested event.reply)
  else none

theorem initiation (owner limit : Nat) : Invariant (init owner limit) := by
  by_cases zero : limit = 0
  · subst limit
    exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl, ⟨Nat.le_refl _,rfl⟩⟩
  · refine ⟨rfl, Nat.zero_le _, rfl, rfl, ?_, ?_⟩
    · simp [init, zero, traceShape, allData]
    · simp [init, zero, phaseBounds]
      omega

theorem head_counts (s : State) (inv : Invariant s) (head : s.phase = .running) :
    s.attempts ≤ s.contents.length ∧ s.contents.length < s.limit := by
  simpa [phaseBounds, head] using inv.phaseCount

theorem remaining_guard (s : State) (inv : Invariant s) (head : s.phase = .running) :
    enabled s (s.limit - s.contents.length) := by
  have count := head_counts s inv head
  exact ⟨head, by omega, Nat.le_refl _⟩

theorem request_bound (s : State) (inv : Invariant s) :
    s.attempts ≤ s.limit := by
  have len := inv.lengthBound
  have phase := inv.phaseCount
  cases h : s.phase <;> simp [phaseBounds,h] at phase <;> omega

theorem initialized_bounds (s : State) (inv : Invariant s) :
    s.contents.length ≤ s.capacity := by
  rw [inv.capacityExact]
  exact inv.lengthBound

theorem extracts_normal (s out : State) (event : Event)
    (h : step s event = some out) :
    enabled s event.requested ∧ event.reply.Valid event.requested ∧
    out = respond s event.requested event.reply := by
  unfold step at h
  split at h
  · rename_i guard
    exact ⟨guard.1,guard.2,(Option.some.inj h).symm⟩
  · contradiction

theorem respond_preserves (s : State) (inv : Invariant s) (requested : Nat)
    (guard : enabled s requested) (reply : Reply) (good : reply.Valid requested) :
    Invariant (respond s requested reply) := by
  have count := head_counts s inv guard.1
  have dataOnly : allData s.history := by
    simpa [traceShape, guard.1] using inv.shape
  have bound := guard.2.2
  have oldTrace := inv.traceCount
  have oldPrefix := inv.prefixExact
  cases reply with
  | data chunk =>
    have positive : 0 < chunk.length := good.1
    have maxChunk : chunk.length ≤ requested := good.2
    have fits : s.contents.length + chunk.length ≤ s.limit := by omega
    by_cases full : s.contents.length + chunk.length = s.limit
    · refine ⟨inv.capacityExact, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [respond] using fits
      · simp [respond, oldTrace]
      · simp [respond, project_append, project, payload, oldPrefix]
      · simp [respond, full, traceShape, allData, List.all_append, isData]
        simpa [allData, isData] using dataOnly
      · simp [respond, full, phaseBounds]
        omega
    · refine ⟨inv.capacityExact, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [respond] using fits
      · simp [respond, oldTrace]
      · simp [respond, project_append, project, payload, oldPrefix]
      · simp [respond, full, traceShape, allData, List.all_append, isData]
        simpa [allData, isData] using dataOnly
      · simp [respond, full, phaseBounds]
        omega
  | eof =>
    refine ⟨inv.capacityExact, inv.lengthBound, ?_, ?_, ?_, ?_⟩
    · simp [respond, oldTrace]
    · simp [respond, project_append, project, payload, oldPrefix]
    · exact ⟨s.history,requested,rfl,dataOnly⟩
    · simp [respond, phaseBounds]
      omega
  | error =>
    refine ⟨inv.capacityExact, inv.lengthBound, ?_, ?_, ?_, ?_⟩
    · simp [respond, oldTrace]
    · simp [respond, project_append, project, payload, oldPrefix]
    · exact ⟨s.history,requested,rfl,dataOnly⟩
    · simp [respond, phaseBounds]
      omega

theorem preservation (s out : State) (inv : Invariant s) (event : Event)
    (h : step s event = some out) : Invariant out := by
  obtain ⟨guard, good, produced⟩ := extracts_normal s out event h
  rw [produced]
  exact respond_preserves s inv event.requested guard event.reply good

theorem normal_frame (s out : State) (event : Event) (h : step s event = some out) :
    out.owner = s.owner ∧ out.capacity = s.capacity ∧ out.limit = s.limit := by
  rw [(extracts_normal s out event h).2.2]
  cases event.reply <;> exact ⟨rfl,rfl,rfl⟩

theorem normal_request (s out : State) (event : Event) (h : step s event = some out) :
    out.attempts = s.attempts + 1 := by
  rw [(extracts_normal s out event h).2.2]
  cases event.reply <;> rfl

theorem normal_history (s out : State) (event : Event) (h : step s event = some out) :
    out.history = s.history ++ [event] := by
  rw [(extracts_normal s out event h).2.2]
  cases event with
  | mk requested reply => cases reply <;> rfl

theorem chunk_effect_exact (s out : State) (requested : Nat) (chunk : List Byte)
    (h : step s {requested, reply := .data chunk} = some out) :
    out.contents = s.contents ++ chunk ∧
    out.contents.length = s.contents.length + chunk.length ∧
    0 < chunk.length ∧ chunk.length ≤ requested := by
  obtain ⟨_, good, produced⟩ := extracts_normal s out {requested, reply := .data chunk} h
  rw [produced]
  exact ⟨rfl, List.length_append, good.1, good.2⟩

theorem eof_effect_exact (s out : State) (requested : Nat)
    (h : step s {requested, reply := .eof} = some out) :
    out.phase = .eof ∧ out.contents = s.contents := by
  rw [(extracts_normal s out {requested, reply := .eof} h).2.2]
  exact ⟨rfl,rfl⟩

theorem error_effect_exact (s out : State) (requested : Nat)
    (h : step s {requested, reply := .error} = some out) :
    out.phase = .error ∧ out.contents = s.contents := by
  rw [(extracts_normal s out {requested, reply := .error} h).2.2]
  exact ⟨rfl,rfl⟩

theorem no_zero_request (s : State) (reply : Reply) :
    step s {requested := 0, reply} = none := by simp [step, enabled]

theorem no_oversize_request (s : State) (requested : Nat) (reply : Reply)
    (oversize : s.limit - s.contents.length < requested) :
    step s {requested, reply} = none := by
  have noFit : ¬ requested ≤ s.limit - s.contents.length := by omega
  simp [step, enabled, noFit]

theorem no_empty_success (s : State) (requested : Nat) :
    step s {requested, reply := .data []} = none := by simp [step, Reply.Valid]

theorem no_oversize_reply (s : State) (requested : Nat) (chunk : List Byte)
    (tooLong : requested < chunk.length) :
    step s {requested, reply := .data chunk} = none := by
  have noFit : ¬ chunk.length ≤ requested := by omega
  simp [step, Reply.Valid, noFit]

theorem terminal_no_request (s : State) (event : Event) (terminal : s.phase ≠ .running) :
    step s event = none := by simp [step, enabled, terminal]

theorem chunk_variant_decreases (s out : State) (requested : Nat) (chunk : List Byte)
    (h : step s {requested, reply := .data chunk} = some out) :
    out.limit - out.contents.length < s.limit - s.contents.length := by
  have guard := (extracts_normal s out {requested, reply := .data chunk} h).1
  have frame := (normal_frame s out {requested, reply := .data chunk} h).2.2
  obtain ⟨_, size, positive, fits⟩ := chunk_effect_exact s out requested chunk h
  have bound := guard.2.2
  change requested ≤ s.limit - s.contents.length at bound
  omega

theorem short_chunk_is_not_eof (s out : State) (requested : Nat) (chunk : List Byte)
    (h : step s {requested, reply := .data chunk} = some out)
    (short : chunk.length < requested) :
    out.phase = .running := by
  have guard := (extracts_normal s out {requested, reply := .data chunk} h).1
  have bound := guard.2.2
  have pos := guard.2.1
  change requested ≤ s.limit - s.contents.length at bound
  change 0 < requested at pos
  have noFull : s.contents.length + chunk.length ≠ s.limit := by omega
  rw [(extracts_normal s out {requested, reply := .data chunk} h).2.2]
  simp [respond, noFull]

theorem chunk_exhausts_exactly (s out : State) (requested : Nat) (chunk : List Byte)
    (h : step s {requested, reply := .data chunk} = some out)
    (full : s.contents.length + chunk.length = s.limit) :
    out.phase = .exhausted := by
  rw [(extracts_normal s out {requested, reply := .data chunk} h).2.2]
  simp [respond, full]

theorem chunk_request_bounds (s out : State) (requested : Nat) (chunk : List Byte)
    (h : step s {requested, reply := .data chunk} = some out) :
    0 < chunk.length ∧ chunk.length ≤ requested ∧
    requested ≤ s.limit - s.contents.length := by
  obtain ⟨guard, good, _⟩ := extracts_normal s out {requested, reply := .data chunk} h
  exact ⟨good.1,good.2,guard.2.2⟩

theorem exhausted_iff_full (s : State) (inv : Invariant s) :
    s.phase = .exhausted ↔ s.contents.length = s.limit := by
  have count := inv.phaseCount
  cases h : s.phase <;> simp [phaseBounds,h] at count ⊢ <;> omega

inductive Run : State → List Event → State → Prop where
  | nil (s : State) : Run s [] s
  | cons {s next out event rest} :
      step s event = some next → Run next rest out → Run s (event :: rest) out

theorem run_preserves {s out : State} {events : List Event}
    (inv : Invariant s) (run : Run s events out) : Invariant out := by
  induction run with
  | nil => exact inv
  | cons hstep hrest ih => exact ih (preservation _ _ inv _ hstep)

theorem run_attempts {s out : State} {events : List Event} (run : Run s events out) :
    out.attempts = s.attempts + events.length := by
  induction run with
  | nil => simp
  | cons hstep hrest ih =>
    have inc := normal_request _ _ _ hstep
    simp [List.length_cons]
    omega

theorem run_history {s out : State} {events : List Event} (run : Run s events out) :
    out.history = s.history ++ events := by
  induction run with
  | nil => simp
  | cons hstep hrest ih =>
    rw [ih, normal_history _ _ _ hstep]
    simp

theorem run_frame {s out : State} {events : List Event} (run : Run s events out) :
    out.owner = s.owner ∧ out.capacity = s.capacity ∧ out.limit = s.limit := by
  induction run with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons hstep hrest ih =>
    have frame := normal_frame _ _ _ hstep
    exact ⟨ih.1.trans frame.1, ih.2.1.trans frame.2.1, ih.2.2.trans frame.2.2⟩

theorem run_requests_bound {s out : State} {events : List Event}
    (inv : Invariant s) (run : Run s events out) :
    events.length ≤ s.limit - s.attempts := by
  have finalBound := request_bound out (run_preserves inv run)
  have count := run_attempts run
  have limit := (run_frame run).2.2
  omega

theorem run_exact_payload {s out : State} {events : List Event}
    (inv : Invariant s) (run : Run s events out) :
    out.contents = s.contents ++ project events := by
  have finalInv := run_preserves inv run
  rw [finalInv.prefixExact, run_history run, project_append, inv.prefixExact]

theorem initial_run_observation (owner limit : Nat)
    (events : List Event) (out : State) (run : Run (init owner limit) events out) :
    out.contents = project events ∧ out.attempts = events.length ∧ events.length ≤ limit := by
  have inv := initiation owner limit
  exact ⟨by simpa [init] using run_exact_payload inv run,
    by simpa [init] using run_attempts run,
    by simpa [init] using run_requests_bound inv run⟩

theorem zero_limit_no_request (owner : Nat) (event : Event) :
    step (init owner 0) event = none := by simp [step,enabled,init]

end BulkStreamLoopModel

#print axioms BulkStreamLoopModel.project_append
#print axioms BulkStreamLoopModel.initiation
#print axioms BulkStreamLoopModel.head_counts
#print axioms BulkStreamLoopModel.remaining_guard
#print axioms BulkStreamLoopModel.request_bound
#print axioms BulkStreamLoopModel.initialized_bounds
#print axioms BulkStreamLoopModel.extracts_normal
#print axioms BulkStreamLoopModel.respond_preserves
#print axioms BulkStreamLoopModel.preservation
#print axioms BulkStreamLoopModel.normal_frame
#print axioms BulkStreamLoopModel.normal_request
#print axioms BulkStreamLoopModel.normal_history
#print axioms BulkStreamLoopModel.chunk_effect_exact
#print axioms BulkStreamLoopModel.eof_effect_exact
#print axioms BulkStreamLoopModel.error_effect_exact
#print axioms BulkStreamLoopModel.no_zero_request
#print axioms BulkStreamLoopModel.no_oversize_request
#print axioms BulkStreamLoopModel.no_empty_success
#print axioms BulkStreamLoopModel.no_oversize_reply
#print axioms BulkStreamLoopModel.terminal_no_request
#print axioms BulkStreamLoopModel.chunk_variant_decreases
#print axioms BulkStreamLoopModel.short_chunk_is_not_eof
#print axioms BulkStreamLoopModel.chunk_exhausts_exactly
#print axioms BulkStreamLoopModel.run_preserves
#print axioms BulkStreamLoopModel.run_attempts
#print axioms BulkStreamLoopModel.run_history
#print axioms BulkStreamLoopModel.run_frame
#print axioms BulkStreamLoopModel.run_requests_bound
#print axioms BulkStreamLoopModel.run_exact_payload
#print axioms BulkStreamLoopModel.initial_run_observation
#print axioms BulkStreamLoopModel.zero_limit_no_request
#print axioms BulkStreamLoopModel.chunk_request_bounds
#print axioms BulkStreamLoopModel.exhausted_iff_full
