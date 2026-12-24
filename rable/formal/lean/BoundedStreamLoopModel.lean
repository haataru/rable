import Lean

/-! Independent first bounded stream-loop abstraction. The caller has
successfully reserved one initialized-empty byte owner of capacity N <= 64.
Each transition is conditional on a normal host response; the model says
nothing about completion of a blocked I/O request. Failed allocation and
cleanup are outside this isolated loop relation.
-/
namespace BoundedStreamLoopModel

abbrev Byte := Fin 256

inductive Response where
  | byte (value : Byte)
  | eof
  | error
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
  history : List Response
  phase : Phase
  deriving DecidableEq, Repr

def init (owner limit : Nat) : State :=
  {owner, capacity := limit, limit, attempts := 0, contents := [], history := [],
    phase := if limit = 0 then .exhausted else .running}

def project : List Response → List Byte
  | [] => []
  | .byte b :: rest => b :: project rest
  | .eof :: rest | .error :: rest => project rest

theorem project_append (a b : List Response) :
    project (a ++ b) = project a ++ project b := by
  induction a with
  | nil => rfl
  | cons event rest ih => cases event <;> simp [project, ih]

theorem project_bytes (bytes : List Byte) :
    project (bytes.map Response.byte) = bytes := by
  induction bytes with
  | nil => rfl
  | cons b rest ih => simp [project, ih]

-- The full observed trace contains only successes until an optional final
-- EOF/error. This relation rules out silently discarding an earlier failure.
def expectedHistory (phase : Phase) (contents : List Byte) : List Response :=
  match phase with
  | .running | .exhausted => contents.map Response.byte
  | .eof => contents.map Response.byte ++ [.eof]
  | .error => contents.map Response.byte ++ [.error]

def phaseBounds (s : State) : Prop :=
  match s.phase with
  | .running => s.contents.length = s.attempts ∧ s.attempts < s.limit
  | .exhausted => s.contents.length = s.attempts ∧ s.attempts = s.limit
  | .eof | .error => s.contents.length + 1 = s.attempts

structure Invariant (s : State) : Prop where
  limitBound : s.limit ≤ 64
  capacityExact : s.capacity = s.limit
  attemptsBound : s.attempts ≤ s.limit
  traceCount : s.attempts = s.history.length
  traceShape : s.history = expectedHistory s.phase s.contents
  phaseCount : phaseBounds s

def Enabled (s : State) : Prop := s.phase = .running ∧ s.attempts < s.limit

instance (s : State) : Decidable (Enabled s) := by
  unfold Enabled
  infer_instance

-- This function consumes an already supplied normal host result. It never
-- fabricates a byte on EOF or error and increments the request count once
-- for every normal result, including a failed read.
def respond (s : State) (response : Response) : State :=
  match response with
  | .byte b =>
      {s with attempts := s.attempts + 1, contents := s.contents ++ [b], history := s.history ++ [.byte b], phase := if s.attempts + 1 = s.limit then .exhausted else .running}
  | .eof =>
      {s with attempts := s.attempts + 1, history := s.history ++ [.eof], phase := .eof}
  | .error =>
      {s with attempts := s.attempts + 1, history := s.history ++ [.error], phase := .error}

def step (s : State) (response : Response) : Option State :=
  if Enabled s then some (respond s response) else none

theorem initiation (owner limit : Nat) (bounded : limit ≤ 64) :
    Invariant (init owner limit) := by
  by_cases zero : limit = 0
  · subst limit
    exact ⟨by simp [init], rfl, Nat.le_refl _, rfl, rfl, ⟨rfl,rfl⟩⟩
  · refine ⟨bounded, rfl, Nat.zero_le _, rfl, ?_, ?_⟩
    · simp [init, zero, expectedHistory]
    · simp [init, zero, phaseBounds]
      omega

theorem head_counts (s : State) (inv : Invariant s) (running : s.phase = .running) :
    s.contents.length = s.attempts ∧ s.attempts < s.limit := by
  simpa [phaseBounds, running] using inv.phaseCount

theorem trace_projection (s : State) (inv : Invariant s) :
    project s.history = s.contents := by
  rw [inv.traceShape]
  cases s.phase <;> simp [expectedHistory, project_append, project_bytes, project]

theorem initialized_bounds (s : State) (inv : Invariant s) :
    s.contents.length ≤ s.capacity := by
  have count := inv.phaseCount
  have cap := inv.capacityExact
  have bound := inv.attemptsBound
  cases h : s.phase <;> simp [phaseBounds, h] at count <;> omega

theorem extracts_normal (s out : State) (response : Response)
    (h : step s response = some out) :
    Enabled s ∧ out = respond s response := by
  unfold step at h
  split at h
  · rename_i guard
    exact ⟨guard, (Option.some.inj h).symm⟩
  · contradiction

theorem respond_preserves (s : State) (inv : Invariant s) (guard : Enabled s)
    (response : Response) : Invariant (respond s response) := by
  have head := head_counts s inv guard.1
  have shape : s.history = s.contents.map Response.byte := by
    simpa [expectedHistory, guard.1] using inv.traceShape
  have htrace := inv.traceCount
  have nextBound : s.attempts + 1 ≤ s.limit := by omega
  cases response with
  | byte b =>
    by_cases full : s.attempts + 1 = s.limit
    · refine ⟨inv.limitBound, inv.capacityExact, nextBound, ?_, ?_, ?_⟩
      · simp [respond, htrace]
      · simp [respond, full, expectedHistory, shape]
      · simp [respond, full, phaseBounds, head.1]
    · refine ⟨inv.limitBound, inv.capacityExact, nextBound, ?_, ?_, ?_⟩
      · simp [respond, htrace]
      · simp [respond, full, expectedHistory, shape]
      · simp [respond, full, phaseBounds, head.1]
        omega
  | eof =>
    refine ⟨inv.limitBound, inv.capacityExact, nextBound, ?_, ?_, ?_⟩
    · simp [respond, htrace]
    · simp [respond, expectedHistory, shape]
    · simp [respond, phaseBounds, head.1]
  | error =>
    refine ⟨inv.limitBound, inv.capacityExact, nextBound, ?_, ?_, ?_⟩
    · simp [respond, htrace]
    · simp [respond, expectedHistory, shape]
    · simp [respond, phaseBounds, head.1]

theorem preservation (s out : State) (inv : Invariant s) (response : Response)
    (h : step s response = some out) : Invariant out := by
  obtain ⟨guard, produced⟩ := extracts_normal s out response h
  rw [produced]
  exact respond_preserves s inv guard response

theorem normal_frame (s out : State) (response : Response)
    (h : step s response = some out) :
    out.owner = s.owner ∧ out.capacity = s.capacity ∧ out.limit = s.limit := by
  rw [(extracts_normal s out response h).2]
  cases response <;> exact ⟨rfl,rfl,rfl⟩

theorem normal_attempt (s out : State) (response : Response)
    (h : step s response = some out) :
    out.attempts = s.attempts + 1 ∧ out.history = s.history ++ [response] := by
  rw [(extracts_normal s out response h).2]
  cases response <;> exact ⟨rfl,rfl⟩

theorem byte_effect_exact (s out : State) (b : Byte)
    (h : step s (.byte b) = some out) :
    out.contents = s.contents ++ [b] := by
  rw [(extracts_normal s out (.byte b) h).2]; rfl

theorem eof_effect_exact (s out : State) (h : step s .eof = some out) :
    out.phase = .eof ∧ out.contents = s.contents := by
  rw [(extracts_normal s out .eof h).2]; exact ⟨rfl,rfl⟩

theorem error_effect_exact (s out : State) (h : step s .error = some out) :
    out.phase = .error ∧ out.contents = s.contents := by
  rw [(extracts_normal s out .error h).2]; exact ⟨rfl,rfl⟩

theorem final_failure_counts (s : State) (inv : Invariant s)
    (terminal : s.phase = .eof ∨ s.phase = .error) :
    s.contents.length + 1 = s.attempts := by
  rcases terminal with h | h <;> simpa [phaseBounds, h] using inv.phaseCount

theorem terminal_no_request (s : State) (response : Response)
    (terminal : s.phase ≠ .running) :
    step s response = none := by simp [step, Enabled, terminal]

theorem exhausted_exact (s : State) (inv : Invariant s) (done : s.phase = .exhausted) :
    s.contents.length = s.attempts ∧ s.attempts = s.limit := by
  simpa [phaseBounds, done] using inv.phaseCount

theorem normal_variant_decreases (s out : State) (response : Response)
    (h : step s response = some out) :
    out.limit - out.attempts < s.limit - s.attempts := by
  have g := (extracts_normal s out response h).1.2
  have attempt := (normal_attempt s out response h).1
  have cap := (normal_frame s out response h).2.2
  omega

-- A finite sequence of normal responses. There is deliberately no rule
-- requiring the environment to produce another response.
inductive Run : State → List Response → State → Prop where
  | nil (s : State) : Run s [] s
  | cons {s next out response rest} :
      step s response = some next → Run next rest out → Run s (response :: rest) out

theorem run_preserves {s out : State} {events : List Response}
    (inv : Invariant s) (run : Run s events out) : Invariant out := by
  induction run with
  | nil => exact inv
  | cons step rest ih => exact ih (preservation _ _ inv _ step)

theorem run_attempts {s out : State} {events : List Response} (run : Run s events out) :
    out.attempts = s.attempts + events.length := by
  induction run with
  | nil => simp
  | cons step rest ih =>
    have inc := (normal_attempt _ _ _ step).1
    simp [List.length_cons]
    omega

theorem run_limit {s out : State} {events : List Response} (run : Run s events out) :
    out.limit = s.limit := by
  induction run with
  | nil => rfl
  | cons step rest ih =>
    exact ih.trans (normal_frame _ _ _ step).2.2

theorem run_owner_frame {s out : State} {events : List Response} (run : Run s events out) :
    out.owner = s.owner ∧ out.capacity = s.capacity ∧ out.limit = s.limit := by
  induction run with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons hstep hrest ih =>
    have frame := normal_frame _ _ _ hstep
    exact ⟨ih.1.trans frame.1, ih.2.1.trans frame.2.1, ih.2.2.trans frame.2.2⟩

theorem run_trace_exact {s out : State} {events : List Response} (run : Run s events out) :
    out.history = s.history ++ events := by
  induction run with
  | nil => simp
  | cons hstep hrest ih =>
    rw [ih, (normal_attempt _ _ _ hstep).2]
    simp

theorem initial_run_observation (owner limit : Nat) (bounded : limit ≤ 64)
    (events : List Response) (out : State) (run : Run (init owner limit) events out) :
    out.contents = project events ∧ out.attempts = events.length := by
  have inv := run_preserves (initiation owner limit bounded) run
  have trace : out.history = events := by simpa [init] using run_trace_exact run
  exact ⟨(trace_projection out inv).symm.trans (congrArg project trace),
    by simpa [init] using run_attempts run⟩

theorem run_requests_bound {s out : State} {events : List Response}
    (inv : Invariant s) (run : Run s events out) :
    events.length ≤ s.limit - s.attempts := by
  have live := run_preserves inv run
  have count := run_attempts run
  have limit := run_limit run
  have bounded := live.attemptsBound
  omega

theorem run_byte_contents {s out : State} (bytes : List Byte)
    (run : Run s (bytes.map Response.byte) out) :
    out.contents = s.contents ++ bytes := by
  induction bytes generalizing s out with
  | nil =>
    cases run
    simp
  | cons byte tail ih =>
    cases run with
    | cons hstep hrest =>
      rw [ih hrest, byte_effect_exact _ _ _ hstep]
      simp

theorem initial_full_schedule_exhausts (owner limit : Nat) (bounded : limit ≤ 64)
    (bytes : List Byte) (count : bytes.length = limit) (out : State)
    (run : Run (init owner limit) (bytes.map Response.byte) out) :
    out.phase = .exhausted ∧ out.contents = bytes := by
  have inv := run_preserves (initiation owner limit bounded) run
  have lengthEq : out.attempts = limit := by
    simpa [init, count] using run_attempts run
  have limitEq : out.limit = limit := by simpa [init] using run_limit run
  have bytesEq : out.contents = bytes := by simpa [init] using run_byte_contents bytes run
  have countFact := inv.phaseCount
  have len : out.contents.length = limit := by rw [bytesEq, count]
  constructor
  · cases state : out.phase <;> simp [phaseBounds, state] at countFact ⊢ <;> omega
  · exact bytesEq

theorem zero_limit_no_request (owner : Nat) (response : Response) :
    step (init owner 0) response = none := by simp [step, Enabled, init]

end BoundedStreamLoopModel

#print axioms BoundedStreamLoopModel.project_append
#print axioms BoundedStreamLoopModel.project_bytes
#print axioms BoundedStreamLoopModel.initiation
#print axioms BoundedStreamLoopModel.head_counts
#print axioms BoundedStreamLoopModel.trace_projection
#print axioms BoundedStreamLoopModel.initialized_bounds
#print axioms BoundedStreamLoopModel.extracts_normal
#print axioms BoundedStreamLoopModel.respond_preserves
#print axioms BoundedStreamLoopModel.preservation
#print axioms BoundedStreamLoopModel.normal_frame
#print axioms BoundedStreamLoopModel.normal_attempt
#print axioms BoundedStreamLoopModel.byte_effect_exact
#print axioms BoundedStreamLoopModel.eof_effect_exact
#print axioms BoundedStreamLoopModel.error_effect_exact
#print axioms BoundedStreamLoopModel.final_failure_counts
#print axioms BoundedStreamLoopModel.terminal_no_request
#print axioms BoundedStreamLoopModel.exhausted_exact
#print axioms BoundedStreamLoopModel.normal_variant_decreases
#print axioms BoundedStreamLoopModel.run_preserves
#print axioms BoundedStreamLoopModel.run_attempts
#print axioms BoundedStreamLoopModel.run_limit
#print axioms BoundedStreamLoopModel.run_requests_bound
#print axioms BoundedStreamLoopModel.run_byte_contents
#print axioms BoundedStreamLoopModel.initial_full_schedule_exhausts
#print axioms BoundedStreamLoopModel.zero_limit_no_request
#print axioms BoundedStreamLoopModel.run_owner_frame
#print axioms BoundedStreamLoopModel.run_trace_exact
#print axioms BoundedStreamLoopModel.initial_run_observation
