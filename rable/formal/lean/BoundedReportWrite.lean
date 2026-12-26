import Lean

/-! Independent mathematical relation for bounded abstract completed write
responses. No host syscall, compiler semantics or liveness assumption. -/
namespace BoundedReportWrite

abbrev Byte := Fin 256

inductive Reply where
  | progress (n : Nat)
  | zeroProgress
  | error
  deriving DecidableEq, Repr

inductive Phase where
  | running
  | complete
  | zeroProgress
  | error
  deriving DecidableEq, Repr

structure Event where
  offset : Nat
  requested : List Byte
  reply : Reply
  accepted : List Byte
  deriving DecidableEq, Repr

structure State where
  delivered : List Byte
  remaining : List Byte
  history : List Event
  phase : Phase
  deriving DecidableEq, Repr

def init (target : List Byte) : State :=
  ⟨[], target, [], if target.isEmpty then .complete else .running⟩

def deliveredBy : List Event → List Byte
  | [] => []
  | event :: tail => event.accepted ++ deliveredBy tail

theorem delivered_append (a b : List Event) :
    deliveredBy (a ++ b) = deliveredBy a ++ deliveredBy b := by
  induction a with
  | nil => rfl
  | cons h t ih => simp [deliveredBy, ih, List.append_assoc]

def replyValid (reply : Reply) (requested : Nat) : Prop :=
  match reply with
  | .progress n => 0 < n ∧ n ≤ requested
  | _ => True

instance (reply : Reply) (requested : Nat) : Decidable (replyValid reply requested) := by
  cases reply <;> unfold replyValid <;> infer_instance

def advance (s : State) (reply : Reply) : State :=
  match reply with
  | .progress n =>
    let chunk := s.remaining.take n
    ⟨s.delivered ++ chunk, s.remaining.drop n,
      s.history ++ [⟨s.delivered.length, s.remaining, reply, chunk⟩],
      if n = s.remaining.length then .complete else .running⟩
  | .zeroProgress =>
    {s with history := s.history ++ [⟨s.delivered.length, s.remaining, reply, []⟩], phase := .zeroProgress}
  | .error =>
    {s with history := s.history ++ [⟨s.delivered.length, s.remaining, reply, []⟩], phase := .error}

def step (s : State) (reply : Reply) : Option State :=
  if s.phase = .running ∧ 0 < s.remaining.length ∧ replyValid reply s.remaining.length then
    some (advance s reply)
  else none

def counts (s : State) : Prop :=
  match s.phase with
  | .running => s.history.length ≤ s.delivered.length ∧ 0 < s.remaining.length
  | .complete => s.history.length ≤ s.delivered.length ∧ s.remaining = []
  | .zeroProgress | .error => s.history.length ≤ s.delivered.length + 1 ∧ 0 < s.remaining.length

structure Invariant (target : List Byte) (s : State) : Prop where
  exactSplit : s.delivered ++ s.remaining = target
  exactTrace : s.delivered = deliveredBy s.history
  count : counts s

theorem initiation (target : List Byte) : Invariant target (init target) := by
  cases target with
  | nil => exact ⟨rfl, rfl, ⟨Nat.le_refl _, rfl⟩⟩
  | cons b tail => simp [init, counts]; exact ⟨rfl, rfl, by simp [init, counts]⟩

theorem successful_step (s out : State) (reply : Reply) (h : step s reply = some out) :
    s.phase = .running ∧ 0 < s.remaining.length ∧ replyValid reply s.remaining.length ∧ out = advance s reply := by
  unfold step at h
  split at h
  · rename_i guard
    exact ⟨guard.1, guard.2.1, guard.2.2, (Option.some.inj h).symm⟩
  · contradiction

theorem advance_preserves (target : List Byte) (s : State) (inv : Invariant target s)
    (running : s.phase = .running) (positive : 0 < s.remaining.length)
    (reply : Reply) (valid : replyValid reply s.remaining.length) :
    Invariant target (advance s reply) := by
  have oldCount : s.history.length ≤ s.delivered.length := (by simpa [counts, running] using inv.count : s.history.length ≤ s.delivered.length ∧ 0 < s.remaining.length).1
  cases reply with
  | progress n =>
    obtain ⟨hn, hle⟩ := valid
    refine ⟨?_, ?_, ?_⟩
    · simp [advance, List.append_assoc, List.take_append_drop, inv.exactSplit]
    · simp [advance, delivered_append, deliveredBy, ← inv.exactTrace]
    · by_cases eq : n = s.remaining.length
      · simp [advance, counts, eq, List.drop_of_length_le, List.length_take]
        omega
      · simp [advance, counts, eq, List.length_take, List.length_drop, Nat.min_eq_left hle]
        omega
  | zeroProgress =>
    refine ⟨inv.exactSplit, ?_, ?_⟩
    · simp [advance, delivered_append, deliveredBy, inv.exactTrace]
    · simp [advance, counts, positive]; omega
  | error =>
    refine ⟨inv.exactSplit, ?_, ?_⟩
    · simp [advance, delivered_append, deliveredBy, inv.exactTrace]
    · simp [advance, counts, positive]; omega

theorem step_preserves (target : List Byte) (s out : State) (reply : Reply)
    (inv : Invariant target s) (h : step s reply = some out) : Invariant target out := by
  obtain ⟨running, positive, valid, rfl⟩ := successful_step s out reply h
  exact advance_preserves target s inv running positive reply valid

theorem prefix_exact (target : List Byte) (s : State) (inv : Invariant target s) :
    s.delivered = target.take s.delivered.length ∧ s.remaining = target.drop s.delivered.length := by
  rw [← inv.exactSplit]
  simp

theorem completion_exact (target : List Byte) (s : State) (inv : Invariant target s) (h : s.phase = .complete) :
    s.delivered = target := by
  have rem : s.remaining = [] := (by simpa [counts, h] using inv.count : s.history.length ≤ s.delivered.length ∧ s.remaining = []).2
  simpa [rem] using inv.exactSplit

theorem failure_preserves_prefix (s : State) (reply : Reply)
    (failure : reply = .zeroProgress ∨ reply = .error) :
    (advance s reply).delivered = s.delivered ∧ (advance s reply).remaining = s.remaining ∧
      (advance s reply).history = s.history ++ [⟨s.delivered.length, s.remaining, reply, []⟩] := by
  rcases failure with rfl | rfl <;> simp [advance]

theorem positive_rank (s out : State) (n : Nat) (h : step s (.progress n) = some out) :
    out.remaining.length < s.remaining.length := by
  obtain ⟨_, _, valid, rfl⟩ := successful_step s out (.progress n) h
  obtain ⟨positive, bounded⟩ := valid
  simp [advance, List.length_drop]
  omega

theorem attempts_bound (target : List Byte) (s : State) (inv : Invariant target s) :
    s.history.length ≤ target.length := by
  have exactLength := congrArg List.length inv.exactSplit
  simp only [List.length_append] at exactLength
  have h := inv.count
  cases phase : s.phase <;> simp [counts, phase] at h <;> omega

theorem terminal_stops (s : State) (reply : Reply) (terminal : s.phase ≠ .running) :
    step s reply = none := by simp [step, terminal]

-- Keep completed/failed terminal outcomes distinct from absent or malformed
-- schedules. The runner consumes only valid complete responses.
def run (s : State) (replies : List Reply) : State × List Reply :=
  match replies with
  | [] => (s, [])
  | reply :: tail =>
    match step s reply with
    | none => (s, replies)
    | some out => run out tail

theorem run_preserves (target : List Byte) (s : State) (replies : List Reply)
    (inv : Invariant target s) : Invariant target (run s replies).1 := by
  induction replies generalizing s with
  | nil => exact inv
  | cons reply tail ih =>
    simp only [run]
    split
    · exact inv
    · rename_i out h
      exact ih out (step_preserves target s out reply inv h)

theorem run_unused_suffix (s : State) (replies : List Reply) :
    ∃ consumed : List Reply, replies = consumed ++ (run s replies).2 := by
  induction replies generalizing s with
  | nil => exact ⟨[], rfl⟩
  | cons reply tail ih =>
    simp only [run]
    split
    · exact ⟨[], rfl⟩
    · rename_i out _
      obtain ⟨consumed, eq⟩ := ih out
      exact ⟨reply :: consumed, congrArg (List.cons reply) eq⟩

theorem completed_step_count (s out : State) (reply : Reply)
    (h : step s reply = some out) : out.history.length = s.history.length + 1 := by
  obtain ⟨_, _, _, rfl⟩ := successful_step s out reply h
  cases reply <;> simp [advance]

theorem run_consumed_count (s : State) (replies : List Reply) :
    (run s replies).1.history.length + (run s replies).2.length =
      s.history.length + replies.length := by
  induction replies generalizing s with
  | nil => simp [run]
  | cons reply tail ih =>
    simp only [run]
    split
    · rfl
    · rename_i out h
      have count := completed_step_count s out reply h
      have rec := ih out
      simp only [List.length_cons]
      omega

theorem complete_iff_delivered (target : List Byte) (s : State) (inv : Invariant target s) :
    s.phase = .complete ↔ s.delivered = target := by
  constructor
  · exact completion_exact target s inv
  · intro eq
    have splitLength := congrArg List.length inv.exactSplit
    simp only [List.length_append, eq] at splitLength
    have h := inv.count
    cases phase : s.phase <;> simp [counts, phase] at h <;> simp [phase] <;> omega

theorem failure_proper_prefix (target : List Byte) (s : State) (inv : Invariant target s)
    (failure : s.phase = .zeroProgress ∨ s.phase = .error) :
    s.delivered = target.take s.delivered.length ∧ s.delivered.length < target.length := by
  refine ⟨(prefix_exact target s inv).1, ?_⟩
  have splitLength := congrArg List.length inv.exactSplit
  simp only [List.length_append] at splitLength
  have h := inv.count
  rcases failure with phase | phase <;> simp [counts, phase] at h <;> omega

end BoundedReportWrite

#print axioms BoundedReportWrite.delivered_append
#print axioms BoundedReportWrite.initiation
#print axioms BoundedReportWrite.successful_step
#print axioms BoundedReportWrite.advance_preserves
#print axioms BoundedReportWrite.step_preserves
#print axioms BoundedReportWrite.prefix_exact
#print axioms BoundedReportWrite.completion_exact
#print axioms BoundedReportWrite.failure_preserves_prefix
#print axioms BoundedReportWrite.positive_rank
#print axioms BoundedReportWrite.attempts_bound
#print axioms BoundedReportWrite.terminal_stops
#print axioms BoundedReportWrite.run_preserves
#print axioms BoundedReportWrite.run_unused_suffix

#print axioms BoundedReportWrite.completed_step_count
#print axioms BoundedReportWrite.run_consumed_count
#print axioms BoundedReportWrite.complete_iff_delivered
#print axioms BoundedReportWrite.failure_proper_prefix
