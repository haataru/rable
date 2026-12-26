import Lean

/-! Independent mathematical model of a bounded byte frame accumulator.
LF emits the current frame and resets. End-of-input emits only a pending
(nonempty before truncation) frame. This is not a compiler or I/O model. -/
namespace BoundedLineAccumulator

structure Frame where
  bytes : List UInt8
  overflow : Bool
  deriving DecidableEq, Repr

def empty : Frame := ⟨[], false⟩

def summarize (capacity : Nat) (raw : List UInt8) : Frame :=
  ⟨raw.take capacity, decide (capacity < raw.length)⟩

-- The stored list cannot grow beyond capacity and an overlong line keeps
-- its original prefix. A distinct sentinel suffices to classify overflow.
def used (capacity : Nat) (frame : Frame) : Nat :=
  if frame.overflow then capacity + 1 else frame.bytes.length

def push (capacity : Nat) (frame : Frame) (byte : UInt8) : Frame :=
  if frame.bytes.length < capacity then
    ⟨frame.bytes ++ [byte], frame.overflow⟩
  else
    ⟨frame.bytes, true⟩

theorem summarize_empty (capacity : Nat) : summarize capacity [] = empty := by
  simp [summarize, empty]

theorem summarize_used (capacity : Nat) (raw : List UInt8) :
    used capacity (summarize capacity raw) = min (capacity+1) raw.length := by
  unfold used summarize
  simp only [decide_eq_true_eq, List.length_take]
  split <;> omega

theorem summarize_bounded (capacity : Nat) (raw : List UInt8) :
    (summarize capacity raw).bytes.length ≤ capacity ∧
    used capacity (summarize capacity raw) ≤ capacity+1 := by
  rw [summarize_used]
  simp [summarize]
  omega

theorem push_exact (capacity : Nat) (raw : List UInt8) (byte : UInt8) :
    push capacity (summarize capacity raw) byte =
      summarize capacity (raw ++ [byte]) := by
  by_cases h : raw.length < capacity
  · have hl : raw.length ≤ capacity := by omega
    have hr : (raw ++ [byte]).length ≤ capacity := by simp; omega
    simp [push, summarize, List.take_of_length_le hl, List.take_of_length_le hr,
      h, Nat.not_lt_of_ge hl, Nat.not_lt_of_ge hr]
    omega
  · have hl : capacity ≤ raw.length := by omega
    have hr : capacity < (raw ++ [byte]).length := by simp; omega
    simp [push, summarize, List.length_take, Nat.min_eq_left hl,
      List.take_append_of_le_length hl, hr]
    omega

theorem fold_exact (capacity : Nat) (before suffix : List UInt8) :
    suffix.foldl (push capacity) (summarize capacity before) =
      summarize capacity (before ++ suffix) := by
  induction suffix generalizing before with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons, push_exact, ih, List.append_assoc, List.singleton_append]

theorem pending_iff (capacity : Nat) (raw : List UInt8) :
    used capacity (summarize capacity raw) ≠ 0 ↔ raw ≠ [] := by
  rw [summarize_used]
  cases raw <;> simp <;> omega

theorem overflow_exact (capacity : Nat) (raw : List UInt8) :
    (summarize capacity raw).overflow = true ↔ capacity < raw.length := by
  simp [summarize]

theorem overflow_full (capacity : Nat) (raw : List UInt8)
    (h : (summarize capacity raw).overflow = true) :
    (summarize capacity raw).bytes.length = capacity := by
  have hn := (overflow_exact capacity raw).mp h
  simp [summarize, Nat.min_eq_left (Nat.le_of_lt hn)]

theorem overlong_prefix_retained (capacity : Nat) (raw suffix : List UInt8)
    (h : capacity < raw.length) :
    summarize capacity (raw ++ suffix) = summarize capacity raw := by
  have h' : capacity < (raw ++ suffix).length := by simp; omega
  simp [summarize, h, h', List.take_append_of_le_length (Nat.le_of_lt h)]
  omega

def lf : UInt8 := 10

def step (capacity : Nat) (frame : Frame) (byte : UInt8) : Option Frame × Frame :=
  if byte = lf then (some frame, empty) else (none, push capacity frame byte)

-- A fixed-size implementation may retain the frame and signal readiness,
-- then require the caller to consume it before explicitly resetting.
def receive (capacity : Nat) (frame : Frame) (byte : UInt8) : Frame × Bool :=
  if byte = lf then (frame, true) else (push capacity frame byte, false)

def consumeReady (result : Frame × Bool) : Option Frame × Frame :=
  if result.2 then (some result.1, empty) else (none, result.1)

theorem receive_then_reset (capacity : Nat) (frame : Frame) (byte : UInt8) :
    consumeReady (receive capacity frame byte) = step capacity frame byte := by
  by_cases h : byte = lf <;> simp [receive, consumeReady, step, h]

def referenceStep (raw : List UInt8) (byte : UInt8) : Option (List UInt8) × List UInt8 :=
  if byte = lf then (some raw, []) else (none, raw ++ [byte])

def finish (capacity : Nat) (frame : Frame) : Option Frame :=
  if used capacity frame = 0 then none else some frame

def referenceFinish (raw : List UInt8) : Option (List UInt8) :=
  if raw = [] then none else some raw

theorem step_exact (capacity : Nat) (raw : List UInt8) (byte : UInt8) :
    let (emitted, pending) := referenceStep raw byte
    step capacity (summarize capacity raw) byte =
      (emitted.map (summarize capacity), summarize capacity pending) := by
  by_cases h : byte = lf
  · simp [step, referenceStep, h, summarize_empty]
  · simp [step, referenceStep, h, push_exact]

theorem finish_exact (capacity : Nat) (raw : List UInt8) :
    finish capacity (summarize capacity raw) =
      (referenceFinish raw).map (summarize capacity) := by
  unfold finish referenceFinish
  by_cases h : raw = []
  · subst raw
    simp [summarize_empty, empty, used]
  · have hu := (pending_iff capacity raw).mpr h
    simp [hu, h]

-- Recursive streams collect emitted records and keep the pending state.
-- The empty stream does not itself generate a record.
def scan (capacity : Nat) (frame : Frame) : List UInt8 → List Frame × Frame
  | [] => ([],frame)
  | b::rest =>
    let (emitted, next) := step capacity frame b
    let (records, pending) := scan capacity next rest
    (emitted.toList ++ records, pending)

def referenceScan (raw : List UInt8) : List UInt8 → List (List UInt8) × List UInt8
  | [] => ([],raw)
  | b::rest =>
    let (emitted, next) := referenceStep raw b
    let (records, pending) := referenceScan next rest
    (emitted.toList ++ records, pending)

theorem scan_exact (capacity : Nat) (raw bytes : List UInt8) :
    let (lines, pending) := referenceScan raw bytes
    scan capacity (summarize capacity raw) bytes =
      (lines.map (summarize capacity), summarize capacity pending) := by
  induction bytes generalizing raw with
  | nil => rfl
  | cons b rest ih =>
    by_cases h : b = lf
    · simp [scan, referenceScan, step, referenceStep, h, ← summarize_empty capacity,
        ih [], List.map_append]
    · simp [scan, referenceScan, step, referenceStep, h, push_exact,
        ih (raw ++ [b])]

def collect (capacity : Nat) (bytes : List UInt8) : List Frame :=
  let (records, pending) := scan capacity empty bytes
  records ++ (finish capacity pending).toList

def referenceCollect (bytes : List UInt8) : List (List UInt8) :=
  let (records, pending) := referenceScan [] bytes
  records ++ (referenceFinish pending).toList

-- Complete finite stream including EOF; all reference line boundaries have
-- exactly one corresponding frame in original order.
theorem collect_exact (capacity : Nat) (bytes : List UInt8) :
    collect capacity bytes = (referenceCollect bytes).map (summarize capacity) := by
  unfold collect referenceCollect
  rw [← summarize_empty capacity, scan_exact]
  rcases referenceScan [] bytes with ⟨records, pending⟩
  simp only [finish_exact, List.map_append]
  cases referenceFinish pending <;> rfl

-- Newline on empty pending data is a real empty line, not EOF/no event.
theorem distinct_empty_boundary (capacity : Nat) :
    step capacity empty lf = (some empty, empty) ∧ finish capacity empty = none := by
  simp [step, finish, used, empty]

-- Even capacity zero must retain the fact of receiving nonempty data.
theorem zero_capacity_pending (b : UInt8) :
    finish 0 (push 0 empty b) = some ⟨[],true⟩ := by
  simp [push, empty, used, finish]

end BoundedLineAccumulator

#print axioms BoundedLineAccumulator.summarize_empty
#print axioms BoundedLineAccumulator.summarize_used
#print axioms BoundedLineAccumulator.summarize_bounded
#print axioms BoundedLineAccumulator.push_exact
#print axioms BoundedLineAccumulator.fold_exact
#print axioms BoundedLineAccumulator.pending_iff
#print axioms BoundedLineAccumulator.overflow_exact
#print axioms BoundedLineAccumulator.overlong_prefix_retained
#print axioms BoundedLineAccumulator.step_exact
#print axioms BoundedLineAccumulator.finish_exact
#print axioms BoundedLineAccumulator.scan_exact
#print axioms BoundedLineAccumulator.distinct_empty_boundary
#print axioms BoundedLineAccumulator.zero_capacity_pending
#print axioms BoundedLineAccumulator.overflow_full
#print axioms BoundedLineAccumulator.receive_then_reset
#print axioms BoundedLineAccumulator.collect_exact
