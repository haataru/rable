import BoundedLineBytePacking
import BoundedReportWrite

/-! Independent finite composition of the existing mathematical line and
report relations. The application is an arbitrary (total mathematical) pure
transition over a state and completed line. No executable refinement or
host-progress assumption is made. Input data responses denote octets. -/
namespace BoundedMultiLine

open BoundedLineBytePacking (LineWords Terminal ReadResponse encodeLine readStep)
open BoundedReportWrite (Byte Reply)

structure ReadObservation where
  line : LineWords
  terminal : Option Terminal
  used : Nat
  unused : List ReadResponse

def scan : Nat → LineWords → List ReadResponse → ReadObservation
  | 0, line, reads => ⟨line, none, 0, reads⟩
  | _+1, line, [] => ⟨line, none, 0, []⟩
  | fuel+1, line, r :: rest =>
    let next := readStep line r
    match next.2 with
    | some terminal => ⟨next.1, some terminal, 1, rest⟩
    | none =>
      let out := scan fuel next.1 rest
      {out with used := out.used + 1}

theorem scan_bound (fuel : Nat) (line : LineWords) (reads : List ReadResponse) :
    (scan fuel line reads).used ≤ fuel := by
  induction fuel generalizing line reads with
  | zero => simp [scan]
  | succ fuel ih =>
    cases reads with
    | nil => simp [scan]
    | cons r rest =>
      simp only [scan]
      split
      · simp
      · exact Nat.succ_le_succ (ih (readStep line r).1 rest)

theorem scan_suffix (fuel : Nat) (line : LineWords) (reads : List ReadResponse) :
    reads = reads.take (scan fuel line reads).used ++ (scan fuel line reads).unused := by
  induction fuel generalizing line reads with
  | zero => simp [scan]
  | succ fuel ih =>
    cases reads with
    | nil => simp [scan]
    | cons r rest =>
      simp only [scan]
      split
      · simp
      · simp only [List.take_succ_cons, List.cons_append, List.cons.injEq, true_and]
        exact ih (readStep line r).1 rest

theorem scan_count (fuel : Nat) (line : LineWords) (reads : List ReadResponse) :
    (scan fuel line reads).used + (scan fuel line reads).unused.length = reads.length := by
  induction fuel generalizing line reads with
  | zero => simp [scan]
  | succ fuel ih =>
    cases reads with
    | nil => simp [scan]
    | cons r rest =>
      simp only [scan]
      split
      · simp; omega
      · have h := ih (readStep line r).1 rest
        dsimp only
        simp only [List.length_cons]
        omega

theorem scan_unterminated (fuel : Nat) (line : LineWords) (reads : List ReadResponse)
    (h : (scan fuel line reads).terminal = none) :
    BoundedLineBytePacking.continues line (reads.take (scan fuel line reads).used) := by
  induction fuel generalizing line reads with
  | zero => simp [scan, BoundedLineBytePacking.continues]
  | succ fuel ih =>
    cases reads with
    | nil => simp [BoundedLineBytePacking.continues]
    | cons r rest =>
      simp only [scan] at h ⊢
      cases heq : (readStep line r).2 with
      | some terminal => simp [heq] at h
      | none =>
        simp only [heq] at h ⊢
        simp only [List.take_succ_cons, BoundedLineBytePacking.continues]
        exact ⟨heq, ih _ _ h⟩

def readLine := scan 17 (encodeLine [])

theorem readLine_incomplete_short (reads : List ReadResponse)
    (h : (readLine reads).terminal = none) : (readLine reads).used < 17 := by
  have cont := scan_unterminated 17 (encodeLine []) reads h
  have bound := BoundedLineBytePacking.continuing_attempts_bound [] _ (by decide) cont
  have count := scan_count 17 (encodeLine []) reads
  simp only [List.length_nil, Nat.zero_add, List.length_take] at bound
  have le : (readLine reads).used ≤ reads.length := by unfold readLine; omega
  change min (readLine reads).used reads.length ≤ 16 at bound
  rw [Nat.min_eq_left le] at bound
  omega

-- Keep the physical stored extent separate from the internal overflow
-- sentinel. The pure transition also receives the terminal kind explicitly.
def inputWords (r : ReadObservation) : LineWords :=
  {r.line with used := BoundedLineBytePacking.storedUsed r.line}

theorem input_extent (r : ReadObservation) : (inputWords r).used ≤ 16 := by
  exact Nat.min_le_left 16 r.line.used

structure Proposal (S : Type) where
  next : S
  target : List Byte
  stop : Bool

abbrev Transition (S : Type) := S → Terminal → LineWords → Proposal S

structure OutputObservation (S : Type) where
  state : S
  accepted : List Byte
  writes : Nat
  unused : List Reply
  committed : Bool

-- Invalid extent consumes nothing. Valid output uses the existing checked
-- report relation, which retains accepted bytes even on error/incompleteness.
def output (state : S) (p : Proposal S) (writes : List Reply) : OutputObservation S :=
  if p.target.length ≤ 16 then
    let result := BoundedReportWrite.run (BoundedReportWrite.init p.target) writes
    let observed := result.1
    let unused := result.2
    let complete := decide (observed.phase = .complete)
    ⟨if complete then p.next else state, observed.delivered, observed.history.length, unused, complete⟩
  else ⟨state, [], 0, writes, false⟩

theorem output_invalid (state : S) (p : Proposal S) (writes : List Reply)
    (h : 16 < p.target.length) :
    output state p writes = ⟨state, [], 0, writes, false⟩ := by
  simp [output, Nat.not_le_of_lt h]

theorem output_bounds (state : S) (p : Proposal S) (writes : List Reply) :
    (output state p writes).writes ≤ 16 ∧ (output state p writes).accepted.length ≤ 16 := by
  unfold output
  split
  · rename_i h
    have inv := BoundedReportWrite.run_preserves p.target (BoundedReportWrite.init p.target)
      writes (BoundedReportWrite.initiation p.target)
    have hb := BoundedReportWrite.attempts_bound p.target _ inv
    have hl := congrArg List.length inv.exactSplit
    simp only [List.length_append] at hl
    dsimp only
    exact ⟨by omega, by omega⟩
  · simp

theorem output_suffix (state : S) (p : Proposal S) (writes : List Reply) :
    writes = writes.take (output state p writes).writes ++ (output state p writes).unused := by
  unfold output
  split
  · obtain ⟨consumed, eq⟩ := BoundedReportWrite.run_unused_suffix (BoundedReportWrite.init p.target) writes
    have count := BoundedReportWrite.run_consumed_count (BoundedReportWrite.init p.target) writes
    have len := congrArg List.length eq
    simp only [List.length_append] at len
    have zero : (BoundedReportWrite.init p.target).history.length = 0 := rfl
    rw [zero, Nat.zero_add] at count
    have hlen : consumed.length = (BoundedReportWrite.run (BoundedReportWrite.init p.target) writes).1.history.length := by omega
    simp only
    rw [← hlen]
    have takeEq : writes.take consumed.length = consumed := by
      calc
        writes.take consumed.length = (consumed ++ (BoundedReportWrite.run (BoundedReportWrite.init p.target) writes).2).take consumed.length := congrArg (List.take consumed.length) eq
        _ = consumed := by simp
    exact eq.trans (congrArg (fun front => front ++ (BoundedReportWrite.run (BoundedReportWrite.init p.target) writes).2) takeEq.symm)
  · simp

theorem output_count (state : S) (p : Proposal S) (writes : List Reply) :
    (output state p writes).writes + (output state p writes).unused.length = writes.length := by
  unfold output
  split
  · have count := BoundedReportWrite.run_consumed_count (BoundedReportWrite.init p.target) writes
    have zero : (BoundedReportWrite.init p.target).history.length = 0 := rfl
    rw [zero, Nat.zero_add] at count
    exact count
  · simp

theorem output_commit_exact (state : S) (p : Proposal S) (writes : List Reply)
    (h : p.target.length ≤ 16) :
    ((output state p writes).committed = true ↔ (output state p writes).accepted = p.target) ∧
    (output state p writes).accepted = p.target.take (output state p writes).accepted.length ∧
    (output state p writes).state = if (output state p writes).committed then p.next else state := by
  have inv := BoundedReportWrite.run_preserves p.target (BoundedReportWrite.init p.target)
    writes (BoundedReportWrite.initiation p.target)
  simp only [output, if_pos h, decide_eq_true_eq]
  exact ⟨BoundedReportWrite.complete_iff_delivered p.target _ inv,
    (BoundedReportWrite.prefix_exact p.target _ inv).1, trivial⟩

theorem failed_output (state : S) (p : Proposal S) (writes : List Reply)
    (h : p.target.length ≤ 16) (failed : (output state p writes).committed = false) :
    (output state p writes).state = state ∧
    (output state p writes).accepted = p.target.take (output state p writes).accepted.length ∧
    (output state p writes).accepted.length < p.target.length := by
  obtain ⟨eq, pref, st⟩ := output_commit_exact state p writes h
  have ne : (output state p writes).accepted ≠ p.target := by
    intro same
    have c := eq.mpr same
    simp [failed] at c
  have lt : (output state p writes).accepted.length < p.target.length := by
    apply Nat.lt_of_not_ge
    intro hn
    exact ne (pref.trans (List.take_of_length_le hn))
  exact ⟨by simpa [failed] using st, pref, lt⟩

structure Round (S : Type) where
  state : S
  reads : Nat
  writes : Nat
  accepted : List Byte
  unusedReads : List ReadResponse
  unusedWrites : List Reply
  again : Bool

def round (transition : Transition S) (state : S) (reads : List ReadResponse)
    (writes : List Reply) : Round S :=
  let input := readLine reads
  match input.terminal with
  | none | some .emptyEof => ⟨state, input.used, 0, [], input.unused, writes, false⟩
  | some terminal =>
    let p := transition state terminal (inputWords input)
    let out := output state p writes
    ⟨out.state, input.used, out.writes, out.accepted, input.unused, out.unused,
      out.committed && decide (terminal = .lf) && !p.stop⟩

theorem round_bounds (transition : Transition S) (state : S) (reads : List ReadResponse)
    (writes : List Reply) :
    (round transition state reads writes).reads ≤ 17 ∧
    (round transition state reads writes).writes ≤ 16 ∧
    (round transition state reads writes).accepted.length ≤ 16 := by
  have h := scan_bound 17 (encodeLine []) reads
  simp only [round]
  split
  · exact ⟨h, by simp, by simp⟩
  · exact ⟨h, by simp, by simp⟩
  · rename_i terminal _ _
    exact ⟨h, output_bounds state (transition state terminal (inputWords (readLine reads))) writes⟩

theorem round_suffix (transition : Transition S) (state : S) (reads : List ReadResponse)
    (writes : List Reply) :
    reads = reads.take (round transition state reads writes).reads ++ (round transition state reads writes).unusedReads ∧
    writes = writes.take (round transition state reads writes).writes ++ (round transition state reads writes).unusedWrites := by
  have h := scan_suffix 17 (encodeLine []) reads
  simp only [round]
  split
  · exact ⟨h, by simp⟩
  · exact ⟨h, by simp⟩
  · rename_i terminal _ _
    exact ⟨h, output_suffix state (transition state terminal (inputWords (readLine reads))) writes⟩

theorem round_count (transition : Transition S) (state : S) (reads : List ReadResponse)
    (writes : List Reply) :
    (round transition state reads writes).reads + (round transition state reads writes).unusedReads.length = reads.length ∧
    (round transition state reads writes).writes + (round transition state reads writes).unusedWrites.length = writes.length := by
  have h := scan_count 17 (encodeLine []) reads
  simp only [round]
  split
  · exact ⟨h, by simp⟩
  · exact ⟨h, by simp⟩
  · rename_i terminal _ _
    exact ⟨h, output_count state (transition state terminal (inputWords (readLine reads))) writes⟩

theorem terminal_stops (transition : Transition S) (state : S) (reads : List ReadResponse)
    (writes : List Reply) (h : (readLine reads).terminal ≠ some .lf) :
    (round transition state reads writes).again = false := by
  simp only [round]
  split <;> try rfl
  rename_i terminal _ heq
  have ne : terminal ≠ .lf := by intro eq; exact h (heq.trans (congrArg some eq))
  simp [ne]

theorem empty_eof (transition : Transition S) (state : S) (reads : List ReadResponse)
    (writes : List Reply) (h : (readLine reads).terminal = some .emptyEof) :
    round transition state reads writes = ⟨state, (readLine reads).used, 0, [], (readLine reads).unused, writes, false⟩ := by
  simp [round, h]

structure Run (S : Type) where
  state : S
  lines : Nat
  reads : Nat
  writes : Nat
  accepted : List Byte
  unusedReads : List ReadResponse
  unusedWrites : List Reply

def finish (r : Round S) : Run S :=
  ⟨r.state, 1, r.reads, r.writes, r.accepted, r.unusedReads, r.unusedWrites⟩

def combine (r : Round S) (tail : Run S) : Run S :=
  ⟨tail.state, tail.lines + 1, r.reads + tail.reads, r.writes + tail.writes,
    r.accepted ++ tail.accepted, tail.unusedReads, tail.unusedWrites⟩

def run (transition : Transition S) : Nat → S → List ReadResponse → List Reply → Run S
  | 0, state, reads, writes => ⟨state, 0, 0, 0, [], reads, writes⟩
  | fuel+1, state, reads, writes =>
    let r := round transition state reads writes
    if r.again then combine r (run transition fuel r.state r.unusedReads r.unusedWrites)
    else finish r

theorem run_bounds (transition : Transition S) (fuel : Nat) (state : S)
    (reads : List ReadResponse) (writes : List Reply) :
    let out := run transition fuel state reads writes
    out.lines ≤ fuel ∧ out.reads ≤ 17 * out.lines ∧
    out.writes ≤ 16 * out.lines ∧ out.accepted.length ≤ 16 * out.lines := by
  induction fuel generalizing state reads writes with
  | zero => simp [run]
  | succ fuel ih =>
    simp only [run]
    let r := round transition state reads writes
    have hb := round_bounds transition state reads writes

    split
    · have ht := ih r.state r.unusedReads r.unusedWrites
      dsimp only [r] at ht
      simp only [combine, List.length_append]
      omega
    · simp only [finish]
      omega

theorem run_count (transition : Transition S) (fuel : Nat) (state : S)
    (reads : List ReadResponse) (writes : List Reply) :
    let out := run transition fuel state reads writes
    out.reads + out.unusedReads.length = reads.length ∧ out.writes + out.unusedWrites.length = writes.length := by
  induction fuel generalizing state reads writes with
  | zero => simp [run]
  | succ fuel ih =>
    simp only [run]
    let r := round transition state reads writes
    have h := round_count transition state reads writes
    split
    · have ht := ih r.state r.unusedReads r.unusedWrites
      dsimp only [r] at ht
      simp only [combine]
      omega
    · exact h

theorem run_32_bound (transition : Transition S) (state : S) (reads : List ReadResponse)
    (writes : List Reply) :
    let out := run transition 32 state reads writes
    out.lines ≤ 32 ∧ out.reads ≤ 544 ∧ out.writes ≤ 512 ∧ out.accepted.length ≤ 512 := by
  have h := run_bounds transition 32 state reads writes
  dsimp only at h ⊢
  omega

theorem run_terminal_no_resync (transition : Transition S) (fuel : Nat) (state : S)
    (reads : List ReadResponse) (writes : List Reply)
    (h : (round transition state reads writes).again = false) :
    run transition (fuel+1) state reads writes = finish (round transition state reads writes) := by
  simp [run, h]

-- A failed valid report ends this run with the previous state, while its
-- actual accepted prefix remains visible. Any earlier completed rounds keep
-- their accepted bytes by `combine`; no rollback is implied.
theorem run_failed_report (transition : Transition S) (fuel : Nat) (state : S)
    (reads : List ReadResponse) (writes : List Reply) (terminal : Terminal)
    (readDone : (readLine reads).terminal = some terminal)
    (notEmpty : terminal ≠ .emptyEof)
    (bounded : (transition state terminal (inputWords (readLine reads))).target.length ≤ 16)
    (failed : (output state (transition state terminal (inputWords (readLine reads))) writes).committed = false) :
    let p := transition state terminal (inputWords (readLine reads))
    let out := run transition (fuel+1) state reads writes
    out.lines = 1 ∧ out.state = state ∧
      out.accepted = p.target.take out.accepted.length ∧ out.accepted.length < p.target.length ∧
      out.unusedReads = (readLine reads).unused ∧ out.unusedWrites = (output state p writes).unused := by
  have h := failed_output state (transition state terminal (inputWords (readLine reads))) writes bounded failed
  cases terminal <;> simp [run, round, readDone, failed, finish] at notEmpty ⊢ <;> exact h

theorem run_empty_eof (transition : Transition S) (fuel : Nat) (state : S)
    (reads : List ReadResponse) (writes : List Reply)
    (readDone : (readLine reads).terminal = some .emptyEof) :
    run transition (fuel+1) state reads writes = ⟨state, 1, (readLine reads).used, 0, [], (readLine reads).unused, writes⟩ := by
  simp [run, empty_eof transition state reads writes readDone, finish]

-- Compose witnesses by concatenation, without replacing the original
-- schedule in an expression that also depends on that schedule.
theorem prefix_compose (xs ys zs : List A) (frontA frontB : List A)
    (h : xs = frontA ++ ys) (k : ys = frontB ++ zs) :
    xs = (frontA ++ frontB) ++ zs := by
  calc
    xs = frontA ++ ys := h
    _ = frontA ++ (frontB ++ zs) := congrArg (List.append frontA) k
    _ = (frontA ++ frontB) ++ zs := (List.append_assoc _ _ _).symm

theorem run_suffix (transition : Transition S) (fuel : Nat) (state : S)
    (reads : List ReadResponse) (writes : List Reply) :
    let out := run transition fuel state reads writes
    (∃ front, reads = front ++ out.unusedReads) ∧ (∃ front, writes = front ++ out.unusedWrites) := by
  induction fuel generalizing state reads writes with
  | zero => exact ⟨⟨[], rfl⟩, ⟨[], rfl⟩⟩
  | succ fuel ih =>
    simp only [run]
    let r := round transition state reads writes
    have h := round_suffix transition state reads writes
    split
    · obtain ⟨⟨readFront, readEq⟩, ⟨writeFront, writeEq⟩⟩ := ih r.state r.unusedReads r.unusedWrites
      exact ⟨⟨reads.take r.reads ++ readFront, prefix_compose _ _ _ _ _ h.1 readEq⟩,
        ⟨writes.take r.writes ++ writeFront, prefix_compose _ _ _ _ _ h.2 writeEq⟩⟩
    · exact ⟨⟨reads.take r.reads, h.1⟩, ⟨writes.take r.writes, h.2⟩⟩

theorem run_exact_suffix (transition : Transition S) (fuel : Nat) (state : S)
    (reads : List ReadResponse) (writes : List Reply) :
    let out := run transition fuel state reads writes
    reads = reads.take out.reads ++ out.unusedReads ∧ writes = writes.take out.writes ++ out.unusedWrites := by
  obtain ⟨⟨readFront, readEq⟩, ⟨writeFront, writeEq⟩⟩ := run_suffix transition fuel state reads writes
  have count := run_count transition fuel state reads writes
  have readLen := congrArg List.length readEq
  have writeLen := congrArg List.length writeEq
  dsimp only at count
  simp only [List.length_append] at readLen writeLen
  have rn : (run transition fuel state reads writes).reads = readFront.length := by omega
  have wn : (run transition fuel state reads writes).writes = writeFront.length := by omega
  dsimp only
  rw [rn, wn]
  constructor
  · have tk : reads.take readFront.length = readFront := by
      calc
        reads.take readFront.length = (readFront ++ (run transition fuel state reads writes).unusedReads).take readFront.length := congrArg (List.take readFront.length) readEq
        _ = readFront := by simp
    rw [tk]
    exact readEq
  · have tk : writes.take writeFront.length = writeFront := by
      calc
        writes.take writeFront.length = (writeFront ++ (run transition fuel state reads writes).unusedWrites).take writeFront.length := congrArg (List.take writeFront.length) writeEq
        _ = writeFront := by simp
    rw [tk]
    exact writeEq

end BoundedMultiLine

#print axioms BoundedMultiLine.scan_bound
#print axioms BoundedMultiLine.scan_suffix
#print axioms BoundedMultiLine.output_invalid
#print axioms BoundedMultiLine.output_bounds
#print axioms BoundedMultiLine.output_suffix
#print axioms BoundedMultiLine.output_commit_exact
#print axioms BoundedMultiLine.failed_output
#print axioms BoundedMultiLine.round_bounds
#print axioms BoundedMultiLine.round_suffix
#print axioms BoundedMultiLine.terminal_stops
#print axioms BoundedMultiLine.empty_eof
#print axioms BoundedMultiLine.run_bounds
#print axioms BoundedMultiLine.run_32_bound
#print axioms BoundedMultiLine.run_terminal_no_resync
#print axioms BoundedMultiLine.prefix_compose
#print axioms BoundedMultiLine.run_suffix

#print axioms BoundedMultiLine.scan_count
#print axioms BoundedMultiLine.scan_unterminated
#print axioms BoundedMultiLine.readLine_incomplete_short
#print axioms BoundedMultiLine.output_count
#print axioms BoundedMultiLine.round_count
#print axioms BoundedMultiLine.run_count
#print axioms BoundedMultiLine.run_exact_suffix

#print axioms BoundedMultiLine.input_extent
#print axioms BoundedMultiLine.run_failed_report
#print axioms BoundedMultiLine.run_empty_eof
