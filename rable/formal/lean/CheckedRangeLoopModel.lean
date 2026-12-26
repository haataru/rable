import Lean

/-! Independent checked, half-open range-loop semantics on mathematical
natural and bounded integer counters and a sequential state. This is not a proof of the Rust
MIR lowerer, verifier, Cranelift backend, or effect/loan implementation. -/
namespace CheckedRangeLoopModel

def snapshotEndpoints {S : Type} (s : S)
    (left right : S → Nat × S) : Nat × Nat × S :=
  let (lo,s1) := left s
  let (hi,s2) := right s1
  (lo,hi,s2)

theorem start_snapshot {S : Type} (s : S) (left right : S → Nat × S) :
    (snapshotEndpoints s left right).1 = (left s).1 := rfl

theorem end_observes_left {S : Type} (s : S) (left right : S → Nat × S) :
    (snapshotEndpoints s left right).2 = right (left s).2 := rfl

theorem endpoint_order_fixture :
    snapshotEndpoints 0 (fun s => (s+2,s+1)) (fun s => (s+4,s+10)) = (2,5,11) := rfl

inductive Entry where
  | bypass | reject | exit | body
  deriving DecidableEq, Repr

-- A reversed range skips its invariant entry. Equal endpoints reach the
-- ordered header and must establish the invariant, then do no body work.
def entry (lo hi : Nat) (invariant : Bool) : Entry :=
  if hi < lo then .bypass
  else if !invariant then .reject
  else if lo < hi then .body else .exit

theorem reversed_bypasses (lo hi : Nat) (inv : Bool) (h : hi < lo) :
    entry lo hi inv = .bypass := by simp [entry,h]

theorem ordered_requires_invariant (lo hi : Nat) (h : lo ≤ hi) :
    entry lo hi false = .reject := by
  have hn : ¬ hi < lo := by omega
  simp [entry,hn]

theorem equal_checks_then_exits (i : Nat) :
    entry i i true = .exit ∧ entry i i false = .reject := by simp [entry]

theorem ordered_nonempty_enters (lo hi : Nat) (h : lo < hi) :
    entry lo hi true = .body := by
  have hn : ¬ hi < lo := by omega
  simp [entry,hn,h]

def enumerate (start : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => start :: enumerate (start+1) n

def indices (lo hi : Nat) := enumerate lo (hi-lo)

theorem enumerate_length (lo n : Nat) : (enumerate lo n).length=n := by
  induction n generalizing lo <;> simp_all [enumerate]

theorem enumerate_membership (lo n k : Nat) :
    k ∈ enumerate lo n ↔ lo ≤ k ∧ k < lo+n := by
  induction n generalizing lo with
  | zero => simp [enumerate]
  | succ n ih =>
    simp [enumerate,ih]
    omega

theorem half_open_membership (lo hi k : Nat) :
    k ∈ indices lo hi ↔ lo ≤ k ∧ k < hi := by
  unfold indices
  rw [enumerate_membership]
  omega

theorem half_open_length (lo hi : Nat) :
    (indices lo hi).length=hi-lo := enumerate_length _ _

theorem reversed_or_equal_empty (lo hi : Nat) (h : hi ≤ lo) :
    indices lo hi=[] := by
  have he : hi-lo=0 := by omega
  simp [indices,he,enumerate]

theorem excludes_upper_endpoint (lo hi : Nat) : hi ∉ indices lo hi := by
  simp [half_open_membership]

theorem includes_lower_when_nonempty (lo hi : Nat) (h : lo < hi) :
    lo ∈ indices lo hi := (half_open_membership lo hi lo).mpr ⟨Nat.le_refl _,h⟩

theorem enumerate_strictly_increasing (lo n : Nat) :
    (enumerate lo n).Pairwise (· < ·) := by
  induction n generalizing lo with
  | zero => simp [enumerate]
  | succ n ih =>
    simp only [enumerate,List.pairwise_cons]
    refine ⟨?_,ih (lo+1)⟩
    intro k hk
    have hm := (enumerate_membership (lo+1) n k).mp hk
    omega

theorem half_open_ordered (lo hi : Nat) : (indices lo hi).Pairwise (· < ·) :=
  enumerate_strictly_increasing lo (hi-lo)

def maxU64 : Nat := 18446744073709551615

theorem checked_successor (cursor upper : Nat) (h : cursor < upper)
    (cap : upper ≤ maxU64) : cursor+1 ≤ maxU64 := by omega

theorem counter_preserves_bounds (lo cursor upper : Nat)
    (h : lo ≤ cursor ∧ cursor < upper) :
    lo ≤ cursor+1 ∧ cursor+1 ≤ upper := by omega

theorem measure_progress (cursor upper : Nat) (h : cursor < upper) :
    upper-(cursor+1)+1 = upper-cursor ∧ upper-(cursor+1)<upper-cursor := by omega

theorem measure_positive (cursor upper : Nat) (h : cursor < upper) :
    0 < upper-cursor := by omega

theorem upper_boundary_singleton :
    indices (maxU64-1) maxU64=[maxU64-1] := by decide

theorem max_u64_exit_no_increment :
    entry maxU64 maxU64 true=.exit ∧ indices maxU64 maxU64=[] := by
  exact ⟨(equal_checks_then_exits maxU64).1, reversed_or_equal_empty _ _ (Nat.le_refl _)⟩

inductive Step (S R : Type) where
  | next (state : S)
  | stop (value : R)

inductive Outcome (S R : Type) where
  | complete (cursor : Nat) (state : S)
  | returned (cursor : Nat) (value : R)

-- Fuel here is exactly the mathematical number of candidate range indices.
-- Only a continuing body advances the hidden counter; early return stops.
def walk {S R : Type} (body : Nat → S → Step S R) :
    Nat → Nat → S → List Nat × Outcome S R
  | 0,i,s => ([],.complete i s)
  | n+1,i,s =>
    match body i s with
    | .stop r => ([i],.returned i r)
    | .next state =>
      let (visited,outcome) := walk body n (i+1) state
      (i::visited,outcome)

theorem walk_trace_prefix {S R : Type} (body : Nat → S → Step S R)
    (n i : Nat) (s : S) :
    ∃ rest, enumerate i n = (walk body n i s).1++rest := by
  induction n generalizing i s with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    cases h : body i s with
    | stop v =>
      exact ⟨enumerate (i+1) n,by simp [enumerate,walk,h]⟩
    | next s' =>
      obtain ⟨rest,hr⟩ := ih (i+1) s'
      exact ⟨rest,by simp [enumerate,walk,h,hr]⟩

theorem walk_trace_bound {S R : Type} (body : Nat → S → Step S R)
    (n i : Nat) (s : S) : (walk body n i s).1.length ≤ n := by
  obtain ⟨rest,h⟩ := walk_trace_prefix body n i s
  have he := congrArg List.length h
  simp [enumerate_length] at he
  omega

theorem completed_exact_trace {S R : Type} (body : Nat → S → Step S R)
    {n i s cursor final} (h : (walk body n i s).2 = .complete cursor final) :
    (walk body n i s).1=enumerate i n ∧ cursor=i+n := by
  induction n generalizing i s with
  | zero =>
    simp [walk] at h
    obtain ⟨hc,_⟩ := h
    simp [walk,enumerate,← hc]
  | succ n ih =>
    cases hs : body i s with
    | stop r => simp [walk,hs] at h
    | next s' =>
      have hn : (walk body n (i+1) s').2=.complete cursor final := by simpa [walk,hs] using h
      obtain ⟨ht,hc⟩ := ih hn
      simp [walk,enumerate,hs,ht]
      omega

theorem early_return_stops {S R : Type} (body : Nat → S → Step S R)
    (n i : Nat) (s : S) (value : R) (h : body i s = .stop value) :
    walk body (n+1) i s = ([i],.returned i value) := by simp [walk,h]

theorem returned_index_in_range {S R : Type} (body : Nat → S → Step S R)
    {n i s cursor value} (h : (walk body n i s).2 = .returned cursor value) :
    i ≤ cursor ∧ cursor < i+n := by
  induction n generalizing i s with
  | zero => simp [walk] at h
  | succ n ih =>
    cases hs : body i s with
    | stop v =>
      simp [walk,hs] at h
      omega
    | next s' =>
      have hn : (walk body n (i+1) s').2=.returned cursor value := by simpa [walk,hs] using h
      have hb := ih hn
      omega

def countBody (_i count : Nat) : Step Nat Unit := .next (count+1)

theorem count_exact (n i count : Nat) :
    walk countBody n i count = (enumerate i n,.complete (i+n) (count+n)) := by
  induction n generalizing i count with
  | zero => simp [walk,enumerate]
  | succ n ih =>
    simp [walk,countBody,ih,enumerate,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

def findBody (needle cursor : Nat) (_state : Unit) : Step Unit Nat :=
  if cursor=needle then .stop cursor else .next ()

theorem find_when_inside (needle n i : Nat) (h : i≤needle ∧ needle<i+n) :
    (walk (findBody needle) n i ()).2 = .returned needle needle := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases eq : i=needle
    · simp [walk,findBody,eq]
    · have hnext : i+1≤needle ∧ needle<i+1+n := by omega
      simp [walk,findBody,eq,ih (i+1) hnext]

theorem find_when_outside (needle n i : Nat) (h : needle<i ∨ i+n≤needle) :
    (walk (findBody needle) n i ()).2 = .complete (i+n) () := by
  induction n generalizing i with
  | zero => simp [walk]
  | succ n ih =>
    have ne : i≠needle := by omega
    have hnext : needle<i+1 ∨ (i+1)+n≤needle := by omega
    simp [walk,findBody,ne,ih (i+1) hnext,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

def goodOutcome {S R : Type} (upper : Nat) (inv : Nat → S → Prop)
    (returned : R → Prop) : Outcome S R → Prop
  | .complete cursor state => cursor=upper ∧ inv cursor state
  | .returned cursor value => cursor<upper ∧ returned value

-- Ordinary Hoare-style loop proof at the ordered header. The user invariant
-- is a premise on entry and every continuing body transition must preserve
-- it. A returning body establishes its own function result condition.
theorem invariant_preservation {S R : Type} (body : Nat → S → Step S R)
    (upper : Nat) (inv : Nat → S → Prop) (returned : R → Prop)
    (next : ∀ i s s', i<upper → inv i s → body i s = .next s' → inv (i+1) s')
    (stop : ∀ i s v, i<upper → inv i s → body i s = .stop v → returned v)
    (n i : Nat) (s : S) (endEq : i+n=upper) (entryInv : inv i s) :
    goodOutcome upper inv returned (walk body n i s).2 := by
  induction n generalizing i s with
  | zero =>
    simp [walk,goodOutcome,entryInv] at *
    exact endEq
  | succ n ih =>
    have hb : i<upper := by omega
    cases hs : body i s with
    | stop v => simp [walk,hs,goodOutcome,hb,stop i s v hb entryInv hs]
    | next s' =>
      have hnext := next i s s' hb entryInv hs
      have hEnd : i+1+n=upper := by omega
      simpa [walk,hs] using ih (i+1) s' hEnd hnext

-- A borrowed or disjoint frame is an explicit mathematical projection.
-- If every continuing transition retains it, normal loop completion does.
theorem frame_preserved {S R F : Type} (body : Nat → S → Step S R) (frame : S → F)
    (preserves : ∀ i s s', body i s=.next s' → frame s'=frame s)
    {n i s cursor final} (h : (walk body n i s).2=.complete cursor final) :
    frame final=frame s := by
  induction n generalizing i s with
  | zero =>
    simp [walk] at h
    rw [← h.2]
  | succ n ih =>
    cases hs : body i s with
    | stop v => simp [walk,hs] at h
    | next s' =>
      have hn : (walk body n (i+1) s').2=.complete cursor final := by simpa [walk,hs] using h
      exact (ih hn).trans (preserves i s s' hs)

-- Lexical binder assignment models a fresh inner lookup map, not mutating
-- the outer binding. Endpoint expressions retain their pre-binder map.
def bind (environment : Nat → Nat) (name value : Nat) : Nat → Nat :=
  fun key => if key=name then value else environment key

theorem bound_cursor_lookup (env : Nat → Nat) (name value : Nat) :
    bind env name value name=value := by simp [bind]

theorem unrelated_name_preserved (env : Nat → Nat) (name key value : Nat) (h : key≠name) :
    bind env name value key=env key := by simp [bind,h]

theorem same_name_inner_endpoints (outer : Nat → Nat) (name value : Nat) :
    let inner := bind outer name value
    let lo := inner name
    let hi := inner name+1
    let nested := bind inner name lo
    lo=value ∧ hi=value+1 ∧ nested name=value := by simp [bind]

theorem outer_binding_unchanged (env : Nat → Nat) (name value : Nat) :
    (bind env name value) name=value ∧ env name=env name := by simp [bind]

-- The value zero of the natural machine is the *lower representable value*
-- of the source type, not necessarily mathematical zero. No conversion to
-- an unsigned source type takes place in the implementation.
def offset (floor value : Int) : Nat := (value - floor).toNat

def rank (cursor upper : Int) : Nat := (upper - cursor).toNat

theorem offset_faithful {floor value : Int} (h : floor ≤ value) :
    floor + (offset floor value : Int) = value := by
  unfold offset
  omega

-- On representable endpoints this transports the existing natural entry
-- semantics, including the distinction between equal and reversed ranges.
theorem typed_entry {floor lo hi : Int} (hl : floor ≤ lo) (hh : floor ≤ hi)
    (inv : Bool) :
    entry (offset floor lo) (offset floor hi) inv =
      (if hi < lo then .bypass else if !inv then .reject
       else if lo < hi then .body else .exit) := by
  have l := offset_faithful hl
  have r := offset_faithful hh
  have rev : offset floor hi < offset floor lo ↔ hi < lo := by omega
  have ord : offset floor lo < offset floor hi ↔ lo < hi := by omega
  simp only [entry, rev, ord]

-- The count of the existing trace is exact even across signed zero.
theorem typed_trace_length {floor lo hi : Int} (hl : floor ≤ lo) (hh : floor ≤ hi) :
    (indices (offset floor lo) (offset floor hi)).length = rank lo hi := by
  rw [half_open_length]
  unfold rank offset
  omega

theorem typed_trace_contains {floor lo hi : Int} (j : Nat)
    (hl : floor ≤ lo) (hh : floor ≤ hi) :
    j ∈ indices (offset floor lo) (offset floor hi) ↔
      lo ≤ floor + (j : Int) ∧ floor + (j : Int) < hi := by
  rw [half_open_membership]
  have l := offset_faithful hl
  have r := offset_faithful hh
  omega

theorem rank_zero_iff (lo hi : Int) : rank lo hi = 0 ↔ hi ≤ lo := by
  unfold rank
  omega

-- Continuing the body is the only path which requires this increment.
-- Advancing is representable in the *original* type; rank is a separate
-- mathematical natural and is never truncated to the source type.
theorem typed_step {floor cursor upper ceiling : Int} (lowerBound : floor ≤ cursor)
    (guard : cursor < upper) (upperBound : upper ≤ ceiling) :
    (floor ≤ cursor + 1 ∧ cursor + 1 ≤ ceiling) ∧
    offset floor (cursor + 1) = offset floor cursor + 1 ∧
    rank cursor upper = rank (cursor + 1) upper + 1 := by
  unfold offset rank
  omega

-- For every signed domain [-m, m-1] with m ≥ 1 the initial full-span
-- rank is 2*m-1: generally larger than a signed machine value.
theorem signed_full_span_rank (m : Nat) (positive : 0 < m) :
    rank (-(m : Int)) ((m : Int) - 1) = 2*m - 1 ∧
    (m : Int) - 1 < (rank (-(m : Int)) ((m : Int) - 1) : Int) := by
  unfold rank
  omega

end CheckedRangeLoopModel
#print axioms CheckedRangeLoopModel.start_snapshot
#print axioms CheckedRangeLoopModel.end_observes_left
#print axioms CheckedRangeLoopModel.endpoint_order_fixture
#print axioms CheckedRangeLoopModel.reversed_bypasses
#print axioms CheckedRangeLoopModel.ordered_requires_invariant
#print axioms CheckedRangeLoopModel.equal_checks_then_exits
#print axioms CheckedRangeLoopModel.ordered_nonempty_enters
#print axioms CheckedRangeLoopModel.enumerate_length
#print axioms CheckedRangeLoopModel.enumerate_membership
#print axioms CheckedRangeLoopModel.half_open_membership
#print axioms CheckedRangeLoopModel.half_open_length
#print axioms CheckedRangeLoopModel.reversed_or_equal_empty
#print axioms CheckedRangeLoopModel.excludes_upper_endpoint
#print axioms CheckedRangeLoopModel.includes_lower_when_nonempty
#print axioms CheckedRangeLoopModel.enumerate_strictly_increasing
#print axioms CheckedRangeLoopModel.half_open_ordered
#print axioms CheckedRangeLoopModel.checked_successor
#print axioms CheckedRangeLoopModel.counter_preserves_bounds
#print axioms CheckedRangeLoopModel.measure_progress
#print axioms CheckedRangeLoopModel.measure_positive
#print axioms CheckedRangeLoopModel.upper_boundary_singleton
#print axioms CheckedRangeLoopModel.max_u64_exit_no_increment
#print axioms CheckedRangeLoopModel.walk_trace_prefix
#print axioms CheckedRangeLoopModel.walk_trace_bound
#print axioms CheckedRangeLoopModel.completed_exact_trace
#print axioms CheckedRangeLoopModel.early_return_stops
#print axioms CheckedRangeLoopModel.returned_index_in_range
#print axioms CheckedRangeLoopModel.count_exact
#print axioms CheckedRangeLoopModel.find_when_inside
#print axioms CheckedRangeLoopModel.find_when_outside
#print axioms CheckedRangeLoopModel.invariant_preservation
#print axioms CheckedRangeLoopModel.frame_preserved
#print axioms CheckedRangeLoopModel.bound_cursor_lookup
#print axioms CheckedRangeLoopModel.unrelated_name_preserved
#print axioms CheckedRangeLoopModel.same_name_inner_endpoints
#print axioms CheckedRangeLoopModel.outer_binding_unchanged
#print axioms CheckedRangeLoopModel.offset_faithful
#print axioms CheckedRangeLoopModel.typed_entry
#print axioms CheckedRangeLoopModel.typed_trace_length
#print axioms CheckedRangeLoopModel.typed_trace_contains
#print axioms CheckedRangeLoopModel.rank_zero_iff
#print axioms CheckedRangeLoopModel.typed_step
#print axioms CheckedRangeLoopModel.signed_full_span_rank
