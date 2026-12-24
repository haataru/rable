import Lean

/-! Independent structured loop-control semantics. Targets and loan scopes
are abstract; the theorems do not verify the Rust CFG lowerer or borrow checker. -/
namespace StructuredLoopControlModel

inductive LoopKind where
  | whileLoop | rangeLoop
  deriving DecidableEq, Repr

structure LoopTarget where
  kind : LoopKind
  header : Nat
  step : Nat
  exit : Nat
  deriving DecidableEq, Repr

inductive Jump where
  | breakLoop | continueLoop
  deriving DecidableEq, Repr

def target (stack : List LoopTarget) (jump : Jump) : Option Nat :=
  match stack with
  | [] => none
  | loop::_ => some <| match jump with
    | .breakLoop => loop.exit
    | .continueLoop => if loop.kind=.rangeLoop then loop.step else loop.header

theorem outside_loop_reject (jump : Jump) : target [] jump=none := rfl

theorem nearest_break (inner : LoopTarget) (outer : List LoopTarget) :
    target (inner::outer) .breakLoop=some inner.exit := rfl

theorem nearest_range_continue (inner : LoopTarget) (outer : List LoopTarget)
    (h : inner.kind=.rangeLoop) :
    target (inner::outer) .continueLoop=some inner.step := by simp [target,h]

theorem nearest_while_continue (inner : LoopTarget) (outer : List LoopTarget)
    (h : inner.kind=.whileLoop) :
    target (inner::outer) .continueLoop=some inner.header := by simp [target,h]

theorem outer_target_restored (inner outer : LoopTarget) (rest : List LoopTarget) :
    target (inner::outer::rest).tail .breakLoop=some outer.exit := rfl

theorem no_target_escape (inner outer : LoopTarget) (rest : List LoopTarget) :
    target (inner::outer::rest) .breakLoop=some inner.exit ∧
    target (inner::outer::rest).tail .breakLoop=some outer.exit := ⟨rfl,rfl⟩

-- Scopes carry abstract lexical loans; leaving a loop body drops its new
-- loans and retains all previously acquired enclosing loans.
def leaveScope {Loan : Type} (retained : Nat) (active : List Loan) : List Loan :=
  active.take retained

theorem leave_body_scope {Loan : Type} (outer inner : List Loan) :
    leaveScope outer.length (outer++inner)=outer := by simp [leaveScope,List.take_left]

theorem leave_nested_scope {Loan : Type} (outer body nested : List Loan) :
    leaveScope (outer++body).length (outer++body++nested)=outer++body := by
  simpa [List.append_assoc] using leave_body_scope (outer++body) nested

theorem leave_nested_then_outer {Loan : Type} (outer body nested : List Loan) :
    leaveScope outer.length (leaveScope (outer++body).length (outer++body++nested))=outer := by
  rw [leave_nested_scope,leave_body_scope]

theorem enclosing_loan_retained {Loan : Type} (outer inner : List Loan)
    {loan : Loan} (h : loan ∈ outer) :
    loan ∈ leaveScope outer.length (outer++inner) := by simpa [leave_body_scope] using h

inductive Flow (S R : Type) where
  | fallthrough (state : S)
  | continuing (state : S)
  | breaking (state : S)
  | returning (value : R)

-- Sequential body statements after a control transfer are not evaluated.
def sequence {S R : Type} (first : Flow S R) (rest : S → Flow S R) : Flow S R :=
  match first with
  | .fallthrough s => rest s
  | .continuing s => .continuing s
  | .breaking s => .breaking s
  | .returning r => .returning r

theorem continue_skips_suffix {S R : Type} (s : S) (rest : S → Flow S R) :
    sequence (.continuing s) rest=.continuing s := rfl

theorem break_skips_suffix {S R : Type} (s : S) (rest : S → Flow S R) :
    sequence (.breaking s) rest=.breaking s := rfl

theorem return_skips_suffix {S R : Type} (r : R) (rest : S → Flow S R) :
    sequence (.returning r) rest=.returning r := rfl

theorem fallthrough_uses_updated_state {S R : Type} (s : S) (rest : S → Flow S R) :
    sequence (.fallthrough s) rest=rest s := rfl

inductive RangeResult (S R : Type) where
  | finished (cursor : Nat) (state : S)
  | broken (cursor : Nat) (state : S)
  | returned (cursor : Nat) (value : R)

-- Count successor operations, not just body entries. Fallthrough and
-- continue share the exact same one-step transition; break/return skip it.
def rangeRun {S R : Type} (body : Nat → S → Flow S R) :
    Nat → Nat → S → Nat × RangeResult S R
  | 0,i,s => (0,.finished i s)
  | n+1,i,s =>
    match body i s with
    | .fallthrough next | .continuing next =>
      let (steps,result) := rangeRun body n (i+1) next
      (steps+1,result)
    | .breaking next => (0,.broken i next)
    | .returning value => (0,.returned i value)

theorem range_continue_once {S R : Type} (body : Nat → S → Flow S R)
    (n i : Nat) (s next : S) (h : body i s=.continuing next) :
    rangeRun body (n+1) i s =
      ((rangeRun body n (i+1) next).1+1,(rangeRun body n (i+1) next).2) := by
  simp [rangeRun,h]

theorem range_fallthrough_once {S R : Type} (body : Nat → S → Flow S R)
    (n i : Nat) (s next : S) (h : body i s=.fallthrough next) :
    rangeRun body (n+1) i s =
      ((rangeRun body n (i+1) next).1+1,(rangeRun body n (i+1) next).2) := by simp [rangeRun,h]

theorem range_break_actual_state {S R : Type} (body : Nat → S → Flow S R)
    (n i : Nat) (s next : S) (h : body i s=.breaking next) :
    rangeRun body (n+1) i s=(0,.broken i next) := by simp [rangeRun,h]

theorem range_return_no_increment {S R : Type} (body : Nat → S → Flow S R)
    (n i : Nat) (s : S) (value : R) (h : body i s=.returning value) :
    rangeRun body (n+1) i s=(0,.returned i value) := by simp [rangeRun,h]

theorem range_step_safe (i upper : Nat) (h : i<upper)
    (cap : upper ≤ 18446744073709551615) :
    i+1≤18446744073709551615 ∧ upper-(i+1)<upper-i := by omega

theorem range_successor_count {S R : Type} (body : Nat → S → Flow S R)
    (n i : Nat) (s : S) : (rangeRun body n i s).1≤n := by
  induction n generalizing i s with
  | zero => simp [rangeRun]
  | succ n ih =>
    cases h : body i s with
    | fallthrough next =>
      have hb := ih (i+1) next
      simp [rangeRun,h,hb]
    | continuing next =>
      have hb := ih (i+1) next
      simp [rangeRun,h,hb]
    | breaking next => simp [rangeRun,h]
    | returning value => simp [rangeRun,h]

def cursor {S R : Type} : RangeResult S R → Nat
  | .finished i _ | .broken i _ | .returned i _ => i

theorem cursor_is_exact_successor_count {S R : Type} (body : Nat → S → Flow S R)
    (n i : Nat) (s : S) :
    cursor (rangeRun body n i s).2=i+(rangeRun body n i s).1 := by
  induction n generalizing i s with
  | zero => simp [rangeRun,cursor]
  | succ n ih =>
    cases h : body i s with
    | fallthrough next =>
      simp [rangeRun,h,ih]
      omega
    | continuing next =>
      simp [rangeRun,h,ih]
      omega
    | breaking next => simp [rangeRun,h,cursor]
    | returning value => simp [rangeRun,h,cursor]

theorem completed_has_all_successors {S R : Type} (body : Nat → S → Flow S R)
    {n i s j final} (h : (rangeRun body n i s).2=.finished j final) :
    (rangeRun body n i s).1=n ∧ j=i+n := by
  induction n generalizing i s with
  | zero =>
    simp [rangeRun] at h
    obtain ⟨hj,_⟩ := h
    simp [rangeRun,← hj]
  | succ n ih =>
    cases hs : body i s with
    | fallthrough next =>
      have hnext : (rangeRun body n (i+1) next).2=.finished j final := by simpa [rangeRun,hs] using h
      obtain ⟨hc,hj⟩ := ih hnext
      simp [rangeRun,hs,hc]
      omega
    | continuing next =>
      have hnext : (rangeRun body n (i+1) next).2=.finished j final := by simpa [rangeRun,hs] using h
      obtain ⟨hc,hj⟩ := ih hnext
      simp [rangeRun,hs,hc]
      omega
    | breaking next => simp [rangeRun,hs] at h
    | returning value => simp [rangeRun,hs] at h

theorem break_preserves_guard_true {S R : Type} (body : Nat → S → Flow S R)
    {n i s j final} (h : (rangeRun body n i s).2=.broken j final) :
    i ≤ j ∧ j < i+n := by
  induction n generalizing i s with
  | zero => simp [rangeRun] at h
  | succ n ih =>
    cases hs : body i s with
    | fallthrough next =>
      have hnext : (rangeRun body n (i+1) next).2=.broken j final := by simpa [rangeRun,hs] using h
      have hb := ih hnext
      omega
    | continuing next =>
      have hnext : (rangeRun body n (i+1) next).2=.broken j final := by simpa [rangeRun,hs] using h
      have hb := ih hnext
      omega
    | breaking next =>
      simp [rangeRun,hs] at h
      omega
    | returning value => simp [rangeRun,hs] at h

-- A loop's invariant is only required on the ordered header and on
-- continuing backedges. Break establishes an explicit postcondition in the
-- actual state, without requiring the invariant or false guard.
def rangeGood {S R : Type} (upper : Nat) (inv : Nat → S → Prop)
    (breakPost : Nat → S → Prop) (returnPost : R → Prop) : RangeResult S R → Prop
  | .finished i s => i=upper ∧ inv i s
  | .broken i s => i<upper ∧ breakPost i s
  | .returned i v => i<upper ∧ returnPost v

theorem range_correct {S R : Type} (body : Nat → S → Flow S R)
    (upper : Nat) (inv : Nat → S → Prop) (bp : Nat → S → Prop) (rp : R → Prop)
    (back : ∀ i s s', i<upper → inv i s →
      (body i s=.fallthrough s' ∨ body i s=.continuing s') → inv (i+1) s')
    (brk : ∀ i s s', i<upper → inv i s → body i s=.breaking s' → bp i s')
    (ret : ∀ i s v, i<upper → inv i s → body i s=.returning v → rp v)
    (n i : Nat) (s : S) (he : i+n=upper) (hi : inv i s) :
    rangeGood upper inv bp rp (rangeRun body n i s).2 := by
  induction n generalizing i s with
  | zero => simp [rangeRun,rangeGood,hi] at *; exact he
  | succ n ih =>
    have hb : i<upper := by omega
    cases hs : body i s with
    | fallthrough next =>
      simpa [rangeRun,hs] using ih (i+1) next (by omega) (back i s next hb hi (Or.inl hs))
    | continuing next =>
      simpa [rangeRun,hs] using ih (i+1) next (by omega) (back i s next hb hi (Or.inr hs))
    | breaking next => simp [rangeRun,hs,rangeGood,hb,brk i s next hb hi hs]
    | returning value => simp [rangeRun,hs,rangeGood,hb,ret i s value hb hi hs]

inductive WhileResult (S R : Type) where
  | guardExit (state : S)
  | broken (state : S)
  | returned (value : R)
  | exhausted (state : S)

def whileRun {S R : Type} (guard : S → Bool) (body : S → Flow S R) :
    Nat → S → WhileResult S R
  | 0,s => if guard s then .exhausted s else .guardExit s
  | n+1,s =>
    if guard s then
      match body s with
      | .fallthrough next | .continuing next => whileRun guard body n next
      | .breaking next => .broken next
      | .returning value => .returned value
    else .guardExit s

theorem while_continue_header {S R : Type} (guard : S → Bool) (body : S → Flow S R)
    (n : Nat) (s next : S) (hg : guard s=true) (h : body s=.continuing next) :
    whileRun guard body (n+1) s = whileRun guard body n next := by simp [whileRun,hg,h]

theorem while_fallthrough_header {S R : Type} (guard : S → Bool) (body : S → Flow S R)
    (n : Nat) (s next : S) (hg : guard s=true) (h : body s=.fallthrough next) :
    whileRun guard body (n+1) s = whileRun guard body n next := by simp [whileRun,hg,h]

theorem while_break_actual_state {S R : Type} (guard : S → Bool) (body : S → Flow S R)
    (n : Nat) (s next : S) (hg : guard s=true) (h : body s=.breaking next) :
    whileRun guard body (n+1) s=.broken next := by simp [whileRun,hg,h]

theorem while_return_direct {S R : Type} (guard : S → Bool) (body : S → Flow S R)
    (n : Nat) (s : S) (v : R) (hg : guard s=true) (h : body s=.returning v) :
    whileRun guard body (n+1) s=.returned v := by simp [whileRun,hg,h]

theorem while_false_guard_exits {S R : Type} (guard : S → Bool) (body : S → Flow S R)
    (n : Nat) (s : S) (h : guard s=false) :
    whileRun guard body n s=.guardExit s := by cases n <;> simp [whileRun,h]

-- Concrete break with initial invariant s=0 and guard s<10; the updated
-- state 1 has a true guard and false invariant. This is a legitimate exit.
theorem break_not_false_guard_or_invariant :
    let guard := fun s : Nat => decide (s<10)
    let inv := fun s : Nat => s=0
    let body : Nat → Flow Nat Unit := fun s => .breaking (s+1)
    whileRun guard body 1 0=.broken 1 ∧ guard 1=true ∧ ¬inv 1 := by simp [whileRun]

def whileGood {S R : Type} (normal breakPost : S → Prop) (returnPost : R → Prop) :
    WhileResult S R → Prop
  | .guardExit s => normal s
  | .broken s => breakPost s
  | .returned v => returnPost v
  | .exhausted _ => False

theorem while_decreasing_correct {S R : Type} (guard : S → Bool) (body : S → Flow S R)
    (inv normal bp : S → Prop) (rp : R → Prop) (measure : S → Nat)
    (exit : ∀ s, inv s → guard s=false → normal s)
    (back : ∀ s s', inv s → guard s=true →
      (body s=.fallthrough s' ∨ body s=.continuing s') → inv s' ∧ measure s'<measure s)
    (brk : ∀ s s', inv s → guard s=true → body s=.breaking s' → bp s')
    (ret : ∀ s v, inv s → guard s=true → body s=.returning v → rp v)
    (fuel : Nat) (s : S) (hi : inv s) (hm : measure s<fuel) :
    whileGood normal bp rp (whileRun guard body fuel s) := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    cases hg : guard s with
    | false => simp [whileRun,hg,whileGood,exit s hi hg]
    | true =>
      cases hs : body s with
      | fallthrough next =>
        have hb := back s next hi hg (Or.inl hs)
        simpa [whileRun,hg,hs] using ih next hb.1 (by omega)
      | continuing next =>
        have hb := back s next hi hg (Or.inr hs)
        simpa [whileRun,hg,hs] using ih next hb.1 (by omega)
      | breaking next => simp [whileRun,hg,hs,whileGood,brk s next hi hg hs]
      | returning v => simp [whileRun,hg,hs,whileGood,ret s v hi hg hs]

-- On completion of an inner loop, its local break is consumed and the outer
-- body resumes. A function return propagates through all enclosing loops.
def resumeInner {S R : Type} : RangeResult S R → Flow S R
  | .finished _ s | .broken _ s => .fallthrough s
  | .returned _ v => .returning v

theorem nested_break_consumed {S R : Type} (i : Nat) (s : S) :
    resumeInner (R := R) (.broken i s)=.fallthrough s := rfl

theorem nested_return_propagated {S R : Type} (i : Nat) (r : R) :
    resumeInner (S := S) (.returned i r)=.returning r := rfl

theorem nested_break_resumes_outer_body {S R : Type} (i : Nat) (s : S)
    (rest : S → Flow S R) :
    sequence (resumeInner (.broken i s)) rest=rest s := rfl

theorem nested_return_skips_outer_suffix {S R : Type} (i : Nat) (r : R)
    (rest : S → Flow S R) :
    sequence (resumeInner (.returned i r)) rest=.returning r := rfl

end StructuredLoopControlModel
#print axioms StructuredLoopControlModel.outside_loop_reject
#print axioms StructuredLoopControlModel.nearest_break
#print axioms StructuredLoopControlModel.nearest_range_continue
#print axioms StructuredLoopControlModel.nearest_while_continue
#print axioms StructuredLoopControlModel.outer_target_restored
#print axioms StructuredLoopControlModel.no_target_escape
#print axioms StructuredLoopControlModel.leave_body_scope
#print axioms StructuredLoopControlModel.leave_nested_scope
#print axioms StructuredLoopControlModel.leave_nested_then_outer
#print axioms StructuredLoopControlModel.enclosing_loan_retained
#print axioms StructuredLoopControlModel.continue_skips_suffix
#print axioms StructuredLoopControlModel.break_skips_suffix
#print axioms StructuredLoopControlModel.return_skips_suffix
#print axioms StructuredLoopControlModel.fallthrough_uses_updated_state
#print axioms StructuredLoopControlModel.range_continue_once
#print axioms StructuredLoopControlModel.range_fallthrough_once
#print axioms StructuredLoopControlModel.range_break_actual_state
#print axioms StructuredLoopControlModel.range_return_no_increment
#print axioms StructuredLoopControlModel.range_step_safe
#print axioms StructuredLoopControlModel.range_successor_count
#print axioms StructuredLoopControlModel.cursor_is_exact_successor_count
#print axioms StructuredLoopControlModel.completed_has_all_successors
#print axioms StructuredLoopControlModel.break_preserves_guard_true
#print axioms StructuredLoopControlModel.range_correct
#print axioms StructuredLoopControlModel.while_continue_header
#print axioms StructuredLoopControlModel.while_fallthrough_header
#print axioms StructuredLoopControlModel.while_break_actual_state
#print axioms StructuredLoopControlModel.while_return_direct
#print axioms StructuredLoopControlModel.while_false_guard_exits
#print axioms StructuredLoopControlModel.break_not_false_guard_or_invariant
#print axioms StructuredLoopControlModel.while_decreasing_correct
#print axioms StructuredLoopControlModel.nested_break_consumed
#print axioms StructuredLoopControlModel.nested_return_propagated
#print axioms StructuredLoopControlModel.nested_break_resumes_outer_body
#print axioms StructuredLoopControlModel.nested_return_skips_outer_suffix
