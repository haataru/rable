import Lean

/-! Independent finite slot-placement theorem for dynamic associative tables.
    No fixed capacity, native memory or allocator assumptions. A placement
    trace supplies vacant indices chosen by a collision strategy. The Rust
    reference separately implements cyclic first-free and tests that order.
    This theorem proves exact arbitrary predicate counts for accepted traces;
    it is not a refinement proof of Rust or native code. -/
namespace DynamicMapRehash

def hits {α : Type} (p : α -> Bool) : List (Option α) -> Nat
  | [] => 0
  | none :: xs => hits p xs
  | some x :: xs => (if p x then 1 else 0) + hits p xs

def listHits {α : Type} (p : α -> Bool) : List α -> Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + listHits p xs

def entries {α : Type} : List (Option α) -> List α
  | [] => []
  | none :: xs => entries xs
  | some x :: xs => x :: entries xs

theorem hits_entries {α : Type} (p : α -> Bool) (slots : List (Option α)) :
    hits p slots = listHits p (entries slots) := by
  induction slots with
  | nil => rfl
  | cons head tail ih => cases head <;> simp [hits, entries, listHits, ih]

def vacantAt {α : Type} : List (Option α) -> Nat -> Bool
  | [], _ => false
  | none :: _, 0 => true
  | some _ :: _, 0 => false
  | _ :: xs, n+1 => vacantAt xs n

def placeAt {α : Type} (entry : α) : Nat -> List (Option α) -> Option (List (Option α))
  | _, [] => none
  | 0, none :: xs => some (some entry :: xs)
  | 0, some _ :: _ => none
  | i+1, x :: xs => (placeAt entry i xs).map (fun tail => x :: tail)

theorem room_has_vacancy {α : Type} (slots : List (Option α))
    (room : hits (fun _ => true) slots < slots.length) :
    Exists (fun i => vacantAt slots i = true) := by
  induction slots with
  | nil => simp [hits] at room
  | cons head tail ih =>
    cases head with
    | none => exact ⟨0,rfl⟩
    | some x =>
      have tailRoom : hits (fun _ => true) tail < tail.length := by
        simp [hits] at room
        omega
      obtain ⟨i,valid⟩ := ih tailRoom
      exact ⟨i+1,by simpa [vacantAt] using valid⟩

theorem placeAt_available {α : Type} (entry : α) (slots : List (Option α)) (i : Nat)
    (valid : vacantAt slots i = true) : Exists (fun out => placeAt entry i slots = some out) := by
  induction slots generalizing i with
  | nil => simp [vacantAt] at valid
  | cons head tail ih =>
    cases i with
    | zero =>
      cases head with
      | none => exact ⟨some entry :: tail,rfl⟩
      | some x => simp [vacantAt] at valid
    | succ i =>
      have validTail : vacantAt tail i = true := by simpa [vacantAt] using valid
      obtain ⟨out,ok⟩ := ih i validTail
      exact ⟨head :: out,by simp [placeAt,ok]⟩

theorem placeAt_length {α : Type} (entry : α) (slots out : List (Option α)) (i : Nat)
    (ok : placeAt entry i slots = some out) : out.length = slots.length := by
  induction slots generalizing i out with
  | nil => simp [placeAt] at ok
  | cons head tail ih =>
    cases i with
    | zero => cases head <;> simp [placeAt] at ok <;> subst out <;> simp
    | succ i =>
      cases placed : placeAt entry i tail with
      | none => simp [placeAt,placed] at ok
      | some next =>
        simp [placeAt,placed] at ok
        subst out
        simp [ih next i placed]

theorem placeAt_hits {α : Type} (p : α -> Bool) (entry : α)
    (slots out : List (Option α)) (i : Nat) (ok : placeAt entry i slots = some out) :
    hits p out = hits p slots + (if p entry then 1 else 0) := by
  induction slots generalizing i out with
  | nil => simp [placeAt] at ok
  | cons head tail ih =>
    cases i with
    | zero =>
      cases head with
      | none =>
        simp [placeAt] at ok
        subst out
        simp [hits,Nat.add_comm]
      | some x => simp [placeAt] at ok
    | succ i =>
      cases placed : placeAt entry i tail with
      | none => simp [placeAt,placed] at ok
      | some next =>
        simp [placeAt,placed] at ok
        subst out
        have count := ih next i placed
        cases head <;> simp [hits,count,Nat.add_assoc]

def replay {α : Type} : List (Nat × α) -> List (Option α) -> Option (List (Option α))
  | [], slots => some slots
  | (i,x) :: rest, slots => (placeAt x i slots).bind (replay rest)

def traceHits {α : Type} (p : α -> Bool) (trace : List (Nat × α)) : Nat :=
  listHits p (trace.map Prod.snd)

theorem replay_length {α : Type} (trace : List (Nat × α)) (slots out : List (Option α))
    (ok : replay trace slots = some out) : out.length = slots.length := by
  induction trace generalizing slots out with
  | nil => simp [replay] at ok; subst out; rfl
  | cons x rest ih =>
    obtain ⟨i,e⟩ := x
    cases placed : placeAt e i slots with
    | none => simp [replay,placed] at ok
    | some next =>
      have recOk : replay rest next = some out := by simpa [replay,placed] using ok
      exact (ih next out recOk).trans (placeAt_length e slots next i placed)

theorem replay_hits {α : Type} (p : α -> Bool) (trace : List (Nat × α))
    (slots out : List (Option α)) (ok : replay trace slots = some out) :
    hits p out = hits p slots + traceHits p trace := by
  induction trace generalizing slots out with
  | nil => simp [replay] at ok; subst out; simp [traceHits,listHits]
  | cons x rest ih =>
    obtain ⟨i,e⟩ := x
    cases placed : placeAt e i slots with
    | none => simp [replay,placed] at ok
    | some next =>
      have recOk : replay rest next = some out := by simpa [replay,placed] using ok
      have a := ih next out recOk
      have b := placeAt_hits p e slots next i placed
      rw [a,b]
      simp [traceHits,listHits,Nat.add_assoc]

theorem vacant_hits_zero {α : Type} (p : α -> Bool) (cap : Nat) :
    hits p (List.replicate cap (none : Option α)) = 0 := by
  induction cap with
  | zero => rfl
  | succ cap ih => simpa [List.replicate_succ,hits] using ih

def rebuild {α : Type} (target : Nat) (trace : List (Nat × α)) : Option (List (Option α)) :=
  replay trace (List.replicate target none)

theorem rebuild_capacity {α : Type} (target : Nat) (trace : List (Nat × α))
    (out : List (Option α)) (ok : rebuild target trace = some out) : out.length = target := by
  simpa [rebuild] using replay_length trace (List.replicate target none) out ok

theorem rebuild_exact_predicate_count {α : Type} (p : α -> Bool) (target : Nat)
    (trace : List (Nat × α)) (old out : List (Option α))
    (exactSource : trace.map Prod.snd = entries old) (ok : rebuild target trace = some out) :
    hits p out = hits p old := by
  have h := replay_hits p trace (List.replicate target none) out ok
  rw [vacant_hits_zero, Nat.zero_add, traceHits, exactSource, ← hits_entries] at h
  exact h

theorem rebuild_preserves_key_uniqueness {α : Type} (isKey : α -> Bool) (target : Nat)
    (trace : List (Nat × α)) (old out : List (Option α))
    (exactSource : trace.map Prod.snd = entries old) (ok : rebuild target trace = some out)
    (unique : hits isKey old <= 1) : hits isKey out <= 1 := by
  rw [rebuild_exact_predicate_count isKey target trace old out exactSource ok]
  exact unique

inductive Growth where
  | available
  | denied

def commit {α : Type} [DecidableEq α] (old : List (Option α)) (target : Nat)
    (answer : Growth) (trace : List (Nat × α)) : List (Option α) :=
  if target <= old.length then old
  else match answer with
    | .denied => old
    | .available =>
        if trace.map Prod.snd = entries old then (rebuild target trace).getD old
        else old

theorem commit_denied_frame {α : Type} [DecidableEq α] (old : List (Option α))
    (target : Nat) (trace : List (Nat × α)) : commit old target .denied trace = old := by
  by_cases small : target <= old.length <;> simp [commit,small]

theorem commit_noop_frame {α : Type} [DecidableEq α] (old : List (Option α))
    (target : Nat) (answer : Growth) (trace : List (Nat × α)) (small : target <= old.length) :
    commit old target answer trace = old := by simp [commit,small]

theorem commit_invalid_trace_frame {α : Type} [DecidableEq α] (old : List (Option α))
    (target : Nat) (trace : List (Nat × α)) (bad : Not (trace.map Prod.snd = entries old)) :
    commit old target .available trace = old := by
  by_cases small : target <= old.length <;> simp [commit,small,bad]

theorem commit_failed_placement_frame {α : Type} [DecidableEq α] (old : List (Option α))
    (target : Nat) (trace : List (Nat × α)) (failed : rebuild target trace = none) :
    commit old target .available trace = old := by
  by_cases small : target <= old.length
  · simp [commit,small]
  · by_cases matching : trace.map Prod.snd = entries old <;> simp [commit,small,matching,failed]

theorem commit_success {α : Type} [DecidableEq α] (p : α -> Bool) (old out : List (Option α))
    (target : Nat) (trace : List (Nat × α)) (strict : old.length < target)
    (exactSource : trace.map Prod.snd = entries old) (ok : rebuild target trace = some out) :
    commit old target .available trace = out ∧ out.length = target ∧ hits p out = hits p old := by
  exact ⟨by simp [commit,Nat.not_le.mpr strict,exactSource,ok],
    rebuild_capacity target trace out ok,
    rebuild_exact_predicate_count p target trace old out exactSource ok⟩

end DynamicMapRehash

#print axioms DynamicMapRehash.hits_entries
#print axioms DynamicMapRehash.room_has_vacancy
#print axioms DynamicMapRehash.placeAt_available
#print axioms DynamicMapRehash.placeAt_length
#print axioms DynamicMapRehash.placeAt_hits
#print axioms DynamicMapRehash.replay_length
#print axioms DynamicMapRehash.replay_hits
#print axioms DynamicMapRehash.vacant_hits_zero
#print axioms DynamicMapRehash.rebuild_capacity
#print axioms DynamicMapRehash.rebuild_exact_predicate_count
#print axioms DynamicMapRehash.rebuild_preserves_key_uniqueness
#print axioms DynamicMapRehash.commit_denied_frame
#print axioms DynamicMapRehash.commit_noop_frame
#print axioms DynamicMapRehash.commit_invalid_trace_frame
#print axioms DynamicMapRehash.commit_failed_placement_frame
#print axioms DynamicMapRehash.commit_success
