import Utf8OwnerModel

/-! Independent finite-state model of checked append between distinct owners.
Logical lengths and capacities are Nat. The explicit limit bounds the
addition before publication; allocationGranted is an abstract normal
allocation outcome, not a theorem about a host allocator. Each finite owner
slot describes exactly one live mathematical owner, with no pointer or
physical allocation model.
-/
namespace OwnedAppendModel
open Utf8OwnerModel

def needed (dst src : Owner) : Nat := dst.contents.length + src.contents.length

-- Byte owners require initialized storage, Text owners additionally require
-- the complete UTF-8 grammar (proved equivalent to the scanner).
def wellOwner (o : Owner) : Prop :=
  validStorage o = true ∧ (o.phase = .text → valid o.contents = true)

instance (o : Owner) : Decidable (wellOwner o) := by
  unfold wellOwner
  infer_instance

def eligible {n : Nat} (s : Store n) (dst src : Fin n) (limit : Nat) : Prop :=
  dst ≠ src ∧ (s dst).id ≠ (s src).id ∧
    (s dst).phase = (s src).phase ∧ wellOwner (s dst) ∧ wellOwner (s src) ∧
    (s dst).capacity ≤ limit ∧ (s src).capacity ≤ limit ∧
    needed (s dst) (s src) ≤ limit

instance {n : Nat} (s : Store n) (dst src : Fin n) (limit : Nat) :
    Decidable (eligible s dst src limit) := by
  unfold eligible
  infer_instance

def canReserve (dst src : Owner) (allocationGranted : Bool) : Prop :=
  needed dst src ≤ dst.capacity ∨ allocationGranted = true

instance (dst src : Owner) (allocationGranted : Bool) :
    Decidable (canReserve dst src allocationGranted) := by
  unfold canReserve
  infer_instance

def appended (dst src : Owner) : Owner :=
  {dst with capacity := max dst.capacity (needed dst src), contents := dst.contents ++ src.contents}

def replace {n : Nat} (s : Store n) (dst : Fin n) (o : Owner) : Store n :=
  fun i => if i = dst then o else s i

theorem replace_selected {n : Nat} (s : Store n) (dst : Fin n) (o : Owner) :
    replace s dst o dst = o := by simp [replace]

theorem replace_peer {n : Nat} (s : Store n) (dst peer : Fin n)
    (o : Owner) (distinct : peer ≠ dst) :
    replace s dst o peer = s peer := by simp [replace, distinct]

inductive Result (n : Nat) where
  | accepted (state : Store n)
  | refused (state : Store n)

def Result.state {n : Nat} : Result n → Store n
  | .accepted s | .refused s => s

def append {n : Nat} (s : Store n) (dst src : Fin n) (limit : Nat)
    (allocationGranted : Bool) : Result n :=
  if eligible s dst src limit ∧ canReserve (s dst) (s src) allocationGranted then
    .accepted (replace s dst (appended (s dst) (s src)))
  else .refused s

theorem success_exact {n : Nat} (s out : Store n) (dst src : Fin n) (limit : Nat)
    (grant : Bool) (h : append s dst src limit grant = .accepted out) :
    eligible s dst src limit ∧ canReserve (s dst) (s src) grant ∧
    out = replace s dst (appended (s dst) (s src)) := by
  unfold append at h
  split at h
  · rename_i guard
    exact ⟨guard.1, guard.2, (Result.accepted.inj h).symm⟩
  · contradiction

theorem accepts_eligible {n : Nat} (s : Store n) (dst src : Fin n) (limit : Nat)
    (grant : Bool) (ok : eligible s dst src limit)
    (reserve : canReserve (s dst) (s src) grant) :
    append s dst src limit grant = .accepted (replace s dst (appended (s dst) (s src))) := by
  simp [append, ok, reserve]

theorem denied_preserves_state {n : Nat} (s out : Store n) (dst src : Fin n)
    (limit : Nat) (grant : Bool) (h : append s dst src limit grant = .refused out) :
    out = s := by
  unfold append at h
  split at h
  · contradiction
  · exact (Result.refused.inj h).symm

theorem same_slot_refused {n : Nat} (s : Store n) (dst : Fin n)
    (limit : Nat) (grant : Bool) :
    append s dst dst limit grant = .refused s := by
  simp [append, eligible]

theorem same_identity_refused {n : Nat} (s : Store n) (dst src : Fin n)
    (limit : Nat) (grant : Bool) (alias : (s dst).id = (s src).id) :
    append s dst src limit grant = .refused s := by
  simp [append, eligible, alias]

theorem phase_mismatch_refused {n : Nat} (s : Store n) (dst src : Fin n)
    (limit : Nat) (grant : Bool) (mismatch : (s dst).phase ≠ (s src).phase) :
    append s dst src limit grant = .refused s := by
  simp [append, eligible, mismatch]

theorem checked_length_limit_refused {n : Nat} (s : Store n) (dst src : Fin n)
    (limit : Nat) (grant : Bool) (tooLong : limit < needed (s dst) (s src)) :
    append s dst src limit grant = .refused s := by
  have exceeds : ¬ needed (s dst) (s src) ≤ limit := by omega
  simp [append, eligible, exceeds]

theorem denied_growth_preserves {n : Nat} (s : Store n) (dst src : Fin n)
    (limit : Nat) (needsGrowth : (s dst).capacity < needed (s dst) (s src)) :
    append s dst src limit false = .refused s := by
  have noSpare : ¬ needed (s dst) (s src) ≤ (s dst).capacity := by omega
  simp [append, canReserve, noSpare]

theorem peer_frame {n : Nat} (s : Store n) (dst src peer : Fin n)
    (limit : Nat) (grant : Bool) (distinct : peer ≠ dst) :
    (append s dst src limit grant).state peer = s peer := by
  unfold append
  split <;> simp [Result.state, replace, distinct]

theorem source_frame {n : Nat} (s : Store n) (dst src : Fin n)
    (limit : Nat) (grant : Bool) (distinct : dst ≠ src) :
    (append s dst src limit grant).state src = s src :=
  peer_frame s dst src src limit grant (Ne.symm distinct)

theorem success_concat_frame {n : Nat} (s out : Store n) (dst src : Fin n)
    (limit : Nat) (grant : Bool) (h : append s dst src limit grant = .accepted out) :
    (out dst).contents = (s dst).contents ++ (s src).contents ∧
    (out dst).id = (s dst).id ∧ (out dst).phase = (s dst).phase ∧
    out src = s src := by
  obtain ⟨ok, _, exactOut⟩ := success_exact s out dst src limit grant h
  rw [exactOut, replace_selected, replace_peer s dst src _ (Ne.symm ok.1)]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem success_length_capacity {n : Nat} (s out : Store n) (dst src : Fin n)
    (limit : Nat) (grant : Bool) (h : append s dst src limit grant = .accepted out) :
    (out dst).contents.length = needed (s dst) (s src) ∧
    (out dst).contents.length ≤ (out dst).capacity ∧
    (s dst).capacity ≤ (out dst).capacity ∧
    (out dst).capacity ≤ limit := by
  obtain ⟨ok, _, exactOut⟩ := success_exact s out dst src limit grant h
  obtain ⟨_, _, _, _, _, oldCap, _, newLen⟩ := ok
  rw [exactOut, replace_selected]
  simp only [appended, List.length_append]
  exact ⟨rfl, Nat.le_max_right _ _, Nat.le_max_left _ _, Nat.max_le.mpr ⟨oldCap,newLen⟩⟩

theorem text_success_valid {n : Nat} (s out : Store n) (dst src : Fin n)
    (limit : Nat) (grant : Bool) (text : (s dst).phase = .text)
    (h : append s dst src limit grant = .accepted out) :
    (out dst).phase = .text ∧ Grammar (out dst).contents := by
  obtain ⟨ok, _, exactOut⟩ := success_exact s out dst src limit grant h
  obtain ⟨_, _, phaseEq, dstWell, srcWell, _, _, _⟩ := ok
  have dstValid := dstWell.2 text
  have srcValid := srcWell.2 (phaseEq.symm.trans text)
  rw [exactOut, replace_selected]
  exact ⟨text, grammar_append (scanner_sound _ dstValid) (scanner_sound _ srcValid)⟩

theorem capacity_exact {n : Nat} (s out : Store n) (dst src : Fin n)
    (limit : Nat) (grant : Bool) (h : append s dst src limit grant = .accepted out) :
    (out dst).capacity = max (s dst).capacity (needed (s dst) (s src)) := by
  rw [(success_exact s out dst src limit grant h).2.2, replace_selected]
  rfl

theorem success_storage_valid {n : Nat} (s out : Store n) (dst src : Fin n)
    (limit : Nat) (grant : Bool) (h : append s dst src limit grant = .accepted out) :
    validStorage (out dst) = true := by
  obtain ⟨ok, _, exactOut⟩ := success_exact s out dst src limit grant h
  obtain ⟨_, _, _, dstWell, srcWell, _, _, _⟩ := ok
  have dstStorage := dstWell.1
  have srcStorage := srcWell.1
  simp [validStorage, allBytes] at dstStorage srcStorage
  have fitsOutput : fits (out dst) = true := by
    simpa [fits] using (success_length_capacity s out dst src limit grant h).2.1
  simp [validStorage, fitsOutput, allBytes]
  rw [exactOut, replace_selected]
  simp [appended, List.all_append, dstStorage.2, srcStorage.2]
  intro x mem
  rcases mem with hd | hs
  · exact dstStorage.2 x hd
  · exact srcStorage.2 x hs

theorem empty_source_no_growth (dst src : Owner)
    (empty : src.contents = []) (fitsDst : fits dst = true) :
    appended dst src = dst := by
  have le : dst.contents.length ≤ dst.capacity := by
    simpa [fits] using fitsDst
  cases dst
  simp [appended, needed, empty, Nat.max_eq_left le]

theorem empty_source_identity {n : Nat} (s : Store n) (dst src : Fin n)
    (limit : Nat) (grant : Bool) (ok : eligible s dst src limit)
    (empty : (s src).contents = []) :
    append s dst src limit grant = .accepted s := by
  have dstWell := ok.2.2.2.1
  have storage := dstWell.1
  simp [validStorage] at storage
  have logicalFits : (s dst).contents.length ≤ (s dst).capacity := by
    simpa [fits] using storage.1
  have reserve : canReserve (s dst) (s src) grant := by
    simp [canReserve, needed, empty, logicalFits]
  rw [accepts_eligible s dst src limit grant ok reserve,
      empty_source_no_growth (s dst) (s src) empty storage.1]
  congr 1
  funext i
  by_cases h : i = dst
  · subst i
    exact replace_selected s dst (s dst)
  · exact replace_peer s dst i (s dst) h

end OwnedAppendModel

#print axioms OwnedAppendModel.replace_selected
#print axioms OwnedAppendModel.replace_peer
#print axioms OwnedAppendModel.success_exact
#print axioms OwnedAppendModel.accepts_eligible
#print axioms OwnedAppendModel.denied_preserves_state
#print axioms OwnedAppendModel.same_slot_refused
#print axioms OwnedAppendModel.same_identity_refused
#print axioms OwnedAppendModel.phase_mismatch_refused
#print axioms OwnedAppendModel.checked_length_limit_refused
#print axioms OwnedAppendModel.denied_growth_preserves
#print axioms OwnedAppendModel.peer_frame
#print axioms OwnedAppendModel.source_frame
#print axioms OwnedAppendModel.success_concat_frame
#print axioms OwnedAppendModel.success_length_capacity
#print axioms OwnedAppendModel.text_success_valid
#print axioms OwnedAppendModel.empty_source_no_growth
#print axioms OwnedAppendModel.empty_source_identity
#print axioms OwnedAppendModel.capacity_exact
#print axioms OwnedAppendModel.success_storage_valid
