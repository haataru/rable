import Lean

/-! Independent list model of the byte-vector profile. Allocation responses
    are nondeterministic inputs, not assumptions of successful allocation. -/
namespace FirstVecProfile

structure VecState where
  bytes : List UInt8
  capacity : Nat

def Limit : Nat := 1048576

def WellFormed (v : VecState) : Prop :=
  v.bytes.length ≤ v.capacity ∧ v.capacity ≤ Limit

def reserve (v : VecState) (target : Nat) (accepted : Bool) : Bool × VecState :=
  if target ≤ v.capacity then (true,v)
  else if target ≤ Limit && accepted then (true,{ v with capacity := target })
  else (false,v)

theorem reserve_preserves_contents (v : VecState) (target : Nat) (accepted : Bool) :
    (reserve v target accepted).2.bytes = v.bytes := by
  unfold reserve
  split <;> simp
  split <;> rfl

theorem reserve_failure_frame (v : VecState) (target : Nat) (accepted : Bool)
    (h : (reserve v target accepted).1 = false) :
    (reserve v target accepted).2 = v := by
  unfold reserve at *
  by_cases small : target ≤ v.capacity
  · simp [small] at h
  · simp [small] at *
    split at h
    · contradiction
    · rename_i denied
      simp [denied]

theorem reserve_invariant (v : VecState) (target : Nat) (accepted : Bool)
    (hw : WellFormed v) : WellFormed (reserve v target accepted).2 := by
  unfold reserve
  split
  · exact hw
  · rename_i hsmall
    split
    · rename_i h
      simp at h
      unfold WellFormed at *
      simp
      omega
    · exact hw

def push (v : VecState) (b : UInt8) : Bool × VecState :=
  if v.bytes.length < v.capacity then
    (true,{ v with bytes := v.bytes ++ [b] })
  else (false,v)

theorem push_post (v : VecState) (b : UInt8) (hw : WellFormed v) :
    let (ok,v') := push v b
    WellFormed v' ∧
    (if ok then v'.bytes = v.bytes ++ [b] ∧ v'.capacity = v.capacity else v' = v) := by
  by_cases h : v.bytes.length < v.capacity
  · simp [push, h, WellFormed, hw.2]
    omega
  · simp [push, h, hw]

theorem push_old_index (v : VecState) (b : UInt8) (i : Nat)
    (h : i < v.bytes.length) : (push v b).2.bytes[i]? = v.bytes[i]? := by
  unfold push
  split
  · exact List.getElem?_append_left h
  · rfl

end FirstVecProfile
