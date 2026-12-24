import Lean

/-! Independent finite-array field layout and queue-index model. A "word"
    denotes a mathematical scalar slot, not a byte address or host pointer.
    Prefix and suffix are disjoint enclosing-record fields. -/
namespace OwnedRecordArrayModel

def Fixed (n : Nat) := Fin n → Int

structure Extent where
  before : Nat
  len : Nat
  after : Nat
  nonempty : 1 ≤ before + len + after
  capped : before + len + after ≤ 32

def Extent.words (e : Extent) : Nat := e.before + e.len + e.after

theorem relative_bound (e : Extent) (i : Nat) (inside : i < e.len) :
    e.before + i < e.words := by
  unfold Extent.words
  omega

def physical (e : Extent) (i : Fin e.len) : Fin e.words :=
  ⟨e.before+i.val,relative_bound e i.val i.isLt⟩

theorem physical_injective (e : Extent) (i j : Fin e.len)
    (same : physical e i = physical e j) : i = j := by
  apply Fin.ext
  have eq := congrArg Fin.val same
  change e.before+i.val = e.before+j.val at eq
  omega

theorem physical_word_cap (e : Extent) (i : Fin e.len) :
    (physical e i).val < 32 := by
  have bound := (physical e i).isLt
  have cap := e.capped
  unfold Extent.words at bound
  omega

theorem field_end_bound (e : Extent) :
    e.before+e.len ≤ e.words ∧ e.words ≤ 32 := by
  unfold Extent.words
  exact ⟨by omega,e.capped⟩

theorem zero_has_no_index (e : Extent) (empty : e.len = 0) : ¬ Nonempty (Fin e.len) := by
  rintro ⟨i⟩
  have bound := i.isLt
  omega

theorem no_zero_word_record (e : Extent) : e.words ≠ 0 := by
  have positive := e.nonempty
  unfold Extent.words
  omega

def view (e : Extent) (owner : Fixed e.words) : Fixed e.len :=
  fun i => owner (physical e i)

def set {n : Nat} (a : Fixed n) (i : Fin n) (v : Int) : Fixed n :=
  fun j => if j=i then v else a j

def write (e : Extent) (owner : Fixed e.words) (i : Fin e.len) (v : Int) : Fixed e.words :=
  set owner (physical e i) v

theorem write_selected (e : Extent) (owner : Fixed e.words) (i : Fin e.len) (v : Int) :
    view e (write e owner i v) i = v := by
  simp [view,write,set]

theorem write_other_cell (e : Extent) (owner : Fixed e.words) (i j : Fin e.len)
    (v : Int) (different : j ≠ i) :
    view e (write e owner i v) j = view e owner j := by
  have neq : physical e j ≠ physical e i := fun h => different (physical_injective e j i h)
  simp [view,write,set,neq]

theorem write_outer_frame (e : Extent) (owner : Fixed e.words) (i : Fin e.len)
    (v : Int) (slot : Fin e.words) (outside : slot.val < e.before ∨ e.before+e.len ≤ slot.val) :
    write e owner i v slot = owner slot := by
  have neq : slot ≠ physical e i := by
    intro eq
    have same := congrArg Fin.val eq
    change slot.val = e.before+i.val at same
    have bound := i.isLt
    omega
  simp [write,set,neq]

theorem old_snapshot (e : Extent) (owner : Fixed e.words) (i : Fin e.len) (v : Int) :
    let before := view e owner
    let current := view e (write e owner i v)
    before i = owner (physical e i) ∧ current i = v := ⟨rfl,write_selected e owner i v⟩

-- Flatten independent prefix, array cells and suffix into one finite owner.
def flatten (e : Extent) (preWords : Fixed e.before) (cells : Fixed e.len)
    (suffix : Fixed e.after) : Fixed e.words := fun p =>
  if hpre : p.val < e.before then preWords ⟨p.val,hpre⟩
  else if hin : p.val < e.before+e.len then cells ⟨p.val-e.before,by omega⟩
  else suffix ⟨p.val-e.before-e.len,by
    have bounded := p.isLt
    unfold Extent.words at bounded
    omega⟩

theorem flattened_array_projection (e : Extent) (pre : Fixed e.before) (a : Fixed e.len)
    (post : Fixed e.after) : view e (flatten e pre a post) = a := by
  funext i
  have before : ¬ e.before+i.val < e.before := by omega
  have inside : e.before+i.val < e.before+e.len := by
    have bound := i.isLt
    omega
  simp [view,flatten,physical,before,inside]
  congr 1
  apply Fin.ext
  change e.before+i.val-e.before = i.val
  omega

theorem flatten_update_equivalent (e : Extent) (pre : Fixed e.before) (a : Fixed e.len)
    (post : Fixed e.after) (i : Fin e.len) (v : Int) :
    flatten e pre (set a i v) post = write e (flatten e pre a post) i v := by
  funext p
  by_cases hp : p.val < e.before
  · have neq : p ≠ physical e i := by
      intro eq
      have same := congrArg Fin.val eq
      change p.val = e.before+i.val at same
      omega
    simp [flatten,hp,write,set,neq]
  · by_cases hi : p.val < e.before+e.len
    · have eq : (⟨p.val-e.before,by omega⟩ : Fin e.len) = i ↔ p = physical e i := by
        constructor
        · intro rel
          apply Fin.ext
          have same := congrArg Fin.val rel
          change p.val-e.before = i.val at same
          change p.val = e.before+i.val
          omega
        · intro abs
          apply Fin.ext
          have same := congrArg Fin.val abs
          change p.val = e.before+i.val at same
          change p.val-e.before = i.val
          omega
      simp [flatten,hp,hi,write,set,eq]
    · have neq : p ≠ physical e i := by
        intro eq
        have same := congrArg Fin.val eq
        change p.val = e.before+i.val at same
        have bound := i.isLt
        omega
      simp [flatten,hp,hi,write,set,neq]

theorem empty_array_projection (e : Extent) (a b : Fixed e.len)
    (empty : e.len=0) (pre : Fixed e.before) (post : Fixed e.after) :
    flatten e pre a post = flatten e pre b post := by
  have equal : a=b := by
    funext i
    have bound := i.isLt
    omega
  rw [equal]

theorem relative_not_parent_fixture :
    let e : Extent := ⟨1,2,1,by decide,by decide⟩
    e.before+2 < e.words ∧ ¬ 2 < e.len := by decide

-- Source evaluation snapshots the RHS before running the effectful index
-- computation. The explicit state is abstract, not a memory alias.
def evalAssign (state : Int) (rhs : Int → Int × Int) (index : Int → Nat × Int) :
    Int × Nat × Int :=
  let (value,afterRhs) := rhs state
  let (i,afterIndex) := index afterRhs
  (value,i,afterIndex)

theorem assignment_value_snapshot (state : Int) (rhs : Int → Int × Int)
    (index : Int → Nat × Int) :
    (evalAssign state rhs index).1 = (rhs state).1 := rfl

theorem assignment_index_sees_rhs (state : Int) (rhs : Int → Int × Int)
    (index : Int → Nat × Int) :
    (evalAssign state rhs index).2 = index (rhs state).2 := rfl

theorem rhs_index_order_fixture :
    evalAssign 2 (fun n => (n,9)) (fun n => (if n=9 then 1 else 0,n+1))
      = (2,1,10) := by decide

-- A bounded queue uses one wrap at the end of its fixed capacity; both
-- head and logical offsets are in the half-open interval [0,capacity).
def slot (cap head offset : Nat) : Nat :=
  if head+offset < cap then head+offset else head+offset-cap

theorem slot_bound (cap head i : Nat) (h : head<cap) (k : i<cap) :
    slot cap head i < cap := by
  unfold slot
  split <;> omega

theorem slot_injective (cap head i j : Nat)
    (hi : i<cap) (hj : j<cap) (same : slot cap head i = slot cap head j) :
    i=j := by
  unfold slot at same
  split at same <;> split at same <;> omega

theorem enqueue_preserves_live_slots (cap head len live : Nat)
    (space : len<cap) (active : live<len) :
    slot cap head live ≠ slot cap head len := by
  intro eq
  have bound : live<cap := by omega
  have same := slot_injective cap head live len bound space eq
  omega

def advance (cap head : Nat) : Nat := slot cap head 1

theorem advance_bound (cap head : Nat) (h : head<cap) : advance cap head<cap := by
  unfold advance slot
  split <;> omega

theorem dequeue_head (cap head : Nat) (h : head<cap) :
    slot cap head 0 = head := by simp [slot,h]

theorem dequeue_shifts_order (cap head i : Nat) (h : head<cap) (inside : i+1<cap) :
    slot cap (advance cap head) i = slot cap head (i+1) := by
  unfold advance slot
  split <;> split <;> split <;> omega

theorem wrap_fixture :
    slot 4 3 0 = 3 ∧ slot 4 3 1 = 0 ∧ slot 4 3 2 = 1 ∧ advance 4 3=0 := by decide

def slotIndex {cap : Nat} (head i : Fin cap) : Fin cap :=
  ⟨slot cap head.val i.val,slot_bound cap head.val i.val head.isLt i.isLt⟩

def queued {cap : Nat} (a : Fixed cap) (head i : Fin cap) : Int :=
  a (slotIndex head i)

def pushAt {cap : Nat} (a : Fixed cap) (head tail : Fin cap) (value : Int) : Fixed cap :=
  set a (slotIndex head tail) value

theorem push_tail_value {cap : Nat} (a : Fixed cap) (head tail : Fin cap) (v : Int) :
    queued (pushAt a head tail v) head tail = v := by
  simp [queued,pushAt,set]

theorem push_preserves_live_value {cap : Nat} (a : Fixed cap) (head tail live : Fin cap)
    (value : Int) (active : live.val<tail.val) :
    queued (pushAt a head tail value) head live = queued a head live := by
  have neq : slotIndex head live ≠ slotIndex head tail := by
    intro eq
    have same := congrArg Fin.val eq
    change slot cap head.val live.val = slot cap head.val tail.val at same
    exact enqueue_preserves_live_slots cap head.val tail.val live.val tail.isLt active same
  simp [queued,pushAt,set,neq]

def nextHead {cap : Nat} (head : Fin cap) : Fin cap :=
  ⟨advance cap head.val,advance_bound cap head.val head.isLt⟩

theorem dequeue_preserves_ordered_value {cap : Nat} (a : Fixed cap) (head i : Fin cap)
    (inside : i.val+1<cap) :
    queued a (nextHead head) i = queued a head ⟨i.val+1,inside⟩ := by
  unfold queued
  congr 1
  apply Fin.ext
  exact dequeue_shifts_order cap head.val i.val head.isLt inside

def tryPush {cap : Nat} (a : Fixed cap) (head : Fin cap) (len : Nat) (value : Int) :
    Option (Fixed cap) :=
  if h : len<cap then some (pushAt a head ⟨len,h⟩ value) else none

theorem full_push_rejected {cap : Nat} (a : Fixed cap) (head : Fin cap) (len : Nat)
    (full : cap≤len) (value : Int) : tryPush a head len value = none := by
  simp [tryPush,Nat.not_lt_of_ge full]

def peek {cap : Nat} (a : Fixed cap) (head : Fin cap) (len : Nat) : Option Int :=
  if len=0 then none else some (a head)

theorem empty_peek_rejected {cap : Nat} (a : Fixed cap) (head : Fin cap) :
    peek a head 0 = none := rfl

theorem queue_fifo_fixture :
    let a : Fixed 4 := fun _ => 0
    let q := pushAt (pushAt (pushAt (pushAt a 3 0 11) 3 1 22) 3 2 33) 3 3 44
    queued q 3 0 = 11 ∧ queued q 3 1 = 22 ∧ queued q 3 2 = 33 ∧ queued q 3 3 = 44 ∧
      queued q 3 0 + queued q 3 1 + queued q 3 2 + queued q 3 3 = 110 := by decide

def fieldFixture : Extent := ⟨1,2,1,by decide,by decide⟩

def ownerFixture : Fixed fieldFixture.words := fun p =>
  match p.val with | 0 => 10 | 1 => 20 | 2 => 30 | _ => 40

theorem field_update_fixture :
    let after := write fieldFixture ownerFixture ⟨1,by decide⟩ 9
    after ⟨0,by decide⟩ + after ⟨1,by decide⟩ +
      after ⟨2,by decide⟩ + after ⟨3,by decide⟩ = 79 := by decide

#print axioms relative_bound
#print axioms physical_injective
#print axioms physical_word_cap
#print axioms field_end_bound
#print axioms zero_has_no_index
#print axioms no_zero_word_record
#print axioms write_selected
#print axioms write_other_cell
#print axioms write_outer_frame
#print axioms old_snapshot
#print axioms flattened_array_projection
#print axioms flatten_update_equivalent
#print axioms empty_array_projection
#print axioms relative_not_parent_fixture
#print axioms assignment_value_snapshot
#print axioms assignment_index_sees_rhs
#print axioms rhs_index_order_fixture
#print axioms slot_bound
#print axioms slot_injective
#print axioms enqueue_preserves_live_slots
#print axioms advance_bound
#print axioms dequeue_head
#print axioms dequeue_shifts_order
#print axioms wrap_fixture
#print axioms push_tail_value
#print axioms push_preserves_live_value
#print axioms dequeue_preserves_ordered_value
#print axioms full_push_rejected
#print axioms empty_peek_rejected
#print axioms queue_fifo_fixture
#print axioms field_update_fixture

end OwnedRecordArrayModel
