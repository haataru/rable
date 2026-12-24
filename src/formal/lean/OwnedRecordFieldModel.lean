import Lean

/-! Independent typed field-path context model. An admissible context stores
    exactly its nonselected siblings. Values carry a nominal layout and
    its flattened width. No pointer, mutable borrow or compiler is modeled. -/
namespace OwnedRecordFieldModel

mutual
  inductive Layout where
    | scalar (kind : Nat)
    | record (nominal : Nat) (children : Layouts)
  inductive Layouts where
    | nil
    | cons (head : Layout) (tail : Layouts)
end

mutual
  def width : Layout → Nat
    | .scalar _ => 1
    | .record _ fields => widths fields
  def widths : Layouts → Nat
    | .nil => 0
    | .cons h t => width h + widths t
end

def append : Layouts → Layouts → Layouts
  | .nil, right => right
  | .cons h t, right => .cons h (append t right)

theorem widths_append (left right : Layouts) :
    widths (append left right) = widths left + widths right := by
  cases left with
  | nil => simp [append,widths]
  | cons h t => simp [append,widths,widths_append t right,Nat.add_assoc]

structure ValueOf (shape : Layout) where
  words : List Int
  exact : words.length = width shape

structure Frame where
  nominal : Nat
  before : Layouts
  after : Layouts
  beforeWords : List Int
  afterWords : List Int
  beforeExact : beforeWords.length = widths before
  afterExact : afterWords.length = widths after

def Frame.closeShape (f : Frame) (child : Layout) : Layout :=
  .record f.nominal (append f.before (.cons child f.after))

def close (f : Frame) {child : Layout} (v : ValueOf child) :
    ValueOf (f.closeShape child) :=
  ⟨f.beforeWords ++ v.words ++ f.afterWords, by
    simp [Frame.closeShape,width,widths,widths_append,f.beforeExact,f.afterExact,v.exact,Nat.add_assoc]⟩

-- The list of frames is ordered from the root to the selected child.
def rootShape : List Frame → Layout → Layout
  | [], s => s
  | f::fs, s => f.closeShape (rootShape fs s)

def plug {child : Layout} : (path : List Frame) → ValueOf child → ValueOf (rootShape path child)
  | [], v => v
  | f::fs, v => close f (plug fs v)

def beforePath : List Frame → List Int
  | [] => []
  | f::fs => f.beforeWords ++ beforePath fs

def suffix : List Frame → List Int
  | [] => []
  | f::fs => suffix fs ++ f.afterWords

theorem plug_words {s : Layout} (path : List Frame) (v : ValueOf s) :
    (plug path v).words = beforePath path ++ v.words ++ suffix path := by
  induction path with
  | nil => simp [plug,beforePath,suffix]
  | cons f fs ih => simp [plug,close,beforePath,suffix,ih,List.append_assoc]

theorem root_width_exact {s : Layout} (path : List Frame) (v : ValueOf s) :
    width (rootShape path s) = (beforePath path).length + width s + (suffix path).length := by
  have h := (plug path v).exact
  rw [plug_words] at h
  simp [v.exact] at h
  omega

def readFocus {s : Layout} (path : List Frame) (root : ValueOf (rootShape path s)) :
    List Int :=
  (root.words.drop (beforePath path).length).take (width s)

theorem read_after_update {s : Layout} (path : List Frame) (v : ValueOf s) :
    readFocus path (plug path v) = v.words := by
  simp [readFocus,plug_words,← v.exact,List.append_assoc]

theorem prefix_frame {s : Layout} (path : List Frame) (old new : ValueOf s) :
    (plug path old).words.take (beforePath path).length =
      (plug path new).words.take (beforePath path).length := by
  simp [plug_words,List.append_assoc]

theorem suffix_frame {s : Layout} (path : List Frame) (old new : ValueOf s) :
    (plug path old).words.drop ((beforePath path).length + width s) =
      (plug path new).words.drop ((beforePath path).length + width s) := by
  calc
    _ = suffix path := by simp [plug_words,← old.exact,List.drop_drop,List.append_assoc]
    _ = _ := by symm; simp [plug_words,← new.exact,List.drop_drop,List.append_assoc]

theorem field_bound {s : Layout} (path : List Frame) (v : ValueOf s) :
    (beforePath path).length + width s ≤ width (rootShape path s) := by
  rw [root_width_exact path v]
  omega

theorem update_length_preserved {s : Layout} (path : List Frame) (old new : ValueOf s) :
    (plug path old).words.length = (plug path new).words.length := by
  rw [(plug path old).exact,(plug path new).exact]

theorem update_budget_preserved {s : Layout} (path : List Frame) (old new : ValueOf s)
    (admitted : (plug path old).words.length ≤ 32) :
    (plug path new).words.length ≤ 32 := by
  rw [← update_length_preserved path old new]
  exact admitted

theorem old_snapshot {s : Layout} (path : List Frame) (old new : ValueOf s) :
    let before := plug path old
    let after := plug path new
    readFocus path before = old.words ∧ readFocus path after = new.words :=
  ⟨read_after_update path old,read_after_update path new⟩

-- Replacement of exactly one contiguous flattened range. The caller has
-- already validated the offset and child shape, so the new width is exact.
def splice (data : List Int) (offset count : Nat) (next : List Int) : List Int :=
  data.take offset ++ next ++ data.drop (offset+count)

theorem splice_at (before old after next : List Int) :
    splice (before ++ old ++ after) before.length old.length next =
      before ++ next ++ after := by
  simp [splice,List.append_assoc,List.drop_drop]

theorem flattened_update_equivalent {s : Layout} (path : List Frame) (old new : ValueOf s) :
    splice (plug path old).words (beforePath path).length (width s) new.words =
      (plug path new).words := by
  rw [plug_words,plug_words,← old.exact]
  exact splice_at (beforePath path) old.words (suffix path) new.words

-- Two disjoint selected ranges have an intervening (possibly empty) frame.
-- Equal replacement length for the left range ensures the right offset
-- does not move. The right replacement cannot change the earlier offset.
theorem disjoint_updates_commute
    (before left middle right after nextLeft nextRight : List Int)
    (leftWidth : nextLeft.length = left.length) :
    let data := before ++ left ++ middle ++ right ++ after
    let lo := before.length
    let hi := before.length + left.length + middle.length
    splice (splice data lo left.length nextLeft) hi right.length nextRight =
      splice (splice data hi right.length nextRight) lo left.length nextLeft := by
  let l1 := splice_at before left (middle ++ right ++ after) nextLeft
  let r1 := splice_at (before ++ left ++ middle) right after nextRight
  let l2 := splice_at before left (middle ++ nextRight ++ after) nextLeft
  let r2 := splice_at (before ++ nextLeft ++ middle) right after nextRight
  simp only [List.append_assoc,List.length_append,leftWidth,Nat.add_assoc] at l1 r1 l2 r2
  simp only [List.append_assoc,Nat.add_assoc]
  rw [l1,r1,r2,l2]

theorem nominal_identity (a b : Nat) (children : Layouts) (different : a ≠ b) :
    Layout.record a children ≠ Layout.record b children := by
  intro eq
  injection eq with names
  exact different names

theorem same_layout_replacement_only (shape : Layout) (old new : ValueOf shape) :
    old.words.length = new.words.length := by rw [old.exact,new.exact]

-- Constructor/update RHS is a state transformer on a disjoint abstract
-- owner. The new child is captured as a by-value result before plugging.
def evaluateThenUpdate {s : Layout} (path : List Frame) (ownerState : Int)
    (rhs : Int → ValueOf s × Int) : ValueOf (rootShape path s) × Int :=
  let (snapshot, newOwner) := rhs ownerState
  (plug path snapshot,newOwner)

theorem rhs_result_exact {s : Layout} (path : List Frame) (state : Int)
    (rhs : Int → ValueOf s × Int) :
    readFocus path (evaluateThenUpdate path state rhs).1 = (rhs state).1.words ∧
    (evaluateThenUpdate path state rhs).2 = (rhs state).2 := by
  simp [evaluateThenUpdate,read_after_update]

def scalar : Layout := .scalar 0
def cell (x : Int) : ValueOf scalar := ⟨[x],rfl⟩

def cursorFrame : Frame :=
  ⟨1,.nil,.cons scalar .nil,[],[10],rfl,rfl⟩

def stateFrame : Frame :=
  ⟨2,.cons scalar .nil,.nil,[7],[],rfl,rfl⟩

def cursorPath : List Frame := [stateFrame,cursorFrame]

theorem selected_nested_update_fixture :
    (plug cursorPath (cell 2)).words = [7,2,10] ∧
    (plug cursorPath (cell 3)).words = [7,3,10] := ⟨rfl,rfl⟩

theorem preserved_old_fixture :
    let before := plug cursorPath (cell 2)
    let after := plug cursorPath (cell 3)
    before.words[1]! = 2 ∧ after.words[1]! = 3 ∧ after.words[0]! = 7 ∧ after.words[2]! = 10 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem two_step_cursor_fixture :
    let first := plug cursorPath (cell 2)
    let second := plug cursorPath (cell 3)
    first.words[1]! = 2 ∧ second.words.sum = 20 := ⟨rfl,rfl⟩

theorem subrecord_replacement_fixture :
    let old := plug [cursorFrame] (cell 2)
    let new := plug [cursorFrame] (cell 5)
    let before := plug [stateFrame] old
    let after := plug [stateFrame] new
    before.words = [7,2,10] ∧ after.words = [7,5,10] ∧ after.words.sum = 22 := ⟨rfl,rfl,rfl⟩

theorem stale_old_refuted :
    readFocus cursorPath (plug cursorPath (cell 2)) ≠
      readFocus cursorPath (plug cursorPath (cell 3)) := by decide

theorem rhs_fixture :
    let outcome := evaluateThenUpdate cursorPath 5 (fun n => (cell n,n+4))
    readFocus cursorPath outcome.1 = [5] ∧ outcome.2 = 9 := ⟨rfl,rfl⟩

def increments : Nat → Int
  | 0 => 0
  | n+1 => increments n + 1

theorem increments_value (n : Nat) : increments n = (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [increments,ih,Int.ofNat_succ]

theorem loop_frame_fixture (n : Nat) :
    (plug cursorPath (cell (increments n))).words = [7,(n : Int),10] := by
  rw [increments_value]
  rfl

#print axioms widths_append
#print axioms plug_words
#print axioms root_width_exact
#print axioms read_after_update
#print axioms prefix_frame
#print axioms suffix_frame
#print axioms field_bound
#print axioms update_length_preserved
#print axioms update_budget_preserved
#print axioms old_snapshot
#print axioms splice_at
#print axioms flattened_update_equivalent
#print axioms disjoint_updates_commute
#print axioms nominal_identity
#print axioms same_layout_replacement_only
#print axioms rhs_result_exact
#print axioms selected_nested_update_fixture
#print axioms preserved_old_fixture
#print axioms two_step_cursor_fixture
#print axioms subrecord_replacement_fixture
#print axioms stale_old_refuted
#print axioms rhs_fixture
#print axioms increments_value
#print axioms loop_frame_fixture

end OwnedRecordFieldModel
