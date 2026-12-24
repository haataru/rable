import Lean

/-! Independent pure finite-sequence law for proposed exclusive subslice
    writeback. All coordinates are mathematical cell offsets. No ownership
    checker, native pointer, compiler implementation or host operation is
    modeled. Captured geometry and valid exclusive capability are premises. -/
namespace ExclusiveSubsliceFrame

def Cells (α : Type) (n : Nat) := Fin n → α

def slice {α : Type} {n : Nat} (xs : Cells α n) (start count : Nat)
    (bound : start + count ≤ n) : Cells α count :=
  fun i => xs ⟨start+i.val, by have := i.isLt; omega⟩

def splice {α : Type} {n : Nat} (xs : Cells α n) (start count : Nat)
    (_bound : start + count ≤ n) (patch : Cells α count) : Cells α n :=
  fun i =>
    if h : start ≤ i.val ∧ i.val < start+count
    then patch ⟨i.val-start, by omega⟩
    else xs i

theorem splice_inside {α : Type} {n : Nat} (xs : Cells α n)
    (start count : Nat) (bound : start+count ≤ n) (patch : Cells α count)
    (i : Fin count) :
    splice xs start count bound patch
      ⟨start+i.val, by have := i.isLt; omega⟩ = patch i := by
  have inside : start ≤ start+i.val ∧ start+i.val < start+count := by
    have := i.isLt
    omega
  simp [splice,inside]
  apply congrArg patch
  apply Fin.ext
  change start+i.val-start = i.val
  omega

theorem splice_at {α : Type} {n : Nat} (xs : Cells α n)
    (start count : Nat) (bound : start+count ≤ n) (patch : Cells α count)
    (i : Fin n) (inside : start ≤ i.val ∧ i.val < start+count) :
    splice xs start count bound patch i = patch ⟨i.val-start,by omega⟩ := by
  simp [splice,inside]

theorem splice_frame {α : Type} {n : Nat} (xs : Cells α n)
    (start count : Nat) (bound : start+count ≤ n) (patch : Cells α count)
    (i : Fin n) (outside : i.val < start ∨ start+count ≤ i.val) :
    splice xs start count bound patch i = xs i := by
  have h : ¬ (start ≤ i.val ∧ i.val < start+count) := by omega
  simp [splice,h]

theorem splice_empty {α : Type} {n : Nat} (xs : Cells α n)
    (start : Nat) (bound : start+0 ≤ n) (patch : Cells α 0) :
    splice xs start 0 bound patch = xs := by
  funext i
  exact splice_frame xs start 0 bound patch i (by omega)

theorem slice_splice {α : Type} {n : Nat} (xs : Cells α n)
    (start count : Nat) (bound : start+count ≤ n) (patch : Cells α count) :
    slice (splice xs start count bound patch) start count bound = patch := by
  funext i
  exact splice_inside xs start count bound patch i

/-- Updating the relative child in the parent and then writing back the
    parent is exactly the same data transformation as splicing the child
    into the original backing at the composed absolute offset. In
    particular, the parent length cannot become the child length. -/
theorem nested_splice {α : Type} {n : Nat} (xs : Cells α n)
    (p plen c clen : Nat) (parentBound : p+plen ≤ n)
    (childBound : c+clen ≤ plen) (patch : Cells α clen) :
    splice xs p plen parentBound
      (splice (slice xs p plen parentBound) c clen childBound patch) =
    splice xs (p+c) clen (by omega) patch := by
  funext i
  by_cases parentInside : p ≤ i.val ∧ i.val < p+plen
  · rw [splice_at xs p plen parentBound _ i parentInside]
    let rel : Fin plen := ⟨i.val-p,by omega⟩
    change splice (slice xs p plen parentBound) c clen childBound patch rel =
      splice xs (p+c) clen _ patch i
    by_cases childInside : c ≤ rel.val ∧ rel.val < c+clen
    · have absoluteInside : p+c ≤ i.val ∧ i.val < p+c+clen := by
        dsimp [rel] at childInside
        omega
      rw [splice_at _ c clen childBound patch rel childInside,
          splice_at xs (p+c) clen _ patch i absoluteInside]
      apply congrArg patch
      apply Fin.ext
      change i.val-p-c = i.val-(p+c)
      omega
    · have childOutside : rel.val < c ∨ c+clen ≤ rel.val := by omega
      have absoluteOutside : i.val < p+c ∨ p+c+clen ≤ i.val := by
        dsimp [rel] at childOutside
        omega
      rw [splice_frame _ c clen childBound patch rel childOutside,
          splice_frame xs (p+c) clen _ patch i absoluteOutside]
      unfold slice
      apply congrArg xs
      apply Fin.ext
      change p+(i.val-p) = i.val
      omega
  · have po : i.val < p ∨ p+plen ≤ i.val := by omega
    have co : i.val < p+c ∨ p+c+clen ≤ i.val := by omega
    rw [splice_frame xs p plen parentBound _ i po,
        splice_frame xs (p+c) clen _ patch i co]

/-- View the updated backing through the original parent, not the child. -/
theorem parent_projection_after_child {α : Type} {n : Nat} (xs : Cells α n)
    (p plen c clen : Nat) (parentBound : p+plen ≤ n)
    (childBound : c+clen ≤ plen) (patch : Cells α clen) :
    slice (splice xs (p+c) clen (by omega) patch) p plen parentBound =
    splice (slice xs p plen parentBound) c clen childBound patch := by
  rw [← nested_splice xs p plen c clen parentBound childBound patch]
  exact slice_splice xs p plen parentBound _

theorem parent_outside_child_unchanged {α : Type} {n : Nat} (xs : Cells α n)
    (p plen c clen : Nat) (parentBound : p+plen ≤ n)
    (childBound : c+clen ≤ plen) (patch : Cells α clen)
    (i : Fin plen) (outside : i.val < c ∨ c+clen ≤ i.val) :
    slice (splice xs (p+c) clen (by omega) patch) p plen parentBound i =
      slice xs p plen parentBound i := by
  rw [parent_projection_after_child xs p plen c clen parentBound childBound patch]
  exact splice_frame (slice xs p plen parentBound) c clen childBound patch i outside

theorem child_post_observed_at_relative_parent_index {α : Type} {n : Nat}
    (xs : Cells α n) (p plen c clen : Nat) (parentBound : p+plen ≤ n)
    (childBound : c+clen ≤ plen) (patch : Cells α clen) (i : Fin clen) :
    slice (splice xs (p+c) clen (by omega) patch) p plen parentBound
      ⟨c+i.val,by have := i.isLt; omega⟩ = patch i := by
  rw [parent_projection_after_child xs p plen c clen parentBound childBound patch]
  exact splice_inside (slice xs p plen parentBound) c clen childBound patch i

#print axioms splice_inside
#print axioms splice_at
#print axioms splice_frame
#print axioms splice_empty
#print axioms slice_splice
#print axioms nested_splice
#print axioms parent_projection_after_child
#print axioms parent_outside_child_unchanged
#print axioms child_post_observed_at_relative_parent_index

end ExclusiveSubsliceFrame
