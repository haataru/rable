import Lean

/-! Independent finite word layout and owned slot transition model.
A word denotes one mathematical scalar coordinate, not a byte address or
native pointer. The model proves bounded whole-cell operations rather than
the correctness of the Rust compiler, a heap, or a kernel allocator. -/
namespace OwnedRecordTableModel

def WordArray (n : Nat) := Fin n → Int
def Cells (length stride : Nat) := Fin length → WordArray stride

structure Layout where
  prefixWords : Nat
  length : Nat
  stride : Nat
  suffixWords : Nat
  positiveStride : 0 < stride
  positiveRoot : 0 < prefixWords + length * stride + suffixWords
  cap : prefixWords + length * stride + suffixWords ≤ 32

def Layout.words (l : Layout) := l.prefixWords + l.length * l.stride + l.suffixWords

def base (l : Layout) (i : Nat) : Nat := l.prefixWords + i * l.stride

theorem cell_relative_offset (l : Layout) (i j : Nat) (hj : j < l.stride) :
    i * l.stride + j < (i+1) * l.stride := by
  rw [Nat.add_mul]
  simp
  omega

theorem cell_end_within_table (l : Layout) (i : Fin l.length) :
    base l (i.val+1) ≤ l.prefixWords + l.length*l.stride := by
  unfold base
  have hm := Nat.mul_le_mul_right l.stride (Nat.succ_le_of_lt i.isLt)
  exact Nat.add_le_add_left hm _

theorem physical_bound (l : Layout) (i : Fin l.length) (j : Fin l.stride) :
    base l i.val + j.val < l.words := by
  have h := cell_relative_offset l i.val j.val j.isLt
  have hend := cell_end_within_table l i
  simp only [base, Layout.words] at *
  omega

def physical (l : Layout) (i : Fin l.length) (j : Fin l.stride) : Fin l.words :=
  ⟨base l i.val+j.val, physical_bound l i j⟩

theorem physical_cap (l : Layout) (i : Fin l.length) (j : Fin l.stride) :
    (physical l i j).val < 32 :=
  Nat.lt_of_lt_of_le (physical_bound l i j) l.cap

theorem cell_end_before_next (l : Layout) (i k : Fin l.length)
    (j : Fin l.stride) (h : i.val < k.val) :
    (physical l i j).val < base l k.val := by
  have hc := cell_relative_offset l i.val j.val j.isLt
  have hm := Nat.mul_le_mul_right l.stride (Nat.succ_le_of_lt h)
  change (i.val+1)*l.stride ≤ k.val*l.stride at hm
  simp only [physical,base] at *
  omega

theorem physical_cell_injective (l : Layout) (i k : Fin l.length)
    (j m : Fin l.stride) (h : physical l i j = physical l k m) :
    i = k ∧ j = m := by
  have hv := congrArg Fin.val h
  by_cases eq : i = k
  · subst k
    exact ⟨rfl, Fin.ext (by simp only [physical,base] at hv; omega)⟩
  · have hi : i.val ≠ k.val := fun e => eq (Fin.ext e)
    have hc : i.val < k.val ∨ k.val < i.val := by omega
    rcases hc with hlt | hgt
    · have hlt' := cell_end_before_next l i k j hlt
      change base l i.val+j.val = base l k.val+m.val at hv
      change base l i.val+j.val < base l k.val at hlt'
      omega
    · have hgt' := cell_end_before_next l k i m hgt
      change base l i.val+j.val = base l k.val+m.val at hv
      change base l k.val+m.val < base l i.val at hgt'
      omega

theorem zero_length_has_no_cell (l : Layout) (h : l.length = 0) :
    ¬ Nonempty (Fin l.length) := by
  rintro ⟨i⟩
  have hb := i.isLt
  omega

theorem zero_array_keeps_outer_words (l : Layout) (h : l.length = 0) :
    l.words = l.prefixWords + l.suffixWords := by simp [Layout.words,h]

theorem root_not_empty (l : Layout) : 0 < l.words := l.positiveRoot

def view (l : Layout) (owner : WordArray l.words) : Cells l.length l.stride :=
  fun i j => owner (physical l i j)

def put (l : Layout) (owner : WordArray l.words) (i : Fin l.length)
    (replacement : WordArray l.stride) : WordArray l.words := fun p =>
  if h : base l i.val ≤ p.val ∧ p.val < base l i.val + l.stride then
    replacement ⟨p.val-base l i.val, by omega⟩
  else owner p

theorem selected_cell (l : Layout) (owner : WordArray l.words)
    (i : Fin l.length) (replacement : WordArray l.stride) :
    view l (put l owner i replacement) i = replacement := by
  funext j
  have h : base l i.val ≤ (physical l i j).val ∧
      (physical l i j).val < base l i.val+l.stride := by
    change base l i.val ≤ base l i.val+j.val ∧ base l i.val+j.val < base l i.val+l.stride
    have hj := j.isLt
    omega
  unfold view put
  rw [dif_pos h]
  congr 1
  apply Fin.ext
  change base l i.val+j.val-base l i.val = j.val
  omega

theorem other_cell (l : Layout) (owner : WordArray l.words) (i k : Fin l.length)
    (replacement : WordArray l.stride) (h : k ≠ i) :
    view l (put l owner i replacement) k = view l owner k := by
  funext j
  have hne : ¬ (base l i.val ≤ (physical l k j).val ∧
      (physical l k j).val < base l i.val+l.stride) := by
    intro hh
    have hk : k.val < i.val ∨ i.val < k.val := by
      have neq : k.val ≠ i.val := fun e => h (Fin.ext e)
      omega
    rcases hk with hlt | hgt
    · have hb := cell_end_before_next l k i j hlt
      omega
    · have hm := Nat.mul_le_mul_right l.stride (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_mul] at hm
      simp only [physical,base] at hh
      omega
  simp [view,put,hne]

theorem unchanged_outside_cell (l : Layout) (owner : WordArray l.words)
    (i : Fin l.length) (replacement : WordArray l.stride) (p : Fin l.words)
    (h : p.val < base l i.val ∨ base l i.val+l.stride ≤ p.val) :
    put l owner i replacement p = owner p := by
  have hn : ¬ (base l i.val ≤ p.val ∧ p.val < base l i.val+l.stride) := by omega
  simp [put,hn]

theorem enclosing_fields_unchanged (l : Layout) (owner : WordArray l.words)
    (i : Fin l.length) (replacement : WordArray l.stride) (p : Fin l.words)
    (h : p.val < l.prefixWords ∨ l.prefixWords+l.length*l.stride ≤ p.val) :
    put l owner i replacement p = owner p := by
  apply unchanged_outside_cell
  have e := cell_end_within_table l i
  simp only [base,Nat.add_mul,Nat.one_mul] at *
  omega

theorem snapshot_old_cell (l : Layout) (owner : WordArray l.words)
    (i : Fin l.length) (replacement : WordArray l.stride) :
    let old := view l owner i
    let current := view l (put l owner i replacement) i
    old = view l owner i ∧ current = replacement := ⟨rfl,selected_cell l owner i replacement⟩

theorem copy_cell_before_update (l : Layout) (owner : WordArray l.words)
    (i k : Fin l.length) :
    view l (put l owner i (view l owner k)) i = view l owner k :=
  selected_cell l owner i (view l owner k)

theorem disjoint_updates_commute (l : Layout) (owner : WordArray l.words)
    (i k : Fin l.length) (a b : WordArray l.stride) (h : i ≠ k) :
    put l (put l owner i a) k b = put l (put l owner k b) i a := by
  funext p
  have disjoint :
    ¬ ((base l i.val ≤ p.val ∧ p.val < base l i.val+l.stride) ∧
       (base l k.val ≤ p.val ∧ p.val < base l k.val+l.stride)) := by
    intro ⟨hi,hk⟩
    have order : i.val < k.val ∨ k.val < i.val := by
      have ne : i.val ≠ k.val := fun e => h (Fin.ext e)
      omega
    rcases order with hlt | hgt
    · have hm := Nat.mul_le_mul_right l.stride (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at hm
      simp only [base] at *
      omega
    · have hm := Nat.mul_le_mul_right l.stride (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_mul] at hm
      simp only [base] at *
      omega
  by_cases hi : base l i.val ≤ p.val ∧ p.val < base l i.val+l.stride
  · have hk : ¬ (base l k.val ≤ p.val ∧ p.val < base l k.val+l.stride) :=
      fun hk => disjoint ⟨hi,hk⟩
    simp [put,hi,hk]
  · by_cases hk : base l k.val ≤ p.val ∧ p.val < base l k.val+l.stride <;>
      simp [put,hi,hk]

-- Flatten a logical table into its enclosing word array. Prefix and suffix
-- remain separate fields; Euclidean division recovers the element and word.
def flatten (l : Layout) (pre : WordArray l.prefixWords)
    (cells : Cells l.length l.stride) (post : WordArray l.suffixWords) : WordArray l.words :=
  fun p =>
    if hpre : p.val < l.prefixWords then pre ⟨p.val,hpre⟩
    else if hin : p.val < l.prefixWords+l.length*l.stride then
      let relative := p.val-l.prefixWords
      cells ⟨relative/l.stride, by
        apply (Nat.div_lt_iff_lt_mul l.positiveStride).mpr
        change p.val-l.prefixWords < l.length*l.stride
        omega⟩ ⟨relative % l.stride, Nat.mod_lt _ l.positiveStride⟩
    else post ⟨p.val-l.prefixWords-l.length*l.stride,by
      have hp := p.isLt
      unfold Layout.words at hp
      omega⟩

theorem flatten_projection (l : Layout) (pre : WordArray l.prefixWords)
    (cells : Cells l.length l.stride) (post : WordArray l.suffixWords) :
    view l (flatten l pre cells post) = cells := by
  funext i j
  have hpre : ¬ (physical l i j).val < l.prefixWords := by
    simp only [physical,base]
    omega
  have hin : (physical l i j).val < l.prefixWords + l.length*l.stride := by
    have hb := cell_relative_offset l i.val j.val j.isLt
    have he := cell_end_within_table l i
    simp only [physical,base] at *
    omega
  unfold view flatten
  rw [dif_neg hpre,dif_pos hin]
  have eq : (physical l i j).val-l.prefixWords = l.stride*i.val+j.val := by
    change l.prefixWords+i.val*l.stride+j.val-l.prefixWords = l.stride*i.val+j.val
    rw [Nat.mul_comm l.stride i.val]
    omega
  simp [eq,Nat.mul_add_div l.positiveStride,Nat.div_eq_of_lt j.isLt,
    Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]

theorem physical_inverse (l : Layout) (p : Fin l.words)
    (hpre : l.prefixWords ≤ p.val) (hin : p.val < l.prefixWords+l.length*l.stride) :
    ∃ (i : Fin l.length) (j : Fin l.stride), physical l i j = p := by
  let relative := p.val-l.prefixWords
  let i : Fin l.length := ⟨relative/l.stride, by
    apply (Nat.div_lt_iff_lt_mul l.positiveStride).mpr
    change p.val-l.prefixWords < l.length*l.stride
    omega⟩
  let j : Fin l.stride := ⟨relative%l.stride, Nat.mod_lt _ l.positiveStride⟩
  refine ⟨i,j,Fin.ext ?_⟩
  change l.prefixWords+(relative/l.stride)*l.stride+relative%l.stride = p.val
  rw [Nat.mul_comm (relative/l.stride) l.stride]
  have hdiv := Nat.div_add_mod relative l.stride
  dsimp [relative] at *
  omega

def replaceCell {length stride} (cells : Cells length stride)
    (i : Fin length) (v : WordArray stride) : Cells length stride :=
  fun k => if k=i then v else cells k

theorem flatten_whole_cell_update (l : Layout) (pre : WordArray l.prefixWords)
    (cells : Cells l.length l.stride) (post : WordArray l.suffixWords)
    (i : Fin l.length) (replacement : WordArray l.stride) :
    flatten l pre (replaceCell cells i replacement) post =
      put l (flatten l pre cells post) i replacement := by
  funext p
  by_cases hp : p.val < l.prefixWords
  · rw [enclosing_fields_unchanged l _ i _ p (Or.inl hp)]
    simp [flatten,hp]
  · by_cases hi : p.val < l.prefixWords+l.length*l.stride
    · obtain ⟨k,j,hk⟩ := physical_inverse l p (by omega) hi
      rw [← hk]
      change view l (flatten l pre (replaceCell cells i replacement) post) k j =
        view l (put l (flatten l pre cells post) i replacement) k j
      rw [flatten_projection]
      by_cases eq : k=i
      · subst k
        rw [selected_cell]
        simp [replaceCell]
      · rw [other_cell l _ i k _ eq, flatten_projection]
        simp [replaceCell,eq]
    · rw [enclosing_fields_unchanged l _ i _ p (Or.inr (by omega))]
      simp [flatten,hp,hi]

theorem flatten_empty_independent (l : Layout) (h : l.length = 0)
    (pre : WordArray l.prefixWords) (a b : Cells l.length l.stride)
    (post : WordArray l.suffixWords) : flatten l pre a post = flatten l pre b post := by
  have he : a=b := by
    funext i
    have hi := i.isLt
    omega
  rw [he]

-- Exact nominal identity is independent of equal word count.
structure NominalCell where
  name : Nat
  words : List Int

def acceptsCell (name stride : Nat) (v : NominalCell) : Prop :=
  v.name = name ∧ v.words.length = stride

theorem same_shape_wrong_nominal {name stride v}
    (h : v.name ≠ name) (_same : v.words.length = stride) :
    ¬ acceptsCell name stride v := fun hv => h hv.1

theorem accepted_exact_shape {name stride v} (h : acceptsCell name stride v) :
    v.name = name ∧ v.words.length = stride := h

-- Owned assignment evaluation order: snapshot RHS, evaluate the index on
-- resulting state, then copy the entire snapshot.
def assignment {State Cell : Type} (s : State)
    (rhs : State → Cell × State) (index : State → Nat × State) : Cell × Nat × State :=
  let (value,s1) := rhs s
  let (i,s2) := index s1
  (value,i,s2)

theorem rhs_snapshot {State Cell : Type} (s : State) (rhs : State → Cell × State)
    (index : State → Nat × State) :
    (assignment s rhs index).1 = (rhs s).1 := rfl

theorem index_after_rhs {State Cell : Type} (s : State) (rhs : State → Cell × State)
    (index : State → Nat × State) :
    (assignment s rhs index).2 = index (rhs s).2 := rfl

-- Safe finite slot state, not an allocator or an address-bearing capability.
structure Slot where
  occupied : Bool
  generation : Nat
  payload : Nat
  deriving DecidableEq, Repr

def claim (s : Slot) (payload : Nat) : Option Slot :=
  if s.occupied || s.generation >= 255 then none
  else some ⟨true,s.generation+1,payload⟩

def validHandle (s : Slot) (generation : Nat) : Prop :=
  s.occupied = true ∧ s.generation = generation

def release (s : Slot) (generation : Nat) : Option Slot :=
  if s.occupied && s.generation == generation then
    some ⟨false,s.generation,0⟩ else none

theorem claim_occupied_reject (s : Slot) (v : Nat) (h : s.occupied = true) :
    claim s v = none := by simp [claim,h]

theorem claim_generation_exhausted (s : Slot) (v : Nat) (h : 255 ≤ s.generation) :
    claim s v = none := by simp [claim,h]

theorem claim_fresh {s v out} (h : claim s v = some out) :
    s.occupied = false ∧ s.generation < 255 ∧
    out.occupied=true ∧ out.generation=s.generation+1 ∧ out.payload=v := by
  unfold claim at h
  split at h
  · contradiction
  · rename_i guard
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at guard
    have ho : s.occupied=false := by cases h':s.occupied <;> simp_all
    have hg : s.generation<255 := by omega
    simp only [Option.some.injEq] at h
    subst out
    exact ⟨ho,hg,rfl,rfl,rfl⟩

theorem release_exact {s g out} (h : release s g = some out) :
    validHandle s g ∧ out.occupied=false ∧ out.generation=s.generation ∧ out.payload=0 := by
  unfold release at h
  split at h
  · rename_i guard
    simp [Bool.and_eq_true] at guard
    simp only [Option.some.injEq] at h
    subst out
    exact ⟨guard,rfl,rfl,rfl⟩
  · contradiction

theorem stale_generation_reject (s : Slot) (g : Nat) (h : g ≠ s.generation) :
    release s g = none := by
  have hn : ¬ s.generation=g := Ne.symm h
  simp [release,hn]

theorem released_handle_invalid {s g out} (h : release s g = some out) :
    ¬ validHandle out g := by
  have hx := (release_exact h).2.1
  simp [validHandle,hx]

theorem reuse_invalidates_old_generation {s g released newSlot value}
    (h : release s g = some released) (hc : claim released value = some newSlot) :
    ¬ validHandle newSlot g := by
  obtain ⟨⟨_,hg⟩,_,hr,_⟩ := release_exact h
  obtain ⟨_,_,_,hn,_⟩ := claim_fresh hc
  intro ⟨_,he⟩
  omega

def store {n : Nat} (slots : Fin n → Slot) (i : Fin n) (value : Slot) : Fin n → Slot :=
  fun j => if j=i then value else slots j

theorem store_selected {n} (slots : Fin n → Slot) (i : Fin n) (s : Slot) :
    store slots i s i = s := by simp [store]

theorem store_other {n} (slots : Fin n → Slot) (i j : Fin n) (s : Slot) (h : j ≠ i) :
    store slots i s j = slots j := by simp [store,h]

theorem full_table_rejects_all {n} (slots : Fin n → Slot) (payload : Nat)
    (full : ∀ i, (slots i).occupied=true) (i : Fin n) :
    claim (slots i) payload = none := claim_occupied_reject _ _ (full i)

end OwnedRecordTableModel
#print axioms OwnedRecordTableModel.cell_relative_offset
#print axioms OwnedRecordTableModel.cell_end_within_table
#print axioms OwnedRecordTableModel.physical_bound
#print axioms OwnedRecordTableModel.physical_cap
#print axioms OwnedRecordTableModel.cell_end_before_next
#print axioms OwnedRecordTableModel.physical_cell_injective
#print axioms OwnedRecordTableModel.zero_length_has_no_cell
#print axioms OwnedRecordTableModel.zero_array_keeps_outer_words
#print axioms OwnedRecordTableModel.root_not_empty
#print axioms OwnedRecordTableModel.selected_cell
#print axioms OwnedRecordTableModel.other_cell
#print axioms OwnedRecordTableModel.unchanged_outside_cell
#print axioms OwnedRecordTableModel.enclosing_fields_unchanged
#print axioms OwnedRecordTableModel.snapshot_old_cell
#print axioms OwnedRecordTableModel.copy_cell_before_update
#print axioms OwnedRecordTableModel.disjoint_updates_commute
#print axioms OwnedRecordTableModel.flatten_projection
#print axioms OwnedRecordTableModel.physical_inverse
#print axioms OwnedRecordTableModel.flatten_whole_cell_update
#print axioms OwnedRecordTableModel.flatten_empty_independent
#print axioms OwnedRecordTableModel.same_shape_wrong_nominal
#print axioms OwnedRecordTableModel.accepted_exact_shape
#print axioms OwnedRecordTableModel.rhs_snapshot
#print axioms OwnedRecordTableModel.index_after_rhs
#print axioms OwnedRecordTableModel.claim_occupied_reject
#print axioms OwnedRecordTableModel.claim_generation_exhausted
#print axioms OwnedRecordTableModel.claim_fresh
#print axioms OwnedRecordTableModel.release_exact
#print axioms OwnedRecordTableModel.stale_generation_reject
#print axioms OwnedRecordTableModel.released_handle_invalid
#print axioms OwnedRecordTableModel.reuse_invalidates_old_generation
#print axioms OwnedRecordTableModel.store_selected
#print axioms OwnedRecordTableModel.store_other
#print axioms OwnedRecordTableModel.full_table_rejects_all
