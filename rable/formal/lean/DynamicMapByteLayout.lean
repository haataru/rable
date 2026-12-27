import Lean

/-! Independent finite mathematical model of the proposed first heap-map
    packed byte layout. The existing dynamic multiset rehash model remains
    independent; these theorems do not assert refinement of Rust, x86,
    allocator implementation, or an arbitrary host. -/
namespace DynamicMapByteLayout

def supported (cap : Nat) : Prop := cap = 0 ∨ cap = 2 ∨ cap = 4 ∨ cap = 8
instance (cap : Nat) : Decidable (supported cap) := by unfold supported; infer_instance

def stride : Nat := 24
def extent (cap : Nat) : Nat := cap * stride
def base (i : Nat) : Nat := i * stride
def lane (i l : Nat) : Nat := base i + 8*l

theorem extent_bound (cap : Nat) (h : supported cap) :
    extent cap ≤ 192 ∧ extent cap < 2^64 ∧ extent cap % 8 = 0 := by
  rcases h with h | h | h | h <;> subst cap <;> decide

theorem slot_end_within (cap i : Nat) (h : i < cap) :
    base i + stride ≤ extent cap := by
  unfold base extent stride
  omega

theorem lane_byte_in_bounds (cap i l k : Nat) (hi : i < cap)
    (hl : l < 3) (hk : k < 8) :
    lane i l + k < extent cap := by
  unfold lane base extent stride
  omega

theorem lane_aligned (i l : Nat) : lane i l % 8 = 0 := by
  unfold lane base stride
  omega

theorem distinct_slots_disjoint (i j k t : Nat) (different : i ≠ j)
    (hk : k < stride) (ht : t < stride) :
    base i + k ≠ base j + t := by
  unfold base stride at *
  omega

theorem distinct_lanes_disjoint (i l m k t : Nat) (different : l ≠ m)
    (hk : k < 8) (ht : t < 8) : lane i l + k ≠ lane i m + t := by
  unfold lane
  omega

theorem checked_offset_fits_word (cap i l k : Nat) (bound : supported cap)
    (hi : i < cap) (hl : l < 3) (hk : k < 8) :
    lane i l + k < 2^64 := by
  exact Nat.lt_trans (lane_byte_in_bounds cap i l k hi hl hk) (extent_bound cap bound).2.1

theorem home_in_bounds (key cap : Nat) (positive : 0 < cap) :
    key % cap < cap := Nat.mod_lt key positive

theorem cyclic_in_bounds (home k cap : Nat)
    (hh : home < cap) (hk : k < cap) :
    (if home + k < cap then home + k else home + k - cap) < cap := by
  split <;> omega

theorem zero_capacity_no_slot (i : Nat) : ¬ i < 0 := by omega

theorem mask_two (key : BitVec 64) :
    key &&& (1#64) = key % (2#64) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_umod]

theorem mask_four (key : BitVec 64) :
    key &&& (3#64) = key % (4#64) := by
  apply BitVec.eq_of_toNat_eq
  simpa [BitVec.toNat_umod] using Nat.and_two_pow_sub_one_eq_mod key.toNat 2

theorem mask_eight (key : BitVec 64) :
    key &&& (7#64) = key % (8#64) := by
  apply BitVec.eq_of_toNat_eq
  simpa [BitVec.toNat_umod] using Nat.and_two_pow_sub_one_eq_mod key.toNat 3

-- Every address contains either no initialized byte, or a mathematical
-- natural byte. Bounds are carried explicitly rather than truncating.
abbrev Memory := Nat → Option Nat

def digit : Nat → Nat → Nat
  | 0, x => x % 256
  | n+1, x => digit n (x / 256)

theorem digit_bound (n x : Nat) : digit n x < 256 := by
  induction n generalizing x with
  | zero => exact Nat.mod_lt x (by decide)
  | succ n ih => exact ih (x / 256)

def readLE : Nat → Memory → Nat → Option Nat
  | 0, _, _ => some 0
  | n+1, m, a => do
      let low ← m a
      let rest ← readLE n m (a+1)
      pure (low + 256*rest)

theorem readLE_exact (n x a : Nat) (m : Memory) (fits : x < 256^n)
    (digits : ∀ k, k < n → m (a+k) = some (digit k x)) :
    readLE n m a = some x := by
  induction n generalizing x a with
  | zero =>
      have zx : x = 0 := by simp at fits; omega
      simp [readLE,zx]
  | succ n ih =>
      have small : x / 256 < 256^n := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).2
        simpa [Nat.pow_succ] using fits
      have tail : ∀ k, k < n → m (a+1+k) = some (digit k (x/256)) := by
        intro k hk
        have h := digits (k+1) (by omega)
        simpa [digit,Nat.add_assoc,Nat.add_comm 1 k] using h
      have low : m a = some (x%256) := by
        simpa [digit] using digits 0 (by omega)
      have rest := ih (x/256) (a+1) small tail
      have decomp := Nat.mod_add_div x 256
      simp [readLE,low,rest,decomp]

def writeWord (m : Memory) (a x : Nat) : Memory := fun b =>
  if a ≤ b ∧ b < a+8 then some (digit (b-a) x) else m b

theorem writeWord_exact_byte (m : Memory) (a x k : Nat) (hk : k < 8) :
    writeWord m a x (a+k) = some (digit k x) := by
  have index : a+k-a = k := by omega
  simp [writeWord,show a ≤ a+k ∧ a+k < a+8 by omega,index]

theorem writeWord_frame (m : Memory) (a x b : Nat)
    (outside : b < a ∨ a+8 ≤ b) : writeWord m a x b = m b := by
  have no : ¬ (a ≤ b ∧ b < a+8) := by omega
  simp [writeWord,no]

theorem word_roundtrip (m : Memory) (a x : Nat) (fits : x < 2^64) :
    readLE 8 (writeWord m a x) a = some x := by
  apply readLE_exact
  · exact fits
  · intro k hk
    exact writeWord_exact_byte m a x k hk

def initialized (m : Memory) (n : Nat) : Prop :=
  ∀ b, b < n → ∃ x, x < 256 ∧ m b = some x

def zeroBacking (cap : Nat) : Memory := fun b =>
  if b < extent cap then some 0 else none

theorem zeroBacking_initialized (cap : Nat) : initialized (zeroBacking cap) (extent cap) := by
  intro b h
  exact ⟨0,by decide,by simp [zeroBacking,h]⟩

theorem zeroBacking_outside (cap b : Nat) (h : extent cap ≤ b) :
    zeroBacking cap b = none := by simp [zeroBacking,Nat.not_lt.mpr h]

theorem initialized_writeWord (m : Memory) (n a x : Nat)
    (init : initialized m n) : initialized (writeWord m a x) n := by
  intro b hb
  by_cases inside : a ≤ b ∧ b < a+8
  · exact ⟨digit (b-a) x,digit_bound _ _,by simp [writeWord,inside]⟩
  · obtain ⟨old,small,was⟩ := init b hb
    exact ⟨old,small,by simp [writeWord,inside,was]⟩

structure Entry where
  occupied : Bool
  key : Fin (2^64)
  value : Fin (2^64)

def tag (e : Entry) : Nat := if e.occupied then 1 else 0

def writePayload (m : Memory) (i : Nat) (e : Entry) : Memory :=
  writeWord (writeWord m (lane i 1) e.key.val) (lane i 2) e.value.val

-- Writes payload words before publishing the occupied tag.
def writeSlot (m : Memory) (i : Nat) (e : Entry) : Memory :=
  writeWord (writePayload m i e) (lane i 0) (tag e)

def clearTag (m : Memory) (i : Nat) : Memory := writeWord m (lane i 0) 0

theorem payload_before_tag (m : Memory) (i k : Nat) (e : Entry) (hk : k < 8) :
    writePayload m i e (lane i 0 + k) = m (lane i 0 + k) := by
  unfold writePayload
  rw [writeWord_frame,writeWord_frame] <;> unfold lane <;> omega

theorem slot_tag_byte (m : Memory) (i k : Nat) (e : Entry) (hk : k < 8) :
    writeSlot m i e (lane i 0+k) = some (digit k (tag e)) := by
  exact writeWord_exact_byte _ _ _ _ hk

theorem slot_key_byte (m : Memory) (i k : Nat) (e : Entry) (hk : k < 8) :
    writeSlot m i e (lane i 1+k) = some (digit k e.key.val) := by
  unfold writeSlot writePayload
  rw [writeWord_frame,writeWord_frame,writeWord_exact_byte]
  · exact hk
  · unfold lane; omega
  · unfold lane; omega

theorem slot_value_byte (m : Memory) (i k : Nat) (e : Entry) (hk : k < 8) :
    writeSlot m i e (lane i 2+k) = some (digit k e.value.val) := by
  unfold writeSlot writePayload
  rw [writeWord_frame,writeWord_exact_byte]
  · exact hk
  · unfold lane; omega

theorem slot_roundtrip (m : Memory) (i : Nat) (e : Entry) :
    readLE 8 (writeSlot m i e) (lane i 0) = some (tag e) ∧
    readLE 8 (writeSlot m i e) (lane i 1) = some e.key.val ∧
    readLE 8 (writeSlot m i e) (lane i 2) = some e.value.val := by
  refine ⟨readLE_exact _ _ _ _ ?_ (slot_tag_byte m i · e ·),
    readLE_exact _ _ _ _ e.key.isLt (slot_key_byte m i · e ·),
    readLE_exact _ _ _ _ e.value.isLt (slot_value_byte m i · e ·)⟩
  cases h : e.occupied <;> simp [tag,h] <;> decide

theorem slot_frame (m : Memory) (i b : Nat) (e : Entry)
    (outside : b < base i ∨ base i + stride ≤ b) :
    writeSlot m i e b = m b := by
  unfold writeSlot writePayload
  rw [writeWord_frame,writeWord_frame,writeWord_frame] <;> unfold lane stride at * <;> omega

theorem slot_preserves_initialized (m : Memory) (n i : Nat) (e : Entry)
    (init : initialized m n) : initialized (writeSlot m i e) n := by
  exact initialized_writeWord _ _ _ _ (initialized_writeWord _ _ _ _ (initialized_writeWord _ _ _ _ init))

theorem deletion_tag_zero (m : Memory) (i : Nat) :
    readLE 8 (clearTag m i) (lane i 0) = some 0 :=
  word_roundtrip _ _ _ (by decide)

theorem deletion_preserves_payload (m : Memory) (i l k : Nat)
    (hl : l = 1 ∨ l = 2) (hk : k < 8) :
    clearTag m i (lane i l+k) = m (lane i l+k) := by
  unfold clearTag
  apply writeWord_frame
  unfold lane
  omega

theorem deletion_preserves_initialized (m : Memory) (n i : Nat)
    (init : initialized m n) : initialized (clearTag m i) n :=
  initialized_writeWord _ _ _ _ init

-- A bounded successful write is possible only into an actual vacant
-- initialized tag, not a byte beyond the target cap or an occupied slot.
def place (cap : Nat) (m : Memory) (i : Nat) (e : Entry) : Option Memory :=
  if i < cap ∧ e.occupied = true ∧ readLE 8 m (lane i 0) = some 0 then
    some (writeSlot m i e)
  else none

theorem placement_bounds (cap i : Nat) (m out : Memory) (e : Entry)
    (ok : place cap m i e = some out) :
    i < cap ∧ e.occupied = true ∧ readLE 8 m (lane i 0) = some 0 ∧ out = writeSlot m i e := by
  unfold place at ok
  split at ok
  · rename_i h
    simp at ok
    exact ⟨h.1,h.2.1,h.2.2,ok.symm⟩
  · simp at ok

theorem placement_preserves_initialized (cap i : Nat) (m out : Memory) (e : Entry)
    (ok : place cap m i e = some out) (init : initialized m (extent cap)) :
    initialized out (extent cap) := by
  rw [(placement_bounds cap i m out e ok).2.2.2]
  exact slot_preserves_initialized _ _ _ _ init

def replay (cap : Nat) : List (Nat × Entry) → Memory → Option Memory
  | [], m => some m
  | (i,e) :: rest, m => (place cap m i e).bind (replay cap rest)

theorem replay_preserves_initialized (cap : Nat) (trace : List (Nat × Entry))
    (m out : Memory) (ok : replay cap trace m = some out)
    (init : initialized m (extent cap)) : initialized out (extent cap) := by
  induction trace generalizing m out with
  | nil => simp [replay] at ok; subst out; exact init
  | cons item rest ih =>
      rcases item with ⟨i,e⟩
      cases h : place cap m i e with
      | none => simp [replay,h] at ok
      | some next =>
          have further : replay cap rest next = some out := by simpa [replay,h] using ok
          exact ih next out further (placement_preserves_initialized cap i m next e h init)

theorem rebuild_initialized (cap : Nat) (trace : List (Nat × Entry))
    (out : Memory) (ok : replay cap trace (zeroBacking cap) = some out) :
    initialized out (extent cap) :=
  replay_preserves_initialized _ _ _ _ ok (zeroBacking_initialized cap)


theorem cyclic_distinct (home cap k t : Nat)
    (hk : k < cap) (ht : t < cap) (different : k ≠ t) :
    (if home+k < cap then home+k else home+k-cap) ≠
    (if home+t < cap then home+t else home+t-cap) := by
  split <;> split <;> omega

theorem placement_outside_frame (cap i b : Nat) (m out : Memory) (e : Entry)
    (ok : place cap m i e = some out) (outside : extent cap ≤ b) :
    out b = m b := by
  have fact := placement_bounds cap i m out e ok
  rw [fact.2.2.2]
  exact slot_frame m i b e (Or.inr (Nat.le_trans (slot_end_within cap i fact.1) outside))

theorem replay_outside_frame (cap b : Nat) (trace : List (Nat × Entry))
    (m out : Memory) (ok : replay cap trace m = some out) (outside : extent cap ≤ b) :
    out b = m b := by
  induction trace generalizing m out with
  | nil => simp [replay] at ok; subst out; rfl
  | cons item rest ih =>
      rcases item with ⟨i,e⟩
      cases h : place cap m i e with
      | none => simp [replay,h] at ok
      | some next =>
          have further : replay cap rest next = some out := by simpa [replay,h] using ok
          exact (ih next out further).trans (placement_outside_frame cap i b m next e h outside)

-- Backing IDs are mathematical allocation identities, distinct from the
-- stable logical owner/opaque handle. The old and replacement memories are
-- separate values. No integer here denotes a physical pointer.
structure Image where
  id : Nat
  cap : Nat
  mem : Memory

structure World where
  owner : Nat
  active : Option Image
  peer : Option Image
  retired : List Nat
  freshId : Nat

def imageId (img : Option Image) : Option Nat := img.map Image.id

def currentCap (w : World) : Nat := (w.active.map Image.cap).getD 0

def fresh (w : World) : Prop :=
  imageId w.active ≠ some w.freshId ∧ imageId w.peer ≠ some w.freshId ∧
  w.freshId ∉ w.retired

instance (w : World) : Decidable (fresh w) := by unfold fresh; infer_instance

structure Prepared where
  prior : World
  temporary : Image

inductive Begin where
  | already
  | denied
  | outsideProfile
  | prepared (p : Prepared)

-- No-op/unsupported/denied allocate no temporary. On success the old
-- backing remains in prior while a fresh zero-initialized mapping exists.
def beginGrow (w : World) (target : Nat) (available : Bool) : Begin :=
  if target ≤ currentCap w then .already
  else if ¬ supported target then .outsideProfile
  else if available = false then .denied
  else if fresh w then
    .prepared ⟨w,⟨w.freshId,target,zeroBacking target⟩⟩
  else .outsideProfile

theorem prepare_exact (w : World) (target : Nat) (available : Bool) (p : Prepared)
    (ok : beginGrow w target available = .prepared p) :
    currentCap w < target ∧ supported target ∧ available = true ∧ fresh w ∧
    p.prior = w ∧ p.temporary = ⟨w.freshId,target,zeroBacking target⟩ := by
  unfold beginGrow at ok
  split at ok
  · simp at ok
  · rename_i strict
    split at ok
    · simp at ok
    · rename_i supportedTarget
      split at ok
      · simp at ok
      · rename_i granted
        split at ok
        · rename_i newId
          cases ok
          exact ⟨by omega,by simpa using supportedTarget,
            by cases available <;> simp_all,newId,rfl,rfl⟩
        · simp at ok

theorem prepare_keeps_old_peer_disjoint (w : World) (target : Nat) (available : Bool)
    (p : Prepared) (ok : beginGrow w target available = .prepared p) :
    p.prior.active = w.active ∧ p.prior.peer = w.peer ∧
    imageId p.prior.active ≠ some p.temporary.id ∧
    imageId p.prior.peer ≠ some p.temporary.id ∧
    p.temporary.id ∉ p.prior.retired ∧ initialized p.temporary.mem (extent p.temporary.cap) := by
  obtain ⟨_,_,_,newId,prior,temp⟩ := prepare_exact w target available p ok
  rw [prior,temp]
  exact ⟨rfl,rfl,newId.1,newId.2.1,newId.2.2,zeroBacking_initialized target⟩

-- A failed transaction which allocated a temporary retires only that
-- temporary. The previously live owner/backing and peer are untouched.
def abort (p : Prepared) : World :=
  {p.prior with retired := p.temporary.id :: p.prior.retired,
                freshId := p.prior.freshId + 1}

-- A successful publication makes the new backing live under the existing
-- logical owner. Exactly the formerly live old map backing is retired;
-- zero-capacity old owners may have no backing to retire.
def publish (p : Prepared) (out : Memory) : World :=
  {p.prior with active := some {p.temporary with mem := out},
                retired := match p.prior.active with
                  | none => p.prior.retired
                  | some old => old.id :: p.prior.retired,
                freshId := p.prior.freshId + 1}

inductive Status where
  | already
  | denied
  | outsideProfile
  | aborted
  | grown
  deriving DecidableEq

structure GrowthResult where
  state : World
  status : Status

-- relationAccepted is the explicit logical-entry correspondence premise
-- supplied by the separate rehash/model proof. These byte theorems do not
-- prove that an arbitrary compiler sets that premise correctly.
def finish (p : Prepared) (relationAccepted : Bool) (trace : List (Nat × Entry)) : GrowthResult :=
  if relationAccepted = false then ⟨abort p,.aborted⟩
  else match replay p.temporary.cap trace p.temporary.mem with
    | none => ⟨abort p,.aborted⟩
    | some out => ⟨publish p out,.grown⟩

def grow (w : World) (target : Nat) (available relationAccepted : Bool)
    (trace : List (Nat × Entry)) : GrowthResult :=
  match beginGrow w target available with
  | .already => ⟨w,.already⟩
  | .denied => ⟨w,.denied⟩
  | .outsideProfile => ⟨w,.outsideProfile⟩
  | .prepared p => finish p relationAccepted trace

theorem growth_noop_frame (w : World) (target : Nat) (available accepted : Bool)
    (trace : List (Nat × Entry)) (small : target ≤ currentCap w) :
    grow w target available accepted trace = ⟨w,.already⟩ := by
  simp [grow,beginGrow,small]

theorem growth_denied_frame (w : World) (target : Nat) (accepted : Bool)
    (trace : List (Nat × Entry)) (strict : currentCap w < target) (cap : supported target) :
    grow w target false accepted trace = ⟨w,.denied⟩ := by
  simp [grow,beginGrow,Nat.not_le.mpr strict,cap]

theorem growth_outside_frame (w : World) (target : Nat) (available accepted : Bool)
    (trace : List (Nat × Entry)) (strict : currentCap w < target)
    (cap : ¬ supported target) :
    grow w target available accepted trace = ⟨w,.outsideProfile⟩ := by
  simp [grow,beginGrow,Nat.not_le.mpr strict,cap]

theorem abort_restores_old_and_retires_temporary (p : Prepared) :
    (abort p).owner = p.prior.owner ∧ (abort p).active = p.prior.active ∧
    (abort p).peer = p.prior.peer ∧
    (abort p).retired = p.temporary.id :: p.prior.retired :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem abort_fresh_not_retired_before (w : World) (target : Nat) (available : Bool)
    (p : Prepared) (ok : beginGrow w target available = .prepared p) :
    (abort p).retired = p.temporary.id :: w.retired ∧ p.temporary.id ∉ w.retired ∧
    (abort p).active = w.active ∧ (abort p).peer = w.peer := by
  obtain ⟨_,_,_,newId,prior,temp⟩ := prepare_exact w target available p ok
  simp [abort,prior,temp,newId.2.2]

theorem failed_placement_aborts (p : Prepared) (trace : List (Nat × Entry))
    (bad : replay p.temporary.cap trace p.temporary.mem = none) :
    finish p true trace = ⟨abort p,.aborted⟩ := by simp [finish,bad]

theorem refused_relation_aborts (p : Prepared) (trace : List (Nat × Entry)) :
    finish p false trace = ⟨abort p,.aborted⟩ := by simp [finish]

theorem publish_keeps_owner_peer (p : Prepared) (out : Memory) :
    (publish p out).owner = p.prior.owner ∧ (publish p out).peer = p.prior.peer ∧
    (publish p out).active = some {p.temporary with mem := out} :=
  ⟨rfl,rfl,rfl⟩

theorem publish_retires_old_only (p : Prepared) (out : Memory) (old : Image)
    (h : p.prior.active = some old) :
    (publish p out).retired = old.id :: p.prior.retired := by simp [publish,h]

theorem publish_zero_old_no_retire (p : Prepared) (out : Memory)
    (h : p.prior.active = none) :
    (publish p out).retired = p.prior.retired := by simp [publish,h]

theorem publish_new_not_retired (w : World) (target : Nat) (available : Bool) (p : Prepared)
    (ok : beginGrow w target available = .prepared p) (out : Memory) :
    p.temporary.id ∉ (publish p out).retired := by
  obtain ⟨_,_,_,newId,prior,temp⟩ := prepare_exact w target available p ok
  cases h : w.active with
  | none => simpa [publish,prior,temp,h] using newId.2.2
  | some old =>
      have neq : old.id ≠ w.freshId := by
        intro same
        apply newId.1
        simp [imageId,h,same]
      simp [publish,prior,temp,h,Ne.symm neq,newId.2.2]

theorem good_finish (w : World) (target : Nat) (p : Prepared) (trace : List (Nat × Entry))
    (out : Memory) (prepared : beginGrow w target true = .prepared p)
    (placed : replay p.temporary.cap trace p.temporary.mem = some out) :
    (grow w target true true trace).status = .grown ∧
    (grow w target true true trace).state.owner = w.owner ∧
    (grow w target true true trace).state.peer = w.peer ∧
    (grow w target true true trace).state.active = some ⟨w.freshId,target,out⟩ ∧
    initialized out (extent target) ∧ (∀ b, extent target ≤ b → out b = none) := by
  obtain ⟨_,_,_,_,prior,temp⟩ := prepare_exact w target true p prepared
  have exactReplay : replay target trace (zeroBacking target) = some out := by
    simpa [temp] using placed
  have init := rebuild_initialized target trace out exactReplay
  have frame : ∀ b, extent target ≤ b → out b = none := by
    intro b hb
    exact (replay_outside_frame target b trace (zeroBacking target) out exactReplay hb).trans
      (zeroBacking_outside target b hb)
  refine ⟨?_,?_,?_,?_,init,frame⟩ <;> simp [grow,prepared,finish,placed,publish,prior,temp,exactReplay]

theorem digit_zero (n : Nat) : digit n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [digit] using ih

theorem zeroBacking_word_zero (cap i l : Nat) (hi : i < cap) (hl : l < 3) :
    readLE 8 (zeroBacking cap) (lane i l) = some 0 := by
  apply readLE_exact _ _ _ _ (by decide)
  intro k hk
  simp [zeroBacking,lane_byte_in_bounds cap i l k hi hl hk,digit_zero]

theorem replacement_value_roundtrip (m : Memory) (i : Nat) (value : Fin (2^64)) :
    readLE 8 (writeWord m (lane i 2) value.val) (lane i 2) = some value.val :=
  word_roundtrip _ _ _ value.isLt

theorem replacement_preserves_tag_key (m : Memory) (i l k : Nat) (value : Fin (2^64))
    (hl : l = 0 ∨ l = 1) (hk : k < 8) :
    writeWord m (lane i 2) value.val (lane i l+k) = m (lane i l+k) := by
  apply writeWord_frame; unfold lane; omega

theorem deletion_frame (m : Memory) (i b : Nat)
    (outside : b < lane i 0 ∨ lane i 0 + 8 ≤ b) :
    clearTag m i b = m b := writeWord_frame _ _ _ _ outside

theorem placement_zero_cap_rejected (m : Memory) (i : Nat) (e : Entry) :
    place 0 m i e = none := by simp [place]

theorem occupied_slot_cannot_be_placed_again (cap i : Nat) (m out : Memory)
    (e another : Entry) (ok : place cap m i e = some out) :
    place cap out i another = none := by
  obtain ⟨_,occupied,_,output⟩ := placement_bounds cap i m out e ok
  have observed : readLE 8 out (lane i 0) = some 1 := by
    rw [output]; simpa [tag,occupied] using (slot_roundtrip m i e).1
  simp [place,observed]

theorem previously_unretired_old_retired_once (p : Prepared) (out : Memory) (old : Image)
    (h : p.prior.active = some old) (unretired : old.id ∉ p.prior.retired) :
    (publish p out).retired.count old.id = 1 := by
  simp [publish,h,List.count_eq_zero.mpr unretired]



end DynamicMapByteLayout

#print axioms DynamicMapByteLayout.extent_bound
#print axioms DynamicMapByteLayout.slot_end_within
#print axioms DynamicMapByteLayout.lane_byte_in_bounds
#print axioms DynamicMapByteLayout.lane_aligned
#print axioms DynamicMapByteLayout.distinct_slots_disjoint
#print axioms DynamicMapByteLayout.distinct_lanes_disjoint
#print axioms DynamicMapByteLayout.checked_offset_fits_word
#print axioms DynamicMapByteLayout.home_in_bounds
#print axioms DynamicMapByteLayout.cyclic_in_bounds
#print axioms DynamicMapByteLayout.zero_capacity_no_slot
#print axioms DynamicMapByteLayout.mask_two
#print axioms DynamicMapByteLayout.mask_four
#print axioms DynamicMapByteLayout.mask_eight
#print axioms DynamicMapByteLayout.digit_bound
#print axioms DynamicMapByteLayout.readLE_exact
#print axioms DynamicMapByteLayout.writeWord_exact_byte
#print axioms DynamicMapByteLayout.writeWord_frame
#print axioms DynamicMapByteLayout.word_roundtrip
#print axioms DynamicMapByteLayout.zeroBacking_initialized
#print axioms DynamicMapByteLayout.zeroBacking_outside
#print axioms DynamicMapByteLayout.initialized_writeWord
#print axioms DynamicMapByteLayout.payload_before_tag
#print axioms DynamicMapByteLayout.slot_tag_byte
#print axioms DynamicMapByteLayout.slot_key_byte
#print axioms DynamicMapByteLayout.slot_value_byte
#print axioms DynamicMapByteLayout.slot_roundtrip
#print axioms DynamicMapByteLayout.slot_frame
#print axioms DynamicMapByteLayout.slot_preserves_initialized
#print axioms DynamicMapByteLayout.deletion_tag_zero
#print axioms DynamicMapByteLayout.deletion_preserves_payload
#print axioms DynamicMapByteLayout.deletion_preserves_initialized
#print axioms DynamicMapByteLayout.placement_bounds
#print axioms DynamicMapByteLayout.placement_preserves_initialized
#print axioms DynamicMapByteLayout.replay_preserves_initialized
#print axioms DynamicMapByteLayout.rebuild_initialized
#print axioms DynamicMapByteLayout.cyclic_distinct
#print axioms DynamicMapByteLayout.placement_outside_frame
#print axioms DynamicMapByteLayout.replay_outside_frame
#print axioms DynamicMapByteLayout.prepare_exact
#print axioms DynamicMapByteLayout.prepare_keeps_old_peer_disjoint
#print axioms DynamicMapByteLayout.growth_noop_frame
#print axioms DynamicMapByteLayout.growth_denied_frame
#print axioms DynamicMapByteLayout.growth_outside_frame
#print axioms DynamicMapByteLayout.abort_restores_old_and_retires_temporary
#print axioms DynamicMapByteLayout.abort_fresh_not_retired_before
#print axioms DynamicMapByteLayout.failed_placement_aborts
#print axioms DynamicMapByteLayout.refused_relation_aborts
#print axioms DynamicMapByteLayout.publish_keeps_owner_peer
#print axioms DynamicMapByteLayout.publish_retires_old_only
#print axioms DynamicMapByteLayout.publish_zero_old_no_retire
#print axioms DynamicMapByteLayout.publish_new_not_retired
#print axioms DynamicMapByteLayout.good_finish
#print axioms DynamicMapByteLayout.digit_zero
#print axioms DynamicMapByteLayout.zeroBacking_word_zero
#print axioms DynamicMapByteLayout.replacement_value_roundtrip
#print axioms DynamicMapByteLayout.replacement_preserves_tag_key
#print axioms DynamicMapByteLayout.deletion_frame
#print axioms DynamicMapByteLayout.placement_zero_cap_rejected
#print axioms DynamicMapByteLayout.occupied_slot_cannot_be_placed_again
#print axioms DynamicMapByteLayout.previously_unretired_old_retired_once
