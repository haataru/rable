import Lean

/-! Independent finite UTF-8 byte grammar and consuming owner transitions.
The bytes are mathematical natural numbers constrained to [0,255]; an
allocation identity is abstract. The model omits allocator failures,
physical slack bytes, pointer representation, aliases and compiler lowering.
-/
namespace Utf8OwnerModel

def inRange (lo hi x : Nat) : Bool := decide (lo ≤ x ∧ x ≤ hi)

def ascii (a : Nat) : Bool := inRange 0 127 a

def continuation (a : Nat) : Bool := inRange 128 191 a

def two (a b : Nat) : Bool := inRange 194 223 a && continuation b

-- E0 excludes overlong scalars and ED excludes UTF-16 surrogate values.
def three (a b c : Nat) : Bool :=
  inRange 224 239 a && continuation b && continuation c &&
    (a != 224 || inRange 160 191 b) &&
    (a != 237 || inRange 128 159 b)

-- F0 excludes overlong scalars and F4 caps the value at U+10FFFF.
def four (a b c d : Nat) : Bool :=
  inRange 240 244 a && continuation b && continuation c && continuation d &&
    (a != 240 || inRange 144 191 b) &&
    (a != 244 || inRange 128 143 b)

-- A complete encoding is a finite concatenation of the exact 1-4 byte
-- productions. These constructors are the specification, independently of
-- the scanner below.
inductive Grammar : List Nat → Prop where
  | empty : Grammar []
  | one {a tail} : ascii a = true → Grammar tail → Grammar (a :: tail)
  | two {a b tail} : Utf8OwnerModel.two a b = true → Grammar tail → Grammar (a :: b :: tail)
  | three {a b c tail} : Utf8OwnerModel.three a b c = true → Grammar tail → Grammar (a :: b :: c :: tail)
  | four {a b c d tail} : Utf8OwnerModel.four a b c d = true → Grammar tail → Grammar (a :: b :: c :: d :: tail)

def valid (input : List Nat) : Bool :=
  match input with
  | [] => true
  | a :: rest =>
    if ascii a then valid rest else
    match rest with
    | [] => false
    | b :: tail =>
      if two a b then valid tail else
      match tail with
      | [] => false
      | c :: after =>
        if three a b c then valid after else
        match after with
        | [] => false
        | d :: ending => if four a b c d then valid ending else false
termination_by input.length
decreasing_by all_goals simp_wf <;> omega

theorem lead_two_not_ascii {a b : Nat} (h : two a b = true) :
    ascii a = false := by
  simp [two, inRange] at h
  simp [ascii, inRange]
  omega

theorem lead_three_not_ascii {a b c : Nat} (h : three a b c = true) :
    ascii a = false := by
  simp [three, inRange] at h
  simp [ascii, inRange]
  omega

theorem lead_three_not_two {a b c : Nat} (h : three a b c = true) :
    two a b = false := by
  simp [three, inRange] at h
  simp [two, inRange]
  omega

theorem lead_four_not_ascii {a b c d : Nat} (h : four a b c d = true) :
    ascii a = false := by
  simp [four, inRange] at h
  simp [ascii, inRange]
  omega

theorem lead_four_not_two {a b c d : Nat} (h : four a b c d = true) :
    two a b = false := by
  simp [four, inRange] at h
  simp [two, inRange]
  omega

theorem lead_four_not_three {a b c d : Nat} (h : four a b c d = true) :
    three a b c = false := by
  simp [four, inRange] at h
  simp [three, inRange]
  omega

theorem grammar_complete (input : List Nat) (h : Grammar input) :
    valid input = true := by
  induction h with
  | empty => rw [valid.eq_def]
  | one shape _ ih => rw [valid.eq_def]; simp [shape, ih]
  | two shape _ ih => rw [valid.eq_def]; simp [shape, lead_two_not_ascii shape, ih]
  | three shape _ ih => rw [valid.eq_def]; simp [shape, lead_three_not_ascii shape, lead_three_not_two shape, ih]
  | four shape _ ih => rw [valid.eq_def]; simp [shape, lead_four_not_ascii shape, lead_four_not_two shape, lead_four_not_three shape, ih]

theorem scanner_sound (input : List Nat) (h : valid input = true) :
    Grammar input := by
  have aux : ∀ n (input : List Nat), input.length ≤ n → valid input = true → Grammar input := by
    intro n
    induction n with
    | zero =>
      intro input bound h
      cases input with
      | nil => exact Grammar.empty
      | cons a rest => simp at bound
    | succ n ih =>
      intro input bound h
      rw [valid.eq_def] at h
      cases input with
      | nil => exact Grammar.empty
      | cons a rest =>
        by_cases h1 : ascii a = true
        · simp [h1] at h
          exact Grammar.one h1 (ih rest (by simp at bound; omega) h)
        · simp [h1] at h
          cases rest with
          | nil => contradiction
          | cons b tail =>
            by_cases h2 : two a b = true
            · simp [h2] at h
              exact Grammar.two h2 (ih tail (by simp at bound; omega) h)
            · simp [h2] at h
              cases tail with
              | nil => contradiction
              | cons c after =>
                by_cases h3 : three a b c = true
                · simp [h3] at h
                  exact Grammar.three h3 (ih after (by simp at bound; omega) h)
                · simp [h3] at h
                  cases after with
                  | nil => contradiction
                  | cons d ending =>
                    simp at h
                    exact Grammar.four h.1 (ih ending (by simp at bound; omega) h.2)
  exact aux input.length input (Nat.le_refl _) h

theorem scanner_iff_grammar (input : List Nat) :
    valid input = true ↔ Grammar input :=
  ⟨scanner_sound input, grammar_complete input⟩

theorem grammar_append {a b : List Nat} (ha : Grammar a) (hb : Grammar b) :
    Grammar (a ++ b) := by
  induction ha with
  | empty => exact hb
  | one h _ ih => exact Grammar.one h ih
  | two h _ ih => exact Grammar.two h ih
  | three h _ ih => exact Grammar.three h ih
  | four h _ ih => exact Grammar.four h ih

theorem valid_append {a b : List Nat} (ha : valid a = true) (hb : valid b = true) :
    valid (a ++ b) = true :=
  grammar_complete _ (grammar_append (scanner_sound a ha) (scanner_sound b hb))

-- Every grammatical byte lies in the actual 8-bit domain, regardless
-- of the mathematical representation of inputs by Nat.
theorem grammar_all_bytes {input : List Nat} (h : Grammar input) :
    ∀ b ∈ input, b ≤ 255 := by
  induction h with
  | empty => simp
  | one shape _ ih =>
    intro x member
    simp [ascii, inRange] at shape
    simp only [List.mem_cons] at member
    rcases member with rfl | tail
    · omega
    · exact ih x tail
  | two shape _ ih =>
    intro x member
    simp [two, continuation, inRange] at shape
    simp only [List.mem_cons] at member
    rcases member with rfl | rfl | tail
    · omega
    · omega
    · exact ih x tail
  | three shape _ ih =>
    intro x member
    simp [three, continuation, inRange] at shape
    simp only [List.mem_cons] at member
    rcases member with rfl | rfl | rfl | tail
    · omega
    · omega
    · omega
    · exact ih x tail
  | four shape _ ih =>
    intro x member
    simp [four, continuation, inRange] at shape
    simp only [List.mem_cons] at member
    rcases member with rfl | rfl | rfl | rfl | tail
    · omega
    · omega
    · omega
    · omega
    · exact ih x tail

inductive Phase where
  | bytes | text
  deriving DecidableEq, Repr

structure Owner where
  id : Nat
  capacity : Nat
  contents : List Nat
  phase : Phase
  deriving DecidableEq, Repr

def fits (o : Owner) : Bool := decide (o.contents.length ≤ o.capacity)

def allBytes (o : Owner) : Bool := o.contents.all fun b => inRange 0 255 b

def validStorage (o : Owner) : Bool := fits o && allBytes o

inductive Outcome where
  | accepted (o : Owner)
  | refused (o : Owner)
  deriving DecidableEq, Repr

def Outcome.owner : Outcome → Owner
  | .accepted o | .refused o => o

-- Check the whole initialized contents before changing the owner typestate.
-- Failure retains the original owner, not a reconstruction or truncation.
def intoText (o : Owner) : Outcome :=
  if o.phase = .bytes && validStorage o && valid o.contents then
    .accepted { o with phase := .text }
  else .refused o

def intoBytes (o : Owner) : Outcome :=
  if o.phase = .text && validStorage o && valid o.contents then
    .accepted { o with phase := .bytes }
  else .refused o

def rawSet (o : Owner) (index byte : Nat) : Outcome :=
  if o.phase = .bytes && validStorage o && index < o.contents.length && byte ≤ 255 then
    .accepted {o with contents := o.contents.set index byte}
  else .refused o

def rawPush (o : Owner) (byte : Nat) : Outcome :=
  if o.phase = .bytes && validStorage o && o.contents.length < o.capacity && byte ≤ 255 then
    .accepted {o with contents := o.contents ++ [byte]}
  else .refused o

-- Observations return the unchanged owner alongside the selected initialized
-- byte, or no observation at an invalid typestate, invalid contents or index.
def textAt (o : Owner) (index : Nat) : Option Nat × Owner :=
  if o.phase = .text && validStorage o && valid o.contents then
    (o.contents[index]?, o)
  else (none, o)

theorem text_success (o newOwner : Owner) (h : intoText o = .accepted newOwner) :
    o.phase = .bytes ∧ validStorage o = true ∧ Grammar o.contents ∧
    newOwner = {o with phase := .text} := by
  unfold intoText at h
  split at h
  · rename_i guard
    simp at guard h
    exact ⟨guard.1.1, guard.1.2, scanner_sound _ guard.2, h.symm⟩
  · contradiction

theorem conversion_failure_identity (o : Owner) (bad : valid o.contents = false) :
    intoText o = .refused o := by simp [intoText, bad]

theorem text_success_storage_frame (o newOwner : Owner) (h : intoText o = .accepted newOwner) :
    newOwner.id = o.id ∧ newOwner.capacity = o.capacity ∧ newOwner.contents = o.contents := by
  rw [(text_success o newOwner h).2.2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem text_round_trip (o newOwner : Owner) (h : intoText o = .accepted newOwner) :
    intoBytes newOwner = .accepted o := by
  obtain ⟨phase, storage, grammar, produced⟩ := text_success o newOwner h
  subst newOwner
  have good := grammar_complete _ grammar
  cases o
  simp [intoBytes, validStorage, fits, allBytes] at storage ⊢
  simp_all [validStorage]

theorem text_accepts_exact_grammar (o : Owner) (phase : o.phase = .bytes)
    (storage : validStorage o = true) (grammar : Grammar o.contents) :
    intoText o = .accepted {o with phase := .text} := by
  simp [intoText,phase,storage,grammar_complete _ grammar]

theorem text_storage_on_all_outcomes (o : Owner) :
    (intoText o).owner.id = o.id ∧
    (intoText o).owner.capacity = o.capacity ∧
    (intoText o).owner.contents = o.contents := by
  unfold intoText
  split <;> exact ⟨rfl,rfl,rfl⟩

theorem bytes_success_exact (o output : Owner) (h : intoBytes o = .accepted output) :
    o.phase = .text ∧ validStorage o = true ∧ Grammar o.contents ∧
    output = {o with phase := .bytes} := by
  unfold intoBytes at h
  split at h
  · rename_i guard
    simp at guard h
    exact ⟨guard.1.1,guard.1.2,scanner_sound _ guard.2,h.symm⟩
  · contradiction

theorem bytes_storage_on_all_outcomes (o : Owner) :
    (intoBytes o).owner.id = o.id ∧
    (intoBytes o).owner.capacity = o.capacity ∧
    (intoBytes o).owner.contents = o.contents := by
  unfold intoBytes
  split <;> exact ⟨rfl,rfl,rfl⟩

theorem raw_write_success_only_bytes (o output : Owner) (index byte : Nat)
    (h : rawSet o index byte = .accepted output) :
    o.phase = .bytes ∧ output.phase = .bytes ∧ output.id = o.id ∧
    output.capacity = o.capacity ∧ output.contents.length = o.contents.length := by
  unfold rawSet at h
  split at h
  · rename_i guard
    simp at guard h
    subst output
    exact ⟨guard.1.1.1,guard.1.1.1,rfl,rfl,List.length_set⟩
  · contradiction

theorem raw_write_text_denied (o : Owner) (h : o.phase = .text) (index byte : Nat) :
    rawSet o index byte = .refused o := by simp [rawSet,h]

theorem raw_push_text_denied (o : Owner) (h : o.phase = .text) (byte : Nat) :
    rawPush o byte = .refused o := by simp [rawPush,h]

theorem raw_push_exact_frame (o output : Owner) (byte : Nat)
    (h : rawPush o byte = .accepted output) :
    o.phase = .bytes ∧ output.phase = .bytes ∧ output.id = o.id ∧
    output.capacity = o.capacity ∧ output.contents = o.contents ++ [byte] := by
  unfold rawPush at h
  split at h
  · rename_i guard
    simp at guard h
    subst output
    exact ⟨guard.1.1.1,guard.1.1.1,rfl,rfl,rfl⟩
  · contradiction

theorem text_read_owner_frame (o : Owner) (index : Nat) :
    (textAt o index).2 = o := by simp [textAt]; split <;> rfl

theorem text_read_success_exact (o : Owner) (index value : Nat)
    (h : (textAt o index).1 = some value) :
    o.phase = .text ∧ validStorage o = true ∧ Grammar o.contents ∧
    o.contents[index]? = some value := by
  unfold textAt at h
  split at h
  · rename_i guard
    simp at guard h
    exact ⟨guard.1.1,guard.1.2,scanner_sound _ guard.2,h⟩
  · contradiction

def Store (n : Nat) := Fin n → Owner

def operate {n : Nat} (store : Store n) (target : Fin n)
    (operation : Owner → Outcome) : Store n :=
  fun i => if i = target then (operation (store i)).owner else store i

theorem peer_owner_frame {n : Nat} (store : Store n) (target peer : Fin n)
    (operation : Owner → Outcome) (distinct : peer ≠ target) :
    operate store target operation peer = store peer := by simp [operate, distinct]

theorem empty_owner_text (id capacity : Nat) :
    intoText {id,capacity,contents := [],phase := .bytes} =
      .accepted {id,capacity,contents := [],phase := .text} := by
  simp [intoText,validStorage,fits,allBytes,valid]

theorem valid_boundary_corpus :
    valid [0,65,127,194,128,223,191,224,160,128,237,159,191,
      239,191,191,240,144,128,128,244,143,191,191] = true := by simp [valid.eq_def, ascii, two, three, four, continuation, inRange]

theorem malformed_boundary_corpus :
    valid [128] = false ∧ valid [192,128] = false ∧ valid [194] = false ∧
    valid [224,159,191] = false ∧ valid [237,160,128] = false ∧
    valid [240,143,191,191] = false ∧ valid [244,144,128,128] = false ∧
    valid [245,128,128,128] = false ∧ valid [225,128] = false ∧
    valid [240,144,128] = false ∧ valid [226,40,161] = false ∧ valid [256] = false := by
  simp [valid.eq_def, ascii, two, three, four, continuation, inRange]

theorem concrete_existing_fixture_valid :
    valid [65,194,128,224,160,128,244,143,191,191] = true ∧
    valid [237,160,128] = false := by simp [valid.eq_def, ascii, two, three, four, continuation, inRange]

-- Matches the actual source String fixture's initialized ASCII, cent,
-- Euro and smiling face bytes, then its malformed raw-byte append.
def stringFixtureBytes : List Nat := [65,194,162,226,130,172,240,159,152,128]

theorem concrete_string_fixture_valid :
    valid stringFixtureBytes = true ∧ valid (stringFixtureBytes ++ [255]) = false := by
  simp [stringFixtureBytes, valid.eq_def, ascii, two, three, four, continuation, inRange]

theorem concrete_string_fixture_transition :
    let byteOwner : Owner := {id := 7, capacity := 1048576, contents := stringFixtureBytes, phase := .bytes}
    let textOwner := {byteOwner with phase := .text}
    let malformed := {byteOwner with contents := stringFixtureBytes ++ [255]}
    intoText byteOwner = .accepted textOwner ∧
    intoBytes textOwner = .accepted byteOwner ∧
    rawPush byteOwner 255 = .accepted malformed ∧
    intoText malformed = .refused malformed := by
  simp [intoText, intoBytes, rawPush, validStorage, fits, allBytes,
    stringFixtureBytes, valid.eq_def, ascii, two, three, four, continuation, inRange]

end Utf8OwnerModel
#print axioms Utf8OwnerModel.lead_two_not_ascii
#print axioms Utf8OwnerModel.lead_three_not_ascii
#print axioms Utf8OwnerModel.lead_three_not_two
#print axioms Utf8OwnerModel.lead_four_not_ascii
#print axioms Utf8OwnerModel.lead_four_not_two
#print axioms Utf8OwnerModel.lead_four_not_three
#print axioms Utf8OwnerModel.grammar_complete
#print axioms Utf8OwnerModel.scanner_sound
#print axioms Utf8OwnerModel.scanner_iff_grammar
#print axioms Utf8OwnerModel.grammar_append
#print axioms Utf8OwnerModel.valid_append
#print axioms Utf8OwnerModel.text_success
#print axioms Utf8OwnerModel.conversion_failure_identity
#print axioms Utf8OwnerModel.text_success_storage_frame
#print axioms Utf8OwnerModel.text_round_trip
#print axioms Utf8OwnerModel.raw_write_text_denied
#print axioms Utf8OwnerModel.text_read_owner_frame
#print axioms Utf8OwnerModel.text_read_success_exact
#print axioms Utf8OwnerModel.peer_owner_frame
#print axioms Utf8OwnerModel.empty_owner_text
#print axioms Utf8OwnerModel.valid_boundary_corpus
#print axioms Utf8OwnerModel.malformed_boundary_corpus
#print axioms Utf8OwnerModel.concrete_existing_fixture_valid
#print axioms Utf8OwnerModel.text_accepts_exact_grammar
#print axioms Utf8OwnerModel.text_storage_on_all_outcomes
#print axioms Utf8OwnerModel.bytes_success_exact
#print axioms Utf8OwnerModel.bytes_storage_on_all_outcomes
#print axioms Utf8OwnerModel.raw_write_success_only_bytes
#print axioms Utf8OwnerModel.grammar_all_bytes
#print axioms Utf8OwnerModel.raw_push_text_denied
#print axioms Utf8OwnerModel.raw_push_exact_frame
#print axioms Utf8OwnerModel.concrete_string_fixture_valid
#print axioms Utf8OwnerModel.concrete_string_fixture_transition
