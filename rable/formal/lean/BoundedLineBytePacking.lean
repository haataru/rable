import Lean

/-! Independent mathematical little-endian base-256 packing for a bounded
line's two words. Decimal parsing and host I/O are outside this model.
Digits are natural octets with an explicit range hypothesis. -/
namespace BoundedLineBytePacking

def Octets (xs : List Nat) : Prop := ∀ b ∈ xs, b < 256

def pack : List Nat → Nat
  | [] => 0
  | b :: rest => b + 256 * pack rest

def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, word => word % 256 :: unpack n (word / 256)

theorem pack_bound (xs : List Nat) (h : Octets xs) :
    pack xs < 256 ^ xs.length := by
  induction xs with
  | nil => simp [pack]
  | cons b rest ih =>
    have hb : b < 256 := h b (by simp)
    have ht : Octets rest := fun a ha => h a (by simp [ha])
    have hr := ih ht
    simp only [pack, List.length_cons, Nat.pow_succ]
    omega

theorem pack_append (xs ys : List Nat) :
    pack (xs ++ ys) = pack xs + 256 ^ xs.length * pack ys := by
  induction xs with
  | nil => simp [pack]
  | cons b rest ih =>
    simp [pack, ih, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc,
      Nat.add_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.add_mul]

theorem unpack_length (n word : Nat) : (unpack n word).length = n := by
  induction n generalizing word with
  | zero => rfl
  | succ n ih => simp [unpack, ih]

theorem unpack_octets (n word : Nat) : Octets (unpack n word) := by
  induction n generalizing word with
  | zero => simp [unpack, Octets]
  | succ n ih =>
    intro d hd
    simp only [unpack, List.mem_cons] at hd
    rcases hd with hd | hd
    · subst d
      exact Nat.mod_lt _ (by decide)
    · exact ih _ d hd

theorem unpack_pack (xs : List Nat) (h : Octets xs) :
    unpack xs.length (pack xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    have hb : b < 256 := h b (by simp)
    have ht : Octets rest := fun a ha => h a (by simp [ha])
    simp [pack, unpack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb,
      Nat.add_mul_div_left, Nat.div_eq_of_lt hb, ih ht]

theorem pack_zeros (n : Nat) : pack (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, pack, ih]

theorem append_octet (xs : List Nat) (b : Nat) :
    pack (xs ++ [b]) = pack xs + 256 ^ xs.length * b := by
  rw [pack_append]
  simp [pack]

theorem pack_unpack (n word : Nat) (hw : word < 256 ^ n) :
    pack (unpack n word) = word := by
  induction n generalizing word with
  | zero =>
    simp at hw
    simp [pack, unpack]
    omega
  | succ n ih =>
    have hd : word / 256 < 256 ^ n :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.pow_succ] using hw)
    simp only [unpack, pack, ih _ hd, Nat.mod_add_div]

def pad (n : Nat) (xs : List Nat) : List Nat :=
  xs ++ List.replicate (n - xs.length) 0

theorem unpack_pad (n : Nat) (xs : List Nat)
    (hlen : xs.length ≤ n) (h : Octets xs) :
    unpack n (pack xs) = pad n xs := by
  have hp : Octets (pad n xs) := by
    intro b hb
    simp only [pad, List.mem_append] at hb
    rcases hb with hb | hb
    · exact h b hb
    · have he := (List.mem_replicate.mp hb).2
      subst b
      decide
  have hl : (pad n xs).length = n := by simp [pad]; omega
  have hv : pack (pad n xs) = pack xs := by
    simp [pad, pack_append, pack_zeros]
  simpa only [hl, hv] using unpack_pack (pad n xs) hp

structure LineWords where
  lo : Nat
  hi : Nat
  used : Nat
  deriving DecidableEq, Repr

def encodeLine (raw : List Nat) : LineWords :=
  ⟨pack (raw.take 8), pack ((raw.drop 8).take 8), min 17 raw.length⟩

def decodeLine (line : LineWords) : List Nat :=
  unpack 8 line.lo ++ unpack 8 line.hi

theorem line_word_bounds (xs : List Nat) (h : Octets xs) :
    (encodeLine xs).lo < 2 ^ 64 ∧ (encodeLine xs).hi < 2 ^ 64 := by
  have h₁ : Octets (xs.take 8) :=
    fun a ha => h a (List.mem_of_mem_take ha)
  have h₂ : Octets ((xs.drop 8).take 8) :=
    fun a ha => h a (List.mem_of_mem_drop (List.mem_of_mem_take ha))
  have b₁ := pack_bound _ h₁
  have b₂ := pack_bound _ h₂
  have l₁ : (xs.take 8).length ≤ 8 := by simp; omega
  have l₂ : ((xs.drop 8).take 8).length ≤ 8 := by simp; omega
  have w : 256 ^ 8 = 2 ^ 64 := by decide
  exact ⟨by
    simp only [encodeLine]
    rw [← w]
    exact Nat.lt_of_lt_of_le b₁ (Nat.pow_le_pow_right (by decide) l₁),
    by
    simp only [encodeLine]
    rw [← w]
    exact Nat.lt_of_lt_of_le b₂ (Nat.pow_le_pow_right (by decide) l₂)⟩

theorem decode_line_exact (raw : List Nat) (h : Octets raw) :
    decodeLine (encodeLine raw) = pad 16 (raw.take 16) := by
  have h₁ : Octets (raw.take 8) :=
    fun a ha => h a (List.mem_of_mem_take ha)
  have h₂ : Octets ((raw.drop 8).take 8) :=
    fun a ha => h a (List.mem_of_mem_drop (List.mem_of_mem_take ha))
  simp only [decodeLine, encodeLine]
  rw [unpack_pad 8 _ (by simp; omega) h₁, unpack_pad 8 _ (by simp; omega) h₂]
  by_cases hs : raw.length ≤ 8
  · have hs16 : raw.length ≤ 16 := by omega
    rw [List.take_of_length_le hs, List.drop_of_length_le hs, List.take_of_length_le hs16]
    simp only [List.take_nil, pad, List.length_nil, Nat.sub_zero, List.nil_append,
      List.append_assoc, List.replicate_append_replicate]
    congr 2
    omega
  · have hlen : (raw.take 8).length = 8 := by simp; omega
    have split : raw.take 8 ++ (raw.drop 8).take 8 = raw.take 16 := by
      simpa [List.take_take, List.drop_take] using List.take_append_drop 8 (raw.take 16)
    simp only [pad, hlen, Nat.sub_self, List.replicate_zero, List.append_nil]
    rw [← List.append_assoc, split]
    congr 2
    simp only [List.length_take, List.length_drop]
    omega

-- A packed incremental append uses the currently empty higher digit.
-- Once the prefix is full, preserve both words and set the overflow sentinel.
def appendLine (line : LineWords) (b : Nat) : LineWords :=
  if line.used < 8 then
    ⟨line.lo + 256 ^ line.used * b, line.hi, line.used + 1⟩
  else if line.used < 16 then
    ⟨line.lo, line.hi + 256 ^ (line.used - 8) * b, line.used + 1⟩
  else
    ⟨line.lo, line.hi, 17⟩

theorem append_line_exact (raw : List Nat) (b : Nat) :
    appendLine (encodeLine raw) b = encodeLine (raw ++ [b]) := by
  by_cases h₈ : raw.length < 8
  · have h₈' : (raw ++ [b]).length ≤ 8 := by simp; omega
    have hu : min 17 raw.length = raw.length := by omega
    have hu' : min 17 (raw ++ [b]).length = raw.length + 1 := by simp; omega
    have h₈le : raw.length ≤ 8 := by omega
    simp [appendLine, encodeLine, hu, hu', h₈,
      List.take_of_length_le h₈le, List.take_of_length_le h₈',
      List.drop_of_length_le h₈le, List.drop_of_length_le h₈', append_octet] <;> omega
  · have h₈le : 8 ≤ raw.length := by omega
    have hlo := List.take_append_of_le_length (l₁ := raw) (l₂ := [b]) h₈le
    have hdrop := List.drop_append_of_le_length (l₁ := raw) (l₂ := [b]) h₈le
    by_cases h₁₆ : raw.length < 16
    · have htail : (raw.drop 8).length ≤ 8 := by simp; omega
      have htail' : (raw.drop 8 ++ [b]).length ≤ 8 := by simp; omega
      have hu : min 17 raw.length = raw.length := by omega
      have hu' : min 17 (raw ++ [b]).length = raw.length + 1 := by simp; omega
      simp [appendLine, encodeLine, hu, hu', h₈, h₁₆, hlo, hdrop,
        List.take_of_length_le htail, List.take_of_length_le htail', append_octet] <;> omega
    · have htail : 8 ≤ (raw.drop 8).length := by simp; omega
      have hhi := List.take_append_of_le_length (l₁ := raw.drop 8) (l₂ := [b]) htail
      have hu₈ : ¬min 17 raw.length < 8 := by omega
      have hu₁₆ : ¬min 17 raw.length < 16 := by omega
      have hu' : min 17 (raw ++ [b]).length = 17 := by simp; omega
      simp [appendLine, encodeLine, hu', hu₈, hu₁₆, hlo, hdrop, hhi] <;> omega

theorem append_preserves_word_bounds (raw : List Nat) (b : Nat)
    (h : Octets raw) (hb : b < 256) :
    (appendLine (encodeLine raw) b).lo < 2 ^ 64 ∧
    (appendLine (encodeLine raw) b).hi < 2 ^ 64 := by
  rw [append_line_exact]
  apply line_word_bounds
  intro x hx
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | hx
  · exact h x hx
  · simpa only [hx] using hb

theorem line_active_prefix (raw : List Nat) (h : Octets raw) :
    (decodeLine (encodeLine raw)).take (min 16 raw.length) = raw.take 16 := by
  rw [decode_line_exact raw h]
  have hl : (raw.take 16).length = min 16 raw.length := List.length_take
  rw [← hl]
  simp [pad, List.take_append_of_le_length, List.take_of_length_le]

theorem line_inactive_padding (raw : List Nat) (h : Octets raw) :
    (decodeLine (encodeLine raw)).drop (min 16 raw.length) =
      List.replicate (16 - min 16 raw.length) 0 := by
  rw [decode_line_exact raw h]
  have hl : (raw.take 16).length = min 16 raw.length := List.length_take
  rw [← hl]
  unfold pad
  simp

theorem overflow_preserves_words (raw : List Nat) (b : Nat) (h : 16 ≤ raw.length) :
    appendLine (encodeLine raw) b =
      ⟨(encodeLine raw).lo, (encodeLine raw).hi, 17⟩ := by
  have h₈ : ¬(encodeLine raw).used < 8 := by simp [encodeLine]; omega
  have h₁₆ : ¬(encodeLine raw).used < 16 := by simp [encodeLine]; omega
  simp [appendLine, h₈, h₁₆]

-- Terminal events operate on a bounded prefix. LF never consumes a stored
-- byte; EOF distinguishes empty/nonempty; a 17th non-LF byte selects overflow.
inductive Terminal where
  | lf | partialEof | emptyEof | overlong | error
  deriving DecidableEq, Repr

def eofKind (line : LineWords) : Terminal :=
  if line.used = 0 then Terminal.emptyEof else Terminal.partialEof

def nextKind (line : LineWords) (b : Nat) : Option Terminal :=
  if b = 10 then some Terminal.lf
  else if line.used = 16 then some Terminal.overlong
  else none

theorem eof_exact (raw : List Nat) :
    eofKind (encodeLine raw) = (if raw = [] then Terminal.emptyEof else Terminal.partialEof) := by
  cases raw <;> simp [eofKind, encodeLine] <;> omega

theorem next_full_boundary (raw : List Nat) (h : raw.length = 16) :
    nextKind (encodeLine raw) 10 = some Terminal.lf ∧
    (∀ b, b ≠ 10 → nextKind (encodeLine raw) b = some Terminal.overlong) ∧
    eofKind (encodeLine raw) = Terminal.partialEof := by
  constructor
  · simp [nextKind]
  · constructor
    · intro b hb
      simp [nextKind, encodeLine, h, hb] <;> decide
    · simp [eofKind, encodeLine, h] <;> decide

theorem next_short_prefix (raw : List Nat) (h : raw.length < 16) (b : Nat) (hb : b ≠ 10) :
    nextKind (encodeLine raw) b = none := by
  have hu : min 17 raw.length ≠ 16 := by omega
  simp [nextKind, encodeLine, hb, hu]

theorem fold_append_exact (raw suffix : List Nat) :
    suffix.foldl appendLine (encodeLine raw) = encodeLine (raw ++ suffix) := by
  induction suffix generalizing raw with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons, append_line_exact, ih, List.append_assoc, List.singleton_append]

theorem decode_line_length (line : LineWords) : (decodeLine line).length = 16 := by
  simp [decodeLine, unpack_length]

theorem reencode_words (line : LineWords) (hlo : line.lo < 2 ^ 64) (hhi : line.hi < 2 ^ 64) :
    encodeLine (decodeLine line) = ⟨line.lo, line.hi, 16⟩ := by
  have w : 256 ^ 8 = 2 ^ 64 := by decide
  have l : (unpack 8 line.lo).length = 8 := unpack_length 8 line.lo
  have r : (unpack 8 line.hi).length = 8 := unpack_length 8 line.hi
  have h₁ := pack_unpack 8 line.lo (by rwa [w])
  have h₂ := pack_unpack 8 line.hi (by rwa [w])
  have a : (unpack 8 line.lo ++ unpack 8 line.hi).take 8 = unpack 8 line.lo := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have b : (unpack 8 line.lo ++ unpack 8 line.hi).drop 8 = unpack 8 line.hi := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]
    simp
  simp [encodeLine, decodeLine, a, b, l, r, List.take_of_length_le, h₁, h₂] <;> decide

-- Stored used remains in 0..16 even when the helper receives sentinel 17.
def storedUsed (line : LineWords) : Nat := min 16 line.used

theorem stored_used_exact (raw : List Nat) :
    storedUsed (encodeLine raw) = min 16 raw.length := by
  simp only [storedUsed, encodeLine]
  omega

theorem overflow_sentinel_exact (raw : List Nat) :
    (encodeLine raw).used = 17 ↔ 16 < raw.length := by
  simp only [encodeLine]
  omega

theorem seventeenth_non_lf (raw : List Nat) (h : raw.length = 16) (b : Nat) (hb : b ≠ 10) :
    nextKind (encodeLine raw) b = some Terminal.overlong ∧
    appendLine (encodeLine raw) b =
      ⟨(encodeLine raw).lo, (encodeLine raw).hi, 17⟩ ∧
    storedUsed (appendLine (encodeLine raw) b) = 16 := by
  refine ⟨(next_full_boundary raw h).2.1 b hb, ?_, ?_⟩
  · exact overflow_preserves_words raw b (by omega)
  · rw [append_line_exact, stored_used_exact]
    simp [h] <;> decide

inductive ReadResponse where
  | data (b : Nat)
  | eof
  | error

-- The event state is returned to the caller. A terminal result stops reads;
-- the caller can project storedUsed separately from the helper's sentinel.
def readStep (line : LineWords) (response : ReadResponse) : LineWords × Option Terminal :=
  match response with
  | .eof => (line, some (eofKind line))
  | .error => (line, some Terminal.error)
  | .data b =>
    if b = 10 then (line, some Terminal.lf)
    else (appendLine line b, nextKind line b)

theorem read_terminal_keeps_prefix (line : LineWords) :
    readStep line .eof = (line, some (eofKind line)) ∧
    readStep line .error = (line, some Terminal.error) ∧
    readStep line (.data 10) = (line, some Terminal.lf) := by
  simp [readStep]

theorem read_non_lf_exact (raw : List Nat) (h : raw.length ≤ 16) (b : Nat) (hb : b ≠ 10) :
    readStep (encodeLine raw) (.data b) =
      (encodeLine (raw ++ [b]), if raw.length = 16 then some Terminal.overlong else none) := by
  have hu : min 17 raw.length = raw.length := by omega
  simp only [readStep, if_neg hb, append_line_exact]
  simp [nextKind, encodeLine, hb, hu]

-- Any nonterminal data response advances the bounded prefix by exactly one.
-- Therefore at most sixteen such responses can occur before a subsequent
-- response must be terminal; the actual I/O attempt budget is seventeen.
theorem nonterminal_advances (raw : List Nat) (h : raw.length ≤ 16)
    (b : Nat) (hn : (readStep (encodeLine raw) (.data b)).2 = none) :
    raw.length < 16 ∧ b ≠ 10 ∧
    (readStep (encodeLine raw) (.data b)).1.used = raw.length + 1 := by
  have hb : b ≠ 10 := by
    intro he
    subst b
    simp [readStep] at hn
  have hs : raw.length ≠ 16 := by
    intro he
    rw [read_non_lf_exact raw h b hb, if_pos he] at hn
    contradiction
  have hshort : raw.length < 16 := by omega
  refine ⟨hshort, hb, ?_⟩
  rw [read_non_lf_exact raw h b hb]
  simp [encodeLine]
  omega

def continues : LineWords → List ReadResponse → Prop
  | _, [] => True
  | line, r :: rest =>
    (readStep line r).2 = none ∧ continues (readStep line r).1 rest

theorem continuing_attempts_bound (raw : List Nat) (reads : List ReadResponse)
    (h : raw.length ≤ 16) (hc : continues (encodeLine raw) reads) :
    raw.length + reads.length ≤ 16 := by
  induction reads generalizing raw with
  | nil => simpa
  | cons response rest ih =>
    simp only [continues] at hc
    cases response with
    | eof => simp [readStep] at hc
    | error => simp [readStep] at hc
    | data b =>
      obtain ⟨hs, hb, _⟩ := nonterminal_advances raw h b hc.1
      have ht : (raw ++ [b]).length ≤ 16 := by simp; omega
      have hn : continues (encodeLine (raw ++ [b])) rest := by
        simpa only [read_non_lf_exact raw h b hb] using hc.2
      have hi := ih (raw ++ [b]) ht hn
      simp only [List.length_append, List.length_cons, List.length_nil] at hi ⊢
      omega

-- Starting with the empty prefix, a seventeenth completed response
-- cannot continue: either an earlier response terminated or this one does.
theorem seventeen_cannot_continue (reads : List ReadResponse) (h : reads.length = 17) :
    ¬continues (encodeLine []) reads := by
  intro hc
  have hb := continuing_attempts_bound [] reads (by decide) hc
  simp [h] at hb

end BoundedLineBytePacking

#print axioms BoundedLineBytePacking.pack_bound
#print axioms BoundedLineBytePacking.pack_append
#print axioms BoundedLineBytePacking.unpack_length
#print axioms BoundedLineBytePacking.unpack_octets
#print axioms BoundedLineBytePacking.unpack_pack
#print axioms BoundedLineBytePacking.pack_zeros
#print axioms BoundedLineBytePacking.append_octet
#print axioms BoundedLineBytePacking.pack_unpack
#print axioms BoundedLineBytePacking.unpack_pad
#print axioms BoundedLineBytePacking.line_word_bounds
#print axioms BoundedLineBytePacking.decode_line_exact
#print axioms BoundedLineBytePacking.append_line_exact
#print axioms BoundedLineBytePacking.append_preserves_word_bounds
#print axioms BoundedLineBytePacking.line_active_prefix
#print axioms BoundedLineBytePacking.line_inactive_padding
#print axioms BoundedLineBytePacking.overflow_preserves_words
#print axioms BoundedLineBytePacking.eof_exact
#print axioms BoundedLineBytePacking.next_full_boundary
#print axioms BoundedLineBytePacking.next_short_prefix
#print axioms BoundedLineBytePacking.fold_append_exact
#print axioms BoundedLineBytePacking.decode_line_length
#print axioms BoundedLineBytePacking.reencode_words
#print axioms BoundedLineBytePacking.stored_used_exact
#print axioms BoundedLineBytePacking.overflow_sentinel_exact
#print axioms BoundedLineBytePacking.seventeenth_non_lf
#print axioms BoundedLineBytePacking.read_terminal_keeps_prefix
#print axioms BoundedLineBytePacking.read_non_lf_exact
#print axioms BoundedLineBytePacking.nonterminal_advances
#print axioms BoundedLineBytePacking.continuing_attempts_bound
#print axioms BoundedLineBytePacking.seventeen_cannot_continue
