import Lean

/-! Independent mathematical relation for one abstract read, an optional
pure byte transform, and at most one abstract write. A completed input
or output operation is a supplied observation. No syscall, machine, ABI,
liveness, or compiler semantics is defined in this model. -/
namespace PureByteObservation

abbrev Byte := Fin 256

inductive ReadOutcome where
  | data (byte : Byte)
  | eof
  | error
  deriving DecidableEq, Repr

inductive WriteOutcome where
  | accepted
  | failed
  deriving DecidableEq, Repr

inductive Result where
  | ok
  | eof
  | readError
  | writeError
  deriving DecidableEq, Repr

-- A write event records the attempted byte and its outcome. An accepted
-- event delivers a byte; a failed event remains distinguishable from no
-- write event at all.
inductive Event where
  | read (outcome : ReadOutcome)
  | write (byte : Byte) (outcome : WriteOutcome)
  deriving DecidableEq, Repr

structure Observation where
  trace : List Event
  result : Result
  deriving DecidableEq, Repr

def delivered : List Event → List Byte
  | [] => []
  | .write b .accepted :: rest => b :: delivered rest
  | _ :: rest => delivered rest

def attempts : List Event → List Byte
  | [] => []
  | .write b _ :: rest => b :: attempts rest
  | .read _ :: rest => attempts rest

-- The write outcome is irrelevant if reading did not produce data.
def transform (f : Byte → Byte) (input : ReadOutcome) (output : WriteOutcome) :
    Observation :=
  match input with
  | .eof => ⟨[.read .eof], .eof⟩
  | .error => ⟨[.read .error], .readError⟩
  | .data b =>
    let mapped := f b
    let result := match output with
      | .accepted => Result.ok
      | .failed => Result.writeError
    ⟨[.read (.data b), .write mapped output], result⟩

-- Independent relational contract, expressed without evaluating f.
-- The supplied pure relation may initially be nondeterministic; each
-- successful branch explicitly binds the same transformed byte to the
-- exact attempted write and result. Nondata branches do not use it.
inductive Spec (R : Byte → Byte → Prop) :
    ReadOutcome → WriteOutcome → Observation → Prop where
  | accepted (b mapped : Byte) (correct : R b mapped) :
      Spec R (.data b) .accepted
        ⟨[.read (.data b), .write mapped .accepted], .ok⟩
  | failed (b mapped : Byte) (correct : R b mapped) :
      Spec R (.data b) .failed
        ⟨[.read (.data b), .write mapped .failed], .writeError⟩
  | eof (output : WriteOutcome) :
      Spec R .eof output ⟨[.read .eof], .eof⟩
  | error (output : WriteOutcome) :
      Spec R .error output ⟨[.read .error], .readError⟩

theorem transform_sound (f : Byte → Byte) (R : Byte → Byte → Prop)
    (correct : ∀ b, R b (f b)) (i : ReadOutcome) (o : WriteOutcome) :
    Spec R i o (transform f i o) := by
  cases i with
  | data b =>
    cases o with
    | accepted => exact .accepted b (f b) (correct b)
    | failed => exact .failed b (f b) (correct b)
  | eof => exact .eof o
  | error => exact .error o

-- If the independently specified pure relation is single-valued, every
-- observation admitted by it is exactly the one produced by f.
theorem transform_complete (f : Byte → Byte) (R : Byte → Byte → Prop)
    (unique : ∀ b mapped, R b mapped → mapped = f b)
    {i : ReadOutcome} {o : WriteOutcome} {observed : Observation}
    (h : Spec R i o observed) :
    observed = transform f i o := by
  cases h with
  | accepted b mapped correct => simp [transform, unique b mapped correct]
  | failed b mapped correct => simp [transform, unique b mapped correct]
  | eof => rfl
  | error => rfl

theorem exact_composition (f : Byte → Byte) (R : Byte → Byte → Prop)
    (correct : ∀ b, R b (f b))
    (unique : ∀ b mapped, R b mapped → mapped = f b)
    (i : ReadOutcome) (o : WriteOutcome) (observed : Observation) :
    Spec R i o observed ↔ observed = transform f i o := by
  constructor
  · exact transform_complete f R unique
  · intro eq
    rw [eq]
    exact transform_sound f R correct i o

theorem deterministic (R : Byte → Byte → Prop)
    (functional : ∀ b x y, R b x → R b y → x = y)
    {i : ReadOutcome} {o : WriteOutcome} {x y : Observation}
    (hx : Spec R i o x) (hy : Spec R i o y) :
    x = y := by
  cases hx with
  | accepted b mapped correct =>
    cases hy with
    | accepted _ mapped' correct' => simp [functional b mapped mapped' correct correct']
  | failed b mapped correct =>
    cases hy with
    | failed _ mapped' correct' => simp [functional b mapped mapped' correct correct']
  | eof => cases hy; rfl
  | error => cases hy; rfl

theorem attempted_exact (f : Byte → Byte) (i : ReadOutcome) (o : WriteOutcome) :
    attempts (transform f i o).trace =
      match i with | .data b => [f b] | _ => [] := by
  cases i <;> cases o <;> rfl

theorem delivered_exact (f : Byte → Byte) (i : ReadOutcome) (o : WriteOutcome) :
    delivered (transform f i o).trace =
      match i, o with | .data b, .accepted => [f b] | _, _ => [] := by
  cases i <;> cases o <;> rfl

theorem write_failure_distinct (f : Byte → Byte) (b : Byte) :
    let obs := transform f (.data b) .failed
    obs.result = .writeError ∧ attempts obs.trace = [f b] ∧ delivered obs.trace = [] := by
  simp [transform, attempts, delivered]

theorem no_write_without_data (f : Byte → Byte) (i : ReadOutcome)
    (o : WriteOutcome) (h : ∀ b, i ≠ .data b) :
    attempts (transform f i o).trace = [] ∧ delivered (transform f i o).trace = [] := by
  cases i with
  | data b => exact False.elim (h b rfl)
  | eof => simp [transform, attempts, delivered]
  | error => simp [transform, attempts, delivered]

theorem nondata_independent (f g : Byte → Byte) (i : ReadOutcome)
    (o p : WriteOutcome) (h : ∀ b, i ≠ .data b) :
    transform f i o = transform g i p := by
  cases i with
  | data b => exact False.elim (h b rfl)
  | eof => rfl
  | error => rfl

-- Local agreement on the actually supplied byte suffices; no claim about
-- unobserved values is needed to relate two completed traces.
theorem local_congruence (f g : Byte → Byte) (i : ReadOutcome)
    (o : WriteOutcome) (equal : ∀ b, i = .data b → f b = g b) :
    transform f i o = transform g i o := by
  cases i with
  | data b => simp [transform, equal b rfl]
  | eof => rfl
  | error => rfl

theorem trace_bound (f : Byte → Byte) (i : ReadOutcome) (o : WriteOutcome) :
    (transform f i o).trace.length ≤ 2 := by
  cases i <;> cases o <;> simp [transform]

-- A concrete finite-domain example is ASCII uppercase, using the two
-- implications of the source contract. Unlike a test-derived table,
-- these branch constraints characterize a unique byte for every input.
def uppercase (b : Byte) : Byte :=
  if 97 ≤ b.val ∧ b.val ≤ 122 then
    ⟨b.val - 32, by have h := b.isLt; omega⟩
  else b

def asciiSpec (b mapped : Byte) : Prop :=
  (b.val < 97 ∨ 122 < b.val ∨ mapped.val = b.val - 32) ∧
  ((97 ≤ b.val ∧ b.val ≤ 122) ∨ mapped = b)

theorem uppercase_sound (b : Byte) : asciiSpec b (uppercase b) := by
  unfold uppercase asciiSpec
  split <;> simp_all <;> omega

theorem uppercase_unique (b mapped : Byte) (h : asciiSpec b mapped) :
    mapped = uppercase b := by
  unfold uppercase
  unfold asciiSpec at h
  split
  · apply Fin.ext
    simp
    omega
  · exact h.2.resolve_left (by assumption)

theorem uppercase_io_exact (i : ReadOutcome) (o : WriteOutcome) (observed : Observation) :
    Spec asciiSpec i o observed ↔ observed = transform uppercase i o :=
  exact_composition uppercase asciiSpec uppercase_sound uppercase_unique i o observed

-- A proof for one exact known argument. The relation is independent of
-- the implementation whose literal call is being replaced.
structure ExactLiteralResult (R : Byte → Byte → Prop) (input : Byte) where
  value : Byte
  evidence : R input value

-- In this conceptual admission model absence of evidence returns no
-- admitted context observation. This is not a runtime read/write outcome.
def admitLiteral {A : Type} {R : Byte → Byte → Prop} {input : Byte}
    (proof : Option (ExactLiteralResult R input)) (context : Byte → A) : Option A :=
  proof.map (fun p => context p.value)

theorem exact_literal_unique {R : Byte → Byte → Prop} {input : Byte}
    (functional : ∀ b x y, R b x → R b y → x = y)
    (a b : ExactLiteralResult R input) :
    a.value = b.value :=
  functional input a.value b.value a.evidence b.evidence

-- This is contextual substitution in any deterministic pure context,
-- including one that produces an entire abstract outcome and trace.
theorem substitute_literal {A : Type} (f : Byte → Byte)
    {R : Byte → Byte → Prop} {input : Byte}
    (correct : ∀ b, R b (f b))
    (functional : ∀ b x y, R b x → R b y → x = y)
    (proof : ExactLiteralResult R input) (context : Byte → A) :
    context proof.value = context (f input) := by
  rw [functional input proof.value (f input) proof.evidence (correct input)]

theorem admission_exact {A : Type} (f : Byte → Byte)
    {R : Byte → Byte → Prop} {input : Byte}
    (correct : ∀ b, R b (f b))
    (functional : ∀ b x y, R b x → R b y → x = y)
    (proof : ExactLiteralResult R input) (context : Byte → A) :
    admitLiteral (some proof) context = some (context (f input)) := by
  simp [admitLiteral, substitute_literal f correct functional proof context]

theorem admission_missing {A : Type} (R : Byte → Byte → Prop) (input : Byte)
    (context : Byte → A) :
    admitLiteral (none : Option (ExactLiteralResult R input)) context = none := rfl

theorem admission_none_iff {A : Type} {R : Byte → Byte → Prop} {input : Byte}
    (proof : Option (ExactLiteralResult R input)) (context : Byte → A) :
    admitLiteral proof context = none ↔ proof = none := by
  cases proof <;> simp [admitLiteral]

theorem admission_composition {A B : Type} {R : Byte → Byte → Prop} {input : Byte}
    (proof : Option (ExactLiteralResult R input)) (inner : Byte → A) (outer : A → B) :
    admitLiteral proof (fun result => outer (inner result)) =
      (admitLiteral proof inner).map outer := by
  cases proof <;> rfl

-- Closed literal-only writer. It has no read event by construction;
-- the single write outcome is an independently supplied observation.
def literalWrite (value : Byte) (output : WriteOutcome) : Observation :=
  ⟨[.write value output], match output with
    | .accepted => .ok
    | .failed => .writeError⟩

theorem folded_writer_exact (f : Byte → Byte)
    {R : Byte → Byte → Prop} {input : Byte}
    (correct : ∀ b, R b (f b))
    (functional : ∀ b x y, R b x → R b y → x = y)
    (proof : ExactLiteralResult R input) (output : WriteOutcome) :
    admitLiteral (some proof) (fun value => literalWrite value output) =
      some (literalWrite (f input) output) :=
  admission_exact f correct functional proof (fun value => literalWrite value output)

-- Local substitution also preserves a full read/write observation if
-- that input is known to be exactly the literal; it does not license
-- folding an arbitrary runtime input.
theorem folded_known_read_exact (f : Byte → Byte)
    {R : Byte → Byte → Prop} {input : Byte}
    (correct : ∀ b, R b (f b))
    (functional : ∀ b x y, R b x → R b y → x = y)
    (proof : ExactLiteralResult R input) (i : ReadOutcome) (o : WriteOutcome)
    (known : i = .data input ∨ i = .eof ∨ i = .error) :
    admitLiteral (some proof) (fun value => transform (fun _ => value) i o) =
      some (transform f i o) := by
  rcases known with eq | eq | eq <;> subst i
  · have h := functional input proof.value (f input) proof.evidence (correct input)
    cases o <;> simp [admitLiteral, transform, h]
  · rfl
  · rfl

-- These projections expose only admitted events, not execution on an
-- unadmitted program. None stays absent rather than pretending to be EOF.
def admittedAttempts (o : Option Observation) : List Byte :=
  o.map (fun x => attempts x.trace) |>.getD []

def admittedDelivered (o : Option Observation) : List Byte :=
  o.map (fun x => delivered x.trace) |>.getD []

theorem missing_proof_no_admitted_output (R : Byte → Byte → Prop) (input : Byte)
    (context : Byte → Observation) :
    let obs := admitLiteral (none : Option (ExactLiteralResult R input)) context
    obs = none ∧ admittedAttempts obs = [] ∧ admittedDelivered obs = [] := by
  simp [admitLiteral, admittedAttempts, admittedDelivered]

end PureByteObservation

#print axioms PureByteObservation.transform_sound
#print axioms PureByteObservation.transform_complete
#print axioms PureByteObservation.exact_composition
#print axioms PureByteObservation.deterministic
#print axioms PureByteObservation.attempted_exact
#print axioms PureByteObservation.delivered_exact
#print axioms PureByteObservation.write_failure_distinct
#print axioms PureByteObservation.no_write_without_data
#print axioms PureByteObservation.nondata_independent
#print axioms PureByteObservation.local_congruence
#print axioms PureByteObservation.trace_bound
#print axioms PureByteObservation.uppercase_sound
#print axioms PureByteObservation.uppercase_unique
#print axioms PureByteObservation.uppercase_io_exact
#print axioms PureByteObservation.exact_literal_unique
#print axioms PureByteObservation.substitute_literal
#print axioms PureByteObservation.admission_exact
#print axioms PureByteObservation.admission_missing
#print axioms PureByteObservation.admission_none_iff
#print axioms PureByteObservation.admission_composition
#print axioms PureByteObservation.folded_writer_exact
#print axioms PureByteObservation.folded_known_read_exact
#print axioms PureByteObservation.missing_proof_no_admitted_output
