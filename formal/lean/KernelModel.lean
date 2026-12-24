import Lean

/-! Independent, explicit Lean counterparts to the small Rable proof-term
    examples. No imported proof text or automated theorem generation.
    These examples use Lean Type (a predicative type universe) for Rable's
    baseline type universe, and Lean Eq for propositional equality. This
    statement-level correspondence does not identify their entire calculi. -/
namespace RableKernelModel

def identity (A : Type) (a : A) : A := a

def dependentIdentity (A : Type) (B : A → Type) :
    (x : A) → B x → B x :=
  fun _ b => b

def dependentComposition (A B : Type) (C : B → Type)
    (f : A → B) (g : (b : B) → C b) :
    (a : A) → C (f a) :=
  fun a => g (f a)

def pointwiseComposition (A : Type) (B C D : A → Type)
    (f : (x : A) → B x → C x) (g : (x : A) → C x → D x) :
    (x : A) → B x → D x :=
  fun x b => g x (f x b)

-- Lean's PSigma can index over a Prop-valued family. This mirrors Rable's
-- equality-as-family example at the level of statement and constructor.
def sigmaWitness (n : Nat) : PSigma (fun k : Nat => k = k) :=
  ⟨n, Eq.refl n⟩

def sigmaZero : PSigma (fun k : Nat => k = k) :=
  ⟨0, Eq.refl 0⟩

def sigmaFirst (p : PSigma (fun n : Nat => n = n)) : Nat := p.1

theorem sigmaSecond (p : PSigma (fun n : Nat => n = n)) : p.1 = p.1 := p.2

-- General Type-valued family: pair and projections preserve dependence.
def sigmaPair (A : Type) (B : A → Type) (a : A) (b : B a) : Sigma B := ⟨a,b⟩

def sigmaProjectFirst (A : Type) (B : A → Type) (p : Sigma B) : A := p.1

def sigmaProjectSecond (A : Type) (B : A → Type) (p : Sigma B) : B p.1 := p.2

theorem sigmaPairFirst (A : Type) (B : A → Type) (a : A) (b : B a) :
    (sigmaPair A B a b).1 = a := Eq.refl a

theorem sigmaPairSecond (A : Type) (B : A → Type) (a : A) (b : B a) :
    (sigmaPair A B a b).2 = b := Eq.refl b

theorem reflexivity (A : Type) (a : A) : a = a := Eq.refl a

theorem indexedReflexivity (A : Type) (B : A → Type) (a : A) (b : B a) :
    b = b := Eq.refl b

def equalityTransport (A : Type) (a b : A) (P : A → Type)
    (e : a = b) (value : P a) : P b :=
  Eq.ndrec value e

def dependentTransport (A : Type) (B : A → Type) (a a2 : A) (e : a = a2) :
    B a → B a2 :=
  fun value => Eq.ndrec value e

theorem equalitySymmetry (A : Type) (a b : A) (e : a = b) : b = a :=
  Eq.ndrec (motive := fun y => y = a) (Eq.refl a) e

theorem equalityCongruence (A B : Type) (a b : A) (f : A → B) (e : a = b) :
    f a = f b :=
  Eq.ndrec (motive := fun y => f a = f y) (Eq.refl (f a)) e

theorem equalityTransportReflexive (A : Type) (a : A) (P : A → Type)
    (v : P a) : equalityTransport A a a P (Eq.refl a) v = v :=
  Eq.refl v

theorem natEqualityTransport (a b : Nat) (e : a = b) (value : a = a) : b = b :=
  Eq.ndrec (motive := fun y => y = y) value e

-- This exact recursion is over the second input with motive Nat -> Type.
-- Its iota rules compute add a zero = a and add a (succ b) = succ (add a b).
def addRight (a b : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) a (fun _ ih => Nat.succ ih) b

theorem addRightZero (a : Nat) : addRight a 0 = a := Eq.refl a

theorem addRightSucc (a b : Nat) :
    addRight a (Nat.succ b) = Nat.succ (addRight a b) :=
  Eq.refl (Nat.succ (addRight a b))

-- Deliberately use the Nat eliminator rather than a pre-proved addition fact.
theorem addLeftZero : (n : Nat) → addRight 0 n = n :=
  Nat.rec (motive := fun n => addRight 0 n = n)
    (Eq.refl 0)
    (fun n ih => Eq.ndrec (motive := fun y => Nat.succ (addRight 0 n) = Nat.succ y)
      (Eq.refl (Nat.succ (addRight 0 n))) ih)

theorem natInductiveReflexivity : (n : Nat) → n = n :=
  Nat.rec (motive := fun n => n = n)
    (Eq.refl 0)
    (fun n ih => Eq.ndrec (motive := fun y => Nat.succ n = Nat.succ y)
      (Eq.refl (Nat.succ n)) ih)

-- Beta conversion in a closed term and under open binders.
theorem betaClosed : (fun n : Nat => n) 0 = 0 := Eq.refl 0

theorem betaSuccessor :
    (fun n : Nat => n) (Nat.succ 0) = Nat.succ 0 :=
  Eq.refl (Nat.succ 0)

theorem betaConst (A : Type) (a z : A) : (fun _ : A => a) z = a := Eq.refl a

theorem betaOpen (a z : Nat) : (fun _ : Nat => a) z = a := Eq.refl a

theorem zeroNotSuccessor : ¬ ((0 : Nat) = Nat.succ 0) :=
  fun e => Nat.noConfusion e

#print axioms identity
#print axioms dependentIdentity
#print axioms dependentComposition
#print axioms pointwiseComposition
#print axioms sigmaWitness
#print axioms sigmaZero
#print axioms sigmaFirst
#print axioms sigmaSecond
#print axioms sigmaPair
#print axioms sigmaProjectFirst
#print axioms sigmaProjectSecond
#print axioms sigmaPairFirst
#print axioms sigmaPairSecond
#print axioms reflexivity
#print axioms indexedReflexivity
#print axioms equalityTransport
#print axioms dependentTransport
#print axioms equalitySymmetry
#print axioms equalityCongruence
#print axioms equalityTransportReflexive
#print axioms natEqualityTransport
#print axioms addRight
#print axioms addRightZero
#print axioms addRightSucc
#print axioms addLeftZero
#print axioms natInductiveReflexivity
#print axioms betaClosed
#print axioms betaSuccessor
#print axioms betaConst
#print axioms betaOpen
#print axioms zeroNotSuccessor

end RableKernelModel
