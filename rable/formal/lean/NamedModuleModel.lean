import Lean

/-! Independent, hand-written Lean statements corresponding to named module
fixtures. Lean is not checking Rable's elaboration, expansion or kernel code. -/
namespace RableNamedModel

def Carrier : Type := Nat
def genericId (A : Type) (x : A) : A := x
def one : Carrier := Nat.succ Nat.zero
def throughId : Carrier := genericId Carrier one

theorem aliasReduces : throughId = one := Eq.refl one

def n : Carrier := Nat.zero
def chooseInner : Nat → Nat → Nat := fun _x => fun _x => _x

theorem nearestBinder : chooseInner n one = one := Eq.refl one

-- Domain resolves the global type before the binder named Carrier exists.
def shadowDomain : Carrier → Nat := fun Carrier : Carrier => Carrier

theorem domainScope : shadowDomain one = one := Eq.refl one

-- A closed global term must not acquire references to newly introduced names.
def retainGlobal : Nat → Nat := fun _one => throughId

theorem globalStaysClosed : retainGlobal n = one := Eq.refl one

def pack (A : Type) (B : A → Type) (a : A) (b : B a) : Sigma B := ⟨a,b⟩
def selectSecond (A : Type) (B : A → Type) (p : Sigma B) : B p.1 := p.2

-- The dependent result type is specialized by the first projection.
theorem sigmaReuse (A : Type) (B : A → Type) (a : A) (b : B a) :
    selectSecond A B (pack A B a b) = b := Eq.refl b

def constFamily (_n : Nat) : Type := Nat
def packet : Sigma constFamily := pack Nat constFamily one n

def packetPayload : Nat := selectSecond Nat constFamily packet

theorem packetProjection : packetPayload = n := sigmaReuse Nat constFamily one n

-- Explicit Nat eliminator computes on its second argument.
def addRight (a b : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) a (fun _ ih => Nat.succ ih) b

theorem rightZero (a : Nat) : addRight a Nat.zero = a := Eq.refl a

-- Left identity actually uses induction and transport in the step, not a
-- pre-existing theorem about addition.
theorem leftZero (n : Nat) : addRight Nat.zero n = n :=
  Nat.rec (motive := fun k => addRight Nat.zero k = k)
    (Eq.refl Nat.zero)
    (fun k ih => Eq.ndrec
      (motive := fun y => Nat.succ (addRight Nat.zero k) = Nat.succ y)
      (Eq.refl (Nat.succ (addRight Nat.zero k))) ih) n

def two : Nat := Nat.succ one
theorem useInduction : addRight Nat.zero two = two := leftZero two
theorem useRightZero : addRight two Nat.zero = two := rightZero two

-- Mathematical negative case; malformed scope/recursion/duplicate names have
-- no corresponding Lean declaration, and are tested only as Rable inputs.
theorem zeroNotOne : ¬ (Nat.zero = Nat.succ Nat.zero) :=
  fun h => Nat.noConfusion h

#print axioms Carrier
#print axioms genericId
#print axioms one
#print axioms throughId
#print axioms aliasReduces
#print axioms n
#print axioms chooseInner
#print axioms nearestBinder
#print axioms shadowDomain
#print axioms domainScope
#print axioms retainGlobal
#print axioms globalStaysClosed
#print axioms pack
#print axioms selectSecond
#print axioms sigmaReuse
#print axioms constFamily
#print axioms packet
#print axioms packetPayload
#print axioms packetProjection
#print axioms addRight
#print axioms rightZero
#print axioms leftZero
#print axioms two
#print axioms useInduction
#print axioms useRightZero
#print axioms zeroNotOne

end RableNamedModel
