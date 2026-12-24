import Lean

/-! Independent explicit finite dependent elimination examples. Lean checks
these original statements independently of the Rable term kernel. Its
Eq is a proposition and PSigma permits proposition-valued second components;
Rable expresses the same constructor/projection pattern in its Sort hierarchy. -/
namespace FiniteKernelModel

noncomputable section

def Packet (b : Bool) : Type :=
  Bool.rec (motive := fun _ => Type) Nat (PSigma fun n : Nat => n=n) b

def buildPacket (b : Bool) : Packet b :=
  Bool.rec (motive := Packet)
    (show Packet false from by change Nat; exact 1)
    (show Packet true from by change PSigma (fun n : Nat => n=n); exact ⟨2,rfl⟩) b

def consumePacket (b : Bool) : Packet b → Nat :=
  Bool.rec (motive := fun k => Packet k → Nat) (fun n => n) (fun p => p.1) b

def packetCount (b : Bool) : Nat :=
  Bool.rec (motive := fun _ => Nat) 1 2 b

theorem packetRoundTrip (b : Bool) : consumePacket b (buildPacket b) = packetCount b :=
  Bool.rec (motive := fun k => consumePacket k (buildPacket k) = packetCount k)
    (by rfl) (by rfl) b

def transportPacket (a b : Bool) (e : a=b) (value : Packet a) : Packet b :=
  Eq.ndrec (motive := Packet) value e

theorem packetTransportRefl (b : Bool) (p : Packet b) :
    transportPacket b b rfl p = p := rfl

theorem unitEtaReverse (u : Unit) : ()=u := by cases u; rfl

def unitWitness (u : Unit) : PSigma (fun v : Unit => v=u) := ⟨u,rfl⟩

theorem unitWitnessProjection (u : Unit) : ()=(unitWitness u).1 := unitEtaReverse u

def Guard (b : Bool) : Type :=
  Bool.rec (motive := fun _ => Type) Unit Empty b

def falseNotTrue (e : false=true) : Empty :=
  Eq.ndrec (motive := Guard) (show Guard false from by change Unit; exact ()) e

def falseTrueImpossiblePair (e : false=true) : PSigma (fun n : Nat => n=n) :=
  Empty.elim (falseNotTrue e)

def emptyDependentPair (e : Empty) : PSigma (fun _ : Bool => e=e) :=
  Empty.elim e

def flip (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) true false b

theorem flipInvolution (b : Bool) : flip (flip b)=b :=
  Bool.rec (motive := fun k => flip (flip k)=k) rfl rfl b

def repeatFlag (n : Nat) (b : Bool) : Bool :=
  Nat.rec b (fun _ prev => flip prev) n

theorem repeatTwo (n : Nat) (b : Bool) :
    repeatFlag (n+2) b = repeatFlag n b := flipInvolution (repeatFlag n b)

theorem repeatZero (b : Bool) : repeatFlag 0 b = b := rfl

-- Raw proof fixtures deliberately include explicit motives with differing
-- case result types, not only a Boolean function with a constant codomain.
def rawBoolPair : PSigma (fun n : Nat => n=n) :=
  Bool.rec (motive := fun k => Bool.rec (motive := fun _ => Type)
      Unit (PSigma fun n : Nat => n=n) k) () ⟨1,rfl⟩ true

def rawEmptyPair (e : Empty) : PSigma (fun _ : Bool => e=e) := Empty.elim e

theorem rawUnitEta (u : Unit) : ()=u := by cases u; rfl

end
end FiniteKernelModel

#print axioms FiniteKernelModel.Packet
#print axioms FiniteKernelModel.buildPacket
#print axioms FiniteKernelModel.consumePacket
#print axioms FiniteKernelModel.packetCount
#print axioms FiniteKernelModel.packetRoundTrip
#print axioms FiniteKernelModel.transportPacket
#print axioms FiniteKernelModel.packetTransportRefl
#print axioms FiniteKernelModel.unitEtaReverse
#print axioms FiniteKernelModel.unitWitness
#print axioms FiniteKernelModel.unitWitnessProjection
#print axioms FiniteKernelModel.Guard
#print axioms FiniteKernelModel.falseNotTrue
#print axioms FiniteKernelModel.falseTrueImpossiblePair
#print axioms FiniteKernelModel.emptyDependentPair
#print axioms FiniteKernelModel.flip
#print axioms FiniteKernelModel.flipInvolution
#print axioms FiniteKernelModel.repeatFlag
#print axioms FiniteKernelModel.repeatTwo
#print axioms FiniteKernelModel.repeatZero
#print axioms FiniteKernelModel.rawBoolPair
#print axioms FiniteKernelModel.rawEmptyPair
#print axioms FiniteKernelModel.rawUnitEta
