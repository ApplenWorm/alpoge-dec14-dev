module
public import Mathlib

@[expose] public section

namespace w439130.w611278.v276569

def w478023 : Prop :=
  ∀ (k S K L : Type) [Field k] [CharZero k] [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra.FiniteType k S] [Field K] [Algebra S K] [IsFractionRing S K] [Field L]
    [Algebra S L] [Algebra K L] [IsScalarTower S K L] [FiniteDimensional K L],
    Module.Finite S (integralClosure S L)

def w178434 : Prop :=
  ∀ (k S K L : Type) [Field k] [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra.FiniteType k S] [Field K] [Algebra S K] [IsFractionRing S K] [Field L]
    [Algebra S L] [Algebra K L] [IsScalarTower S K L] [FiniteDimensional K L],
    Module.Finite S (integralClosure S L) →
      IsNoetherianRing (integralClosure S L) ∧ IsIntegrallyClosed (integralClosure S L) ∧
        IsFractionRing (integralClosure S L) L

def w451126 : Prop :=
  ∀ (k S K L : Type) [Field k] [CharZero k] [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra.FiniteType k S] [Field K] [Algebra S K] [IsFractionRing S K] [Field L]
    [Algebra S L] [Algebra K L] [IsScalarTower S K L] [FiniteDimensional K L],
    Module.Finite S (integralClosure S L) ∧ IsNoetherianRing (integralClosure S L) ∧
      IsIntegrallyClosed (integralClosure S L) ∧ IsFractionRing (integralClosure S L) L

end w439130.w611278.v276569
