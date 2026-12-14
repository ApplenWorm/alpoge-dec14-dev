module
public import P.M40813

@[expose] public section

noncomputable section

namespace w439130.w611278.w681870.w398652

open NumberField IsDedekindDomain

def w422152 : Prop :=
  ∀ (k C : Type) [Field k] [PerfectField k] [CommRing C] [Algebra k C] [IsLocalRing C] [IsArtinianRing C],
    Algebra.EssFiniteType k C → Algebra.FormallySmooth k C → IsField C

def w637351 : Prop :=
  ∀ (L K L' K' : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Field L'] [NumberField L']
    [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L L'] (w : HeightOneSpectrum (𝓞 L))
    (w' : HeightOneSpectrum (𝓞 L')) (O : Subalgebra (𝓞 L) K),
    Algebra.FormallySmooth (𝓞 L) O → Algebra.EssFiniteType (𝓞 L) O →
    (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) →
    w765773 (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K') →
    w886516 w w' →
      Algebra.FormallySmooth (𝓞 L') (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O)) ∧
      Algebra.EssFiniteType (𝓞 L') (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O)) ∧
      w'.asIdeal.map (algebraMap (𝓞 L') (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O))) ≠ ⊤

def w372751 : Prop :=
  w422152 → ∀ (R F : Type) [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
    (A : Subalgebra R F) (Q : Ideal R), Function.Injective (algebraMap R F) → Q.IsMaximal → Q ≠ ⊥ →
    Finite (R ⧸ Q) →
    Algebra.FormallySmooth R A → Algebra.EssFiniteType R A → Q.map (algebraMap R A) ≠ ⊤ →
      ∃ P : Ideal A, ∃ _ : P.IsPrime, P.comap (algebraMap R A) = Q ∧ ValuationRing (Localization.AtPrime P)

def w622337 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (V : ValuationSubring L),
    (∀ r : 𝓞 L, (r : L) ∈ V) → (∀ r ∈ w.asIdeal, ∀ x ∈ V, (r : L) * x ≠ 1) →
      ∀ c : L, c ∈ V ↔ w.valuation L c ≤ 1

def w746348 : Prop :=
  ∀ (L K L' K' : Type) [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K'] [Algebra K K']
    [Algebra L L'] {ι : Type} (T : ι → K),
    w765773 (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K') →
      AlgebraicIndependent L T → AlgebraicIndependent L' (algebraMap K K' ∘ T)

end w439130.w611278.w681870.w398652
