module
public import Mathlib

@[expose] public section

namespace w439130.w611278.v276569

def w429173 : Prop :=
  ∀ (S R : Type) [CommRing S] [CommRing R] [Algebra S R], Function.Injective (algebraMap S R) →
    Algebra.IsIntegral S R → ringKrullDim R = ringKrullDim S

def w426840 : Prop :=
  ∀ (k : Type) [Field k] (d : ℕ) (h : MvPolynomial (Fin d) k), h ≠ 0 → ¬ IsUnit h →
    ringKrullDim (MvPolynomial (Fin d) k ⧸ Ideal.span {h}) + 1 = d

def w446314 : Prop :=
  ∀ (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A],
    ∃ d : ℕ, ringKrullDim A = d ∧
      ∀ Q : Ideal A, Q.IsPrime → Q.height = 1 → ringKrullDim (A ⧸ Q) + 1 = d

def w369555 : Prop :=
  w426840 → w429173 → w446314

def w551742 : Prop :=
  ∀ (k S R : Type) [Field k] [CommRing S] [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [Algebra S R] [Algebra.IsIntegral S R] (I : Ideal S),
    Function.Injective (algebraMap S R) → I ≠ ⊥ → ringKrullDim (S ⧸ I) + 2 ≤ ringKrullDim S →
    ∀ Q : Ideal R, Q.IsPrime → I.map (algebraMap S R) ≤ Q → 2 ≤ Q.height

def w855300 : Prop :=
  w446314 → w429173 → w551742

end w439130.w611278.v276569
