module
public import P.M13683

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870
open NumberField IsDedekindDomain Module

def w377581 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  w668437 C fun K _ _ _ m H => m.w309385 ≤ ((finrank ℚ K * H : ℝ) : EReal)

def w710469 : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : w864268 K)
  (S : Finset (HeightOneSpectrum (𝓞 K))) (m : w219925 K A.v777681 A.dim), A.dim = g ∧
    A.w624199 ∧ (∀ w ∉ S, A.w428201 w) ∧ m.v703907 ∧
    ∀ (L : Type) [Field L] [NumberField L] (a : K →+* L), ∃ (A' : w864268 L)
      (ψ : A.v777681 →+* A'.v777681), w765773 a (algebraMap K _) (algebraMap L _) ψ

end w439130.w611278.w681870
