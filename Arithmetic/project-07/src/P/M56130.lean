module
public import P.M05225
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section
namespace w439130.w843312

def w079836 : Prop := ∀ (k : Type) [Field k] (g n : ℕ) (v : Fin g → k) (H₁ H₂ : MvPolynomial (Fin g) k),
  H₁.IsHomogeneous n → H₂.IsHomogeneous n →
    (∀ c : k, w031826 (w056944 n v H₁ H₂) (c • v)) ∧
      ∀ w : Fin g → k, w031826 H₁ w → w031826 H₂ w →
        w031826 (w056944 n v H₁ H₂) w

end w439130.w843312
