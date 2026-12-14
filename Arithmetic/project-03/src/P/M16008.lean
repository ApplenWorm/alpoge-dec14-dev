module
public import P.M38405

@[expose] public section

noncomputable section

namespace w439130.w611278.Dual.w195734

def w798166 : Prop := ∀ [Algebra w687479 ℂ] (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < g → 0 < M →
  w208862 τ → (∀ z, w304546 M τ z ≠ 0) → DenseRange (w443008 τ) →
  (∀ c, Differentiable ℂ fun z => w304546 M τ z c) →
  w798904 ℂ (RingHom.id ℂ) τ M ≤
    Ideal.map (MvPolynomial.map (algebraMap w687479 ℂ)) (w798904 w687479 (algebraMap w687479 ℂ) τ M)

end w439130.w611278.Dual.w195734
