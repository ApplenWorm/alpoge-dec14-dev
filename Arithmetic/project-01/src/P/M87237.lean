module
public import P.M48316

@[expose] public section

noncomputable section

namespace w439130.w611278

open CategoryTheory AlgebraicGeometry

def w708853 : Prop :=
  ∀ (n : ℕ) (S : Set (Fin n → ℂ)) (k : (Fin n → ℂ) → ℂ), IsOpen S → Dense S →
    DifferentiableOn ℂ k S →
    (∀ z, ∃ r : ℝ, 0 < r ∧ ∃ a b : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ a (Metric.ball z r) ∧
      DifferentiableOn ℂ b (Metric.ball z r) ∧ (∃ w ∈ Metric.ball z r, b w ≠ 0) ∧
      ∀ w ∈ Metric.ball z r ∩ S, b w * k w = a w) →
    ∃ G H : (Fin n → ℂ) → ℂ, Differentiable ℂ G ∧ Differentiable ℂ H ∧ (∃ z, H z ≠ 0) ∧
      ∀ z ∈ S, H z * k z = G z

def w688619 : Prop :=
  ∀ (F : Type) [Field F] (A : w864268 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.v566686 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → w864268.w420814 t u →
    N.det ≠ 0 →
    ∀ f : A.v777681, ∃ (W : A.toOver.left.Opens) (_ : Nonempty W) (s : Γ(A.toOver.left, W)),
      (A.toOver.left.germToFunctionField W).hom s = f ∧
      ∀ z, ∃ r : ℝ, 0 < r ∧ ∃ a b : (Fin A.dim → ℂ) → ℂ, DifferentiableOn ℂ a (Metric.ball z r) ∧
        DifferentiableOn ℂ b (Metric.ball z r) ∧ (∃ w ∈ Metric.ball z r, b w ≠ 0) ∧
        ∀ w ∈ Metric.ball z r, ⊤ ≤ (Additive.toMul (A.w679184 u N M w)).left ⁻¹ᵁ W →
          b w * w864268.w331436 (Additive.toMul (A.w679184 u N M w)).left W s = a w

def w142401 : Prop := w605719 → w688619

def w005942 : Prop :=
  w605719 → w688619 → w708853 →
    w761467

end w439130.w611278
