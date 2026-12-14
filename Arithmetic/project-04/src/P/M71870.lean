import Mathlib

open NumberField Module WeierstrassCurve Polynomial
open scoped Classical

def w538930 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 →
    p.Prime → (2 ^ 2 ^ (17500 * 2 ^ finrank ℚ F) * (discr F).natAbs) ^ (1920 * finrank ℚ F) < p →
    (∃ (e₁ : (Fin 2 → ZMod p) →+ (W₁.baseChange (AlgebraicClosure F)).toAffine.Point)
      (e₂ : (Fin 2 → ZMod p) →+ (W₂.baseChange (AlgebraicClosure F)).toAffine.Point),
      (Function.Injective e₁ ∧ ∀ T, p • T = 0 → T ∈ e₁.range) ∧
      (Function.Injective e₂ ∧ ∀ T, p • T = 0 → T ∈ e₂.range) ∧
      ∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) a b,
        Affine.Point.map (W' := W₁) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e₁ a) = e₁ b →
        Affine.Point.map (W' := W₂) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e₂ a) = e₂ b) →
      ∃ (φ : (W₁.baseChange (AlgebraicClosure F)).toAffine.Point →+
          (W₂.baseChange (AlgebraicClosure F)).toAffine.Point) (f g : F[X]), Finite φ.ker ∧
        (∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) P,
          φ (Affine.Point.map (W' := W₁) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) P) =
            Affine.Point.map (W' := W₂) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (φ P)) ∧
        ∀ P, φ P ≠ 0 → aeval (P.xRep 0) g ≠ 0 ∧ (φ P).xRep 0 * aeval (P.xRep 0) g = aeval (P.xRep 0) f
