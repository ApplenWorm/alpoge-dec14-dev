import Mathlib

open WeierstrassCurve Polynomial
open scoped Classical

def w049030 (B : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : ℚ →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → B < p →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ v,
          Affine.Point.map (W' := W) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

def w935489 (B : ℕ) : Prop :=
  ∀ (W₁ W₂ : WeierstrassCurve ℚ) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → p.Prime → B < p →
    (∃ (e₁ : (Fin 2 → ZMod p) →+ (W₁.baseChange (AlgebraicClosure ℚ)).toAffine.Point)
      (e₂ : (Fin 2 → ZMod p) →+ (W₂.baseChange (AlgebraicClosure ℚ)).toAffine.Point),
      (Function.Injective e₁ ∧ ∀ T, p • T = 0 → T ∈ e₁.range) ∧
      (Function.Injective e₂ ∧ ∀ T, p • T = 0 → T ∈ e₂.range) ∧
      ∀ (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) a b,
        Affine.Point.map (W' := W₁) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) (e₁ a) = e₁ b →
        Affine.Point.map (W' := W₂) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) (e₂ a) = e₂ b) →
      ∃ (φ : (W₁.baseChange (AlgebraicClosure ℚ)).toAffine.Point →+
          (W₂.baseChange (AlgebraicClosure ℚ)).toAffine.Point) (f g : ℚ[X]), Finite φ.ker ∧
        (∀ (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) P,
          φ (Affine.Point.map (W' := W₁) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) P) =
            Affine.Point.map (W' := W₂) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) (φ P)) ∧
        ∀ P, φ P ≠ 0 → aeval (P.xRep 0) g ≠ 0 ∧ (φ P).xRep 0 * aeval (P.xRep 0) g = aeval (P.xRep 0) f
