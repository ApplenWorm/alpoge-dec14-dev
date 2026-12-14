module
public import P.M49157
public import P.M65156
public import P.M48801

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private lemma w305163 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₁ = M.toBlocks₂₁ * N.toBlocks₁₁ + M.toBlocks₂₂ * N.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma w881877 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma w357599 (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₁ * γ₂).map (Int.cast : ℤ → ℂ) = γ₁.map (Int.cast : ℤ → ℂ) * γ₂.map (Int.cast : ℤ → ℂ) := by
  simpa using Matrix.map_mul (f := Int.castRingHom ℂ) (L := γ₁) (M := γ₂)

private lemma w340171 (P N : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    z ⬝ᵥ (Pᵀ * N * P) *ᵥ z = (P *ᵥ z) ⬝ᵥ N *ᵥ (P *ᵥ z) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem w212822 : w921234 := by
  intro g γ₁ γ₂ w437305 w880602 τ hτ s₁ s₂ hs₁ hs₂ z
  obtain ⟨w161691, -, hP₂, -⟩ := w359579 w998996 w880602 hτ
  obtain ⟨w273089, -, w451795⟩ := w998996 g γ₂ w880602 τ hτ
  obtain ⟨w950920, -, -⟩ := w998996 g γ₁ w437305 _ w161691
  have hact : w004090 (γ₁ * γ₂) τ = w004090 γ₁ (w004090 γ₂ τ) := w451795 γ₁ w437305
  set G₁ := γ₁.map (Int.cast : ℤ → ℂ) with hG₁
  set G₂ := γ₂.map (Int.cast : ℤ → ℂ) with hG₂
  set τ₂ := w004090 γ₂ τ with hτ₂
  set Q₂ := w105714 γ₂ τ with hQ₂
  set Q₁ := w105714 γ₁ τ₂ with hQ₁
  have w260751 : IsUnit Q₂.det := w273089
  have w091985 : IsUnit Q₁.det := w950920
  have w882816 : Q₂⁻¹ᵀ = G₂.toBlocks₁₁ - τ₂ * G₂.toBlocks₂₁ := hP₂
  have w428092 : (γ₁ * γ₂).map (Int.cast : ℤ → ℂ) = G₁ * G₂ := w357599 γ₁ γ₂
  have hC : ((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ =
      G₁.toBlocks₂₁ * G₂.toBlocks₁₁ + G₁.toBlocks₂₂ * G₂.toBlocks₂₁ := by
    rw [w428092, w305163]
  have hQ : w105714 (γ₁ * γ₂) τ = Q₁ * Q₂ := by
    have h1 : τ₂ * Q₂ = G₂.toBlocks₁₁ * τ + G₂.toBlocks₁₂ := by
      rw [hτ₂, w004090, Matrix.mul_assoc, nonsing_inv_mul _ w260751, Matrix.mul_one]
    have w074844 : Q₁ = G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂ := rfl
    have w916961 : Q₂ = G₂.toBlocks₂₁ * τ + G₂.toBlocks₂₂ := rfl
    have h2 : (G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂) * Q₂ =
        G₁.toBlocks₂₁ * (τ₂ * Q₂) + G₁.toBlocks₂₂ * Q₂ := by noncomm_ring
    rw [w105714, w428092, w305163, w881877, w074844, h2, h1, w916961]
    noncomm_ring
  have hP : (w105714 (γ₁ * γ₂) τ)⁻¹ᵀ = Q₁⁻¹ᵀ * Q₂⁻¹ᵀ := by
    rw [hQ, Matrix.mul_inv_rev, transpose_mul]
  have w095606 : ((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ =
      G₁.toBlocks₂₁ * Q₂⁻¹ᵀ + Q₁ * G₂.toBlocks₂₁ := by
    have w074844 : Q₁ = G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂ := rfl
    rw [hC, w882816, w074844]
    noncomm_ring
  have hQP : Q₁ᵀ * Q₁⁻¹ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul _ w091985, transpose_one]
  have hN : ((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (w105714 (γ₁ * γ₂) τ)⁻¹ᵀ =
      (Q₂⁻¹ᵀ)ᵀ * (G₁.toBlocks₂₁ᵀ * Q₁⁻¹ᵀ) * Q₂⁻¹ᵀ + G₂.toBlocks₂₁ᵀ * Q₂⁻¹ᵀ := by
    rw [w095606, hP, transpose_add, transpose_mul, transpose_mul, Matrix.add_mul, Matrix.mul_assoc,
      Matrix.mul_assoc (G₂.toBlocks₂₁ᵀ), ← Matrix.mul_assoc Q₁ᵀ, hQP, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have hq : z ⬝ᵥ (((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
      (w105714 (γ₁ * γ₂) τ)⁻¹ᵀ) *ᵥ z =
      (Q₂⁻¹ᵀ *ᵥ z) ⬝ᵥ (G₁.toBlocks₂₁ᵀ * Q₁⁻¹ᵀ) *ᵥ (Q₂⁻¹ᵀ *ᵥ z) +
        z ⬝ᵥ (G₂.toBlocks₂₁ᵀ * Q₂⁻¹ᵀ) *ᵥ z := by
    rw [hN, add_mulVec, dotProduct_add, w340171]
  have e1 : w365219 (w004090 γ₁ τ₂) 0 0 (Q₁⁻¹ᵀ *ᵥ (Q₂⁻¹ᵀ *ᵥ z)) *
      exp (-(Real.pi * I * ((Q₂⁻¹ᵀ *ᵥ z) ⬝ᵥ (G₁.toBlocks₂₁ᵀ * Q₁⁻¹ᵀ) *ᵥ (Q₂⁻¹ᵀ *ᵥ z)))) =
        s₁ * w365219 τ₂ 0 0 (Q₂⁻¹ᵀ *ᵥ z) := hs₁ (Q₂⁻¹ᵀ *ᵥ z)
  have e2 : w365219 τ₂ 0 0 (Q₂⁻¹ᵀ *ᵥ z) *
      exp (-(Real.pi * I * (z ⬝ᵥ (G₂.toBlocks₂₁ᵀ * Q₂⁻¹ᵀ) *ᵥ z))) =
        s₂ * w365219 τ 0 0 z := hs₂ z
  rw [hq, hact, hP, ← mulVec_mulVec, mul_add, neg_add, Complex.exp_add, ← mul_assoc, e1,
    mul_assoc, e2, mul_assoc]

end w439130.w611278

