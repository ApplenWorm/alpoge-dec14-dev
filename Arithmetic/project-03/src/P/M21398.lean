module
public import P.M20477

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private abbrev w936346 (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  U.map (Int.cast : ℤ → ℂ)

private lemma w266461 (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    w936346 U * w936346 U⁻¹ = 1 := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (mul_nonsing_inv U hU)
  simp only [Matrix.map_mul] at h
  simpa using h

private def w910074 (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    (Fin g → ℤ) ≃ (Fin g → ℤ) where
  toFun n := Uᵀ *ᵥ n
  invFun n := U⁻¹ᵀ *ᵥ n
  left_inv n := by
    simp only [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv U hU, transpose_one, one_mulVec]
  right_inv n := by
    simp only [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul U hU, transpose_one, one_mulVec]

private lemma w233412 (U : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    w905737 (Uᵀ *ᵥ n) = (w936346 U)ᵀ *ᵥ w905737 n := by
  ext j
  have h := RingHom.map_mulVec (Int.castRingHom ℂ) Uᵀ n j
  exact h

private lemma w537509 (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    w365219 (w936346 U * τ * (w936346 U)ᵀ) 0 0 (w936346 U *ᵥ z) =
      w365219 τ 0 0 z := by
  have key : ∀ v w : Fin g → ℂ,
      v ⬝ᵥ w936346 U *ᵥ w = ((w936346 U)ᵀ *ᵥ v) ⬝ᵥ w := by
    intro v w
    rw [dotProduct_mulVec, mulVec_transpose]
  unfold w365219
  simp only [add_zero]
  rw [← (w910074 U hU).tsum_eq (fun m : Fin g → ℤ =>
    exp (Real.pi * I * (w905737 m ⬝ᵥ τ *ᵥ w905737 m) +
      2 * Real.pi * I * (w905737 m ⬝ᵥ z)))]
  congr 1
  ext n
  simp only [w910074, Equiv.coe_fn_mk, w233412]
  rw [← mulVec_mulVec, ← mulVec_mulVec, key, key]

theorem w219484 : w625265 := by
  intro g U hU _
  have hinv := w266461 U hU
  have w428092 : (fromBlocks U 0 0 U⁻¹ᵀ).map (Int.cast : ℤ → ℂ) =
      fromBlocks (w936346 U) 0 0 (w936346 U⁻¹)ᵀ := by
    rw [fromBlocks_map]
    simp [w936346, Matrix.transpose_map]
  have hdenom : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      w105714 (fromBlocks U 0 0 U⁻¹ᵀ) τ = (w936346 U⁻¹)ᵀ := by
    intro τ
    simp [w105714, w428092]
  have w198397 : ((w936346 U⁻¹)ᵀ)⁻¹ = (w936346 U)ᵀ := by
    apply inv_eq_right_inv
    rw [← transpose_mul, hinv, transpose_one]
  refine ⟨(I : ℂ) • 1, ⟨?_, ?_⟩, 1, ?_, ?_⟩
  · simp [Matrix.IsSymm]
  · have : ((I : ℂ) • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [this]
    exact PosDef.one
  · intro z
    have w262984 : w004090 (fromBlocks U 0 0 U⁻¹ᵀ) ((I : ℂ) • 1) =
        w936346 U * ((I : ℂ) • 1) * (w936346 U)ᵀ := by
      simp only [w004090, w428092, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
        add_zero]
      rw [hdenom, w198397]
    rw [w262984, hdenom, w198397, transpose_transpose, w428092, toBlocks_fromBlocks₂₁,
      w537509 U hU]
    simp
  · rw [hdenom, det_transpose, one_pow]
    have h := congrArg Matrix.det hinv
    rw [det_mul, det_one] at h
    simpa [w936346, Int.cast_det] using h.symm

end w439130.w611278

