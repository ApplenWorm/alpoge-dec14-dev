module
public import P.M21670

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

private lemma w409022 {g : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) ∧
      (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) ∧
      (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) -
        (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) = 1 ∧
      (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) -
        (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) = 1 := by
  have h := congrArg (Matrix.map · (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.1 hγ)
  simp only [Matrix.map_mul, transpose_map, Matrix.map_J] at h
  rw [← fromBlocks_toBlocks (γ.map (Int.castRingHom ℂ)), Matrix.J, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply] at h
  obtain ⟨w206190, h12, h21, w209487⟩ := fromBlocks_inj.1 h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero] at w206190 h12 h21 w209487
  have w341140 : (γ.map (Int.castRingHom ℂ)).toBlocks₁₁ = γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) := rfl
  have w824796 : (γ.map (Int.castRingHom ℂ)).toBlocks₁₂ = γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) := rfl
  have w240154 : (γ.map (Int.castRingHom ℂ)).toBlocks₂₁ = γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) := rfl
  have w810077 : (γ.map (Int.castRingHom ℂ)).toBlocks₂₂ = γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := rfl
  simp only [w341140, w824796, w240154, w810077] at w206190 h12 h21 w209487
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sub_eq_zero, ← neg_eq_zero, ← w206190]
    noncomm_ring
  · rw [← sub_eq_zero, ← neg_eq_zero, ← w209487]
    noncomm_ring
  · have w683721 := congrArg Neg.neg h12
    rw [neg_neg] at w683721
    rw [← w683721]
    noncomm_ring
  · rw [← h21]
    noncomm_ring

private lemma w501303 {g : ℕ} {A B C D : Matrix (Fin g) (Fin g) ℂ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (hDA : Dᵀ * A - Bᵀ * C = 1) (W Z : Matrix (Fin g) (Fin g) ℂ) :
    (A * W + B)ᵀ * (C * Z + D) - (C * W + D)ᵀ * (A * Z + B) = Wᵀ - Z := by
  simp only [transpose_add, transpose_mul]
  calc _ = Wᵀ * (Aᵀ * C - Cᵀ * A) * Z + Wᵀ * (Aᵀ * D - Cᵀ * B) - (Dᵀ * A - Bᵀ * C) * Z +
        (Bᵀ * D - Dᵀ * B) := by noncomm_ring
    _ = Wᵀ - Z := by rw [hAC, hBD, hAD, hDA]; noncomm_ring

private lemma w041609 {g : ℕ} (Y : Matrix (Fin g) (Fin g) ℂ) :
    Y - Y.map (starRingEnd ℂ) = (2 * I) • (Y.map Complex.im).map Complex.ofRealHom := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofRealHom_eq_coe, Complex.sub_conj]
  push_cast
  ring

private lemma w718220 {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (w072645 γ τ).map (starRingEnd ℂ) =
      γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ.map (starRingEnd ℂ) +
        γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [w072645, Matrix.mul_apply, map_sum]

private lemma w420920 {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (w067932 γ τ).map (starRingEnd ℂ) =
      γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * τ.map (starRingEnd ℂ) +
        γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [w067932, Matrix.mul_apply, map_sum]

theorem w206907 : w998009 := by
  intro g γ hγ τ hτ
  obtain ⟨hAC, hBD, hAD, hDA⟩ := w409022 hγ
  by_cases w557112 : (w072645 γ τ).det = 0
  · rcases isEmpty_or_nonempty (Fin g) with hg | hg
    · rw [det_isEmpty] at w557112
      exact absurd w557112 one_ne_zero
    · have hinv : (w072645 γ τ)⁻¹ = 0 :=
        nonsing_inv_apply_not_isUnit _ (by rw [isUnit_iff_ne_zero, not_not]; exact w557112)
      rw [w078386, hinv, Matrix.mul_zero, w557112]
      simp
  · have hu : IsUnit (w072645 γ τ).det := isUnit_iff_ne_zero.2 w557112
    have w925897 : τᵀ = τ := hτ.1
    have w616022 : (τ.map (starRingEnd ℂ))ᵀ = τ.map (starRingEnd ℂ) := by
      rw [← transpose_map, w925897]
    have h1 := w501303 hAC hBD hAD hDA (τ.map (starRingEnd ℂ)) τ
    have h2 := w501303 hAC hBD hAD hDA (τ.map (starRingEnd ℂ))
      (τ.map (starRingEnd ℂ))
    rw [w616022, sub_self, sub_eq_zero, ← w420920, ← w718220] at h2
    rw [w616022, ← w420920, ← w072645, ← w067932,
      ← w718220] at h1
    have w873591 : ((w072645 γ τ).map (starRingEnd ℂ)).det =
        starRingEnd ℂ (w072645 γ τ).det :=
      (RingHom.map_det (starRingEnd ℂ) _).symm
    have w108786 : IsUnit ((w072645 γ τ).map (starRingEnd ℂ)).det := by
      rw [w873591, isUnit_iff_ne_zero, map_ne_zero]
      exact w557112
    have w540962 : w078386 γ τ * w072645 γ τ = w067932 γ τ :=
      nonsing_inv_mul_cancel_right _ _ hu
    have w755456 : (w078386 γ τ).map (starRingEnd ℂ) =
        (w067932 γ τ).map (starRingEnd ℂ) *
          ((w072645 γ τ).map (starRingEnd ℂ))⁻¹ := by
      rw [← w540962, Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ w108786]
    have key : ((w072645 γ τ).map (starRingEnd ℂ))ᵀ *
        (w078386 γ τ - (w078386 γ τ).map (starRingEnd ℂ)) *
          w072645 γ τ = τ - τ.map (starRingEnd ℂ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ (w078386 γ τ), w540962, w755456,
        ← Matrix.mul_assoc, ← h2, mul_nonsing_inv_cancel_right _ _ w108786, ← neg_sub, h1, neg_sub]
    have hd := congrArg Matrix.det key
    have w688553 : ∀ Y : Matrix (Fin g) (Fin g) ℝ,
        (Y.map Complex.ofRealHom).det = ((Y.det : ℝ) : ℂ) := fun Y => (RingHom.map_det _ Y).symm
    rw [det_mul, det_mul, det_transpose, w041609, w041609, det_smul, det_smul, w873591,
      w688553, w688553] at hd
    have w310647 : (2 * I) ^ Fintype.card (Fin g) ≠ 0 := pow_ne_zero _ (by simp)
    have h3 : ((‖(w072645 γ τ).det‖ ^ 2 *
        ((w078386 γ τ).map Complex.im).det : ℝ) : ℂ) = ((τ.map Complex.im).det : ℝ) := by
      apply mul_left_cancel₀ w310647
      rw [← hd]
      push_cast
      rw [← Complex.mul_conj']
      ring
    have hn : ‖(w072645 γ τ).det‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 w557112)
    rw [eq_div_iff hn, ← Complex.ofReal_injective h3]
    ring
