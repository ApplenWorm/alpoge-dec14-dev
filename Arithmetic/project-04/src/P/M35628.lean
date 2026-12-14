module
public import P.M14107
public import P.M82330
public import P.M99409

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

theorem w023369 {L : Type} [Field L] [NumberField L] {ρ j₁ j₂ : L}
    {p N A : ℕ} {B C : ℝ} {g : HeightOneSpectrum (𝓞 L) → ℝ} (hp : 1 ≤ p) (hN : 0 < N)
    (hBC : B ≤ C) (hA : (A / p : ℝ) ≤ B * N) (hρ : ρ ≠ 0) (hg : ∀ w, 0 ≤ g w)
    (w169087 : ∀ w, w100872 p A N ρ j₁ j₂ w (g w))
    (w075085 : ∀ σ : L →+* ℂ,
      log ‖σ ρ‖ ≤ C * N * (log⁺ ‖σ j₁‖ + log⁺ ‖σ j₂‖ + log p ^ 3)) :
    (∑ᶠ w, g w * log (Ideal.absNorm w.asIdeal : ℝ)) / finrank ℚ L ≤
      C * (ht j₁ + ht j₂ + log p ^ 3) := by
  classical
  set d : ℝ := (finrank ℚ L : ℝ) with hd
  set S := ∑ᶠ w, g w * log (Ideal.absNorm w.asIdeal : ℝ)
  set P₁ := ∑ᶠ w : HeightOneSpectrum (𝓞 L),
    max 0 (-(w698702 w j₁ : ℝ)) * log (Ideal.absNorm w.asIdeal : ℝ) with hP₁
  set P₂ := ∑ᶠ w : HeightOneSpectrum (𝓞 L),
    max 0 (-(w698702 w j₂ : ℝ)) * log (Ideal.absNorm w.asIdeal : ℝ) with hP₂
  have hG := w428371 hN hg w169087
  rw [w461980 hρ] at hG
  have hH₁ := w637834 j₁
  have hH₂ := w637834 j₂
  have w854443 : 0 ≤ P₁ := finsum_nonneg fun w =>
    mul_nonneg (le_max_left _ _) (Real.log_natCast_nonneg _)
  have w672357 : 0 ≤ P₂ := finsum_nonneg fun w =>
    mul_nonneg (le_max_left _ _) (Real.log_natCast_nonneg _)
  have hcard : (Fintype.card (L →+* ℂ) : ℝ) = d := by
    rw [hd, NumberField.Embeddings.card L ℂ]
  have hsum : ∑ σ : L →+* ℂ, log ‖σ ρ‖ ≤
      C * N * (∑ σ : L →+* ℂ, log⁺ ‖σ j₁‖ + ∑ σ : L →+* ℂ, log⁺ ‖σ j₂‖ + d * log p ^ 3) := by
    calc ∑ σ : L →+* ℂ, log ‖σ ρ‖
        ≤ ∑ σ : L →+* ℂ, C * N * (log⁺ ‖σ j₁‖ + log⁺ ‖σ j₂‖ + log p ^ 3) :=
          Finset.sum_le_sum fun σ _ => w075085 σ
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have w128625 : (0 : ℝ) < N := by exact_mod_cast hN
  have w372449 : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have w942459 : (0 : ℝ) ≤ (A / p : ℝ) := by positivity
  have hAC : (A / p : ℝ) ≤ C * N := hA.trans (mul_le_mul_of_nonneg_right hBC w128625.le)
  have w204088 : (A / p : ℝ) * (P₁ + P₂) ≤ C * N * (P₁ + P₂) :=
    mul_le_mul_of_nonneg_right hAC (add_nonneg w854443 w672357)
  have w036682 : (N : ℝ) * S ≤ (N : ℝ) * (d * (C * (ht j₁ + ht j₂ + log p ^ 3))) := by
    have : (N : ℝ) * (d * (C * (ht j₁ + ht j₂ + log p ^ 3))) =
        C * N * (d * ht j₁ + d * ht j₂ + d * log p ^ 3) := by ring
    rw [this, hH₁, hH₂]
    linarith
  have hS : S ≤ d * (C * (ht j₁ + ht j₂ + log p ^ 3)) := le_of_mul_le_mul_left w036682 w128625
  rw [div_le_iff₀ w372449]
  linarith

end w387988
