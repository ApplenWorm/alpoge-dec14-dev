module

public import P.M45620

@[expose] public section

namespace w387988.w593100

open WeierstrassCurve

private theorem w882714 {W : WeierstrassCurve ℂ} (hΔ : W.Δ ≠ 0) : 0 < w019674 W := by
  rcases eq_or_ne W.c₄ 0 with h₄ | h₄
  · have h₆ : W.c₆ ≠ 0 := by
      rintro h₆
      apply hΔ
      have h := W.c_relation
      rw [h₄, h₆] at h
      simpa using h
    exact lt_max_of_lt_right (pow_pos (norm_pos_iff.2 h₆) 2)
  · exact lt_max_of_lt_left (pow_pos (norm_pos_iff.2 h₄) 3)

private theorem w319478 {W : WeierstrassCurve ℂ} (hΔ : W.Δ ≠ 0) :
    w019674 W ≤ 1729 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ := by
  have hM : 1 ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ := le_max_left _ _
  have hD : 0 ≤ ‖W.Δ‖ := norm_nonneg _
  have h₄ : ‖W.c₄‖ ^ 3 ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ := by
    have h : ‖W.c₄‖ ^ 3 = ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ := by
      rw [← norm_pow, ← norm_mul, div_mul_cancel₀ _ hΔ]
    rw [h]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hD
  have h₆ : ‖W.c₆‖ ^ 2 ≤ ‖W.c₄‖ ^ 3 + 1728 * ‖W.Δ‖ := by
    have h : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
    calc ‖W.c₆‖ ^ 2 = ‖W.c₄ ^ 3 - 1728 * W.Δ‖ := by rw [← norm_pow, h]
      _ ≤ ‖W.c₄ ^ 3‖ + ‖1728 * W.Δ‖ := norm_sub_le _ _
      _ = ‖W.c₄‖ ^ 3 + 1728 * ‖W.Δ‖ := by rw [norm_pow, norm_mul]; norm_num
  have w682920 : ‖W.Δ‖ ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ := le_mul_of_one_le_left hD hM
  exact max_le (by nlinarith) (by nlinarith)

theorem w168229 : w174048 := by
  intro hU hR hC₀ w742125 W p T hΔ hp hp3 hT
  obtain ⟨L, hL⟩ := hU W hΔ
  obtain ⟨L', w925595, hL'⟩ := hR W L p T hΔ hL hp hp3 hT
  have hS := w882714 hΔ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ha : 0 < w019674 W ^ (-(1 / 12 : ℝ)) := Real.rpow_pos_of_pos hS _
  have w967188 : (w019674 W ^ (-(1 / 12 : ℝ))) ^ 12 = (w019674 W)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS.le]
    norm_num [Real.rpow_neg_one]
  have w968821 : ∀ ω ∈ L'.lattice, ω ≠ 0 → w019674 W ^ (-(1 / 12 : ℝ)) / p ≤ ‖ω‖ := by
    intro ω hω w038838
    have h := w742125 W L hL _ (w925595 ω hω) (mul_ne_zero (by exact_mod_cast hp.ne_zero) w038838)
    rw [norm_mul, Complex.norm_natCast] at h
    rw [div_le_iff₀ hp0]
    linarith
  have hdisc : ‖w027482 L'‖ ≤ (w326254 : ℝ) * (p : ℝ) ^ 12 * w019674 W :=
    calc ‖w027482 L'‖
        ≤ (w326254 : ℝ) / (w019674 W ^ (-(1 / 12 : ℝ)) / p) ^ 12 :=
          hC₀ L' _ (div_pos ha hp0) w968821
      _ = (w326254 : ℝ) * (p : ℝ) ^ 12 * w019674 W := by
          rw [div_pow, w967188, div_div_eq_mul_div, div_inv_eq_mul]
  have hconst : 1729 * (w326254 : ℝ) ≤ w719786 := by
    norm_num [w326254, w719786]
  have w853198 : 0 < ‖W.Δ‖ := norm_pos_iff.2 hΔ
  have h : 1 * ‖W.Δ‖ ≤ (w719786 : ℝ) * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ *
      ‖w546650 W p T‖ * ‖W.Δ‖ :=
    calc 1 * ‖W.Δ‖ = ‖w027482 L'‖ * ‖w546650 W p T‖ := by
          rw [one_mul, ← norm_mul, hL']
      _ ≤ (w326254 : ℝ) * (p : ℝ) ^ 12 * w019674 W * ‖w546650 W p T‖ := by gcongr
      _ ≤ (w326254 : ℝ) * (p : ℝ) ^ 12 * (1729 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖) *
          ‖w546650 W p T‖ := by gcongr; exact w319478 hΔ
      _ = 1729 * (w326254 : ℝ) * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ *
          ‖w546650 W p T‖ * ‖W.Δ‖ := by ring
      _ ≤ _ := by gcongr
  exact le_of_mul_le_mul_right h w853198

end w387988.w593100
