module
public import P.M48366

@[expose] public section

noncomputable section

namespace w920300.Base.w187325

open w883580 w920300.w648824

theorem w288203 (sc : w816080) (w890153 : w841544 sc) (ϖ : ℝ) (hϖ : sc.T ≤ ϖ) :
    3 * (4 * v670591 sc 5 + 20 * v670591 sc 5 + 100 / ϖ) ≤ v670591 sc 6 := by
  have w404670 : (10 : ℝ) ^ 5000 ≤ sc.T := w890153.1
  have w735590 : 0 < sc.T := lt_of_lt_of_le (by positivity) w404670
  set u : ℝ := sc.T ^ (1 / 729 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos w735590 _
  have w462571 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 729) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w735590.le]
    congr 1
    ring
  have w337467 : v670591 sc 5 = (u ^ 3)⁻¹ := by
    rw [← w462571, ← Real.rpow_neg w735590.le]
    unfold v670591
    norm_num
  have w439291 : v670591 sc 6 = (u ^ 1)⁻¹ := by
    rw [← w462571, ← Real.rpow_neg w735590.le]
    unfold v670591
    norm_num
  have w000959 : sc.T = u ^ 729 := by
    rw [← w462571]
    norm_num
  have w814052 : (20 : ℝ) ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 729 < 20 ^ 729 := pow_lt_pow_left₀ hlt hu0.le (by norm_num)
    have h2 : (20 : ℝ) ^ 729 ≤ (10 ^ 2) ^ 729 := pow_le_pow_left₀ (by norm_num) (by norm_num) 729
    have h3 : ((10 : ℝ) ^ 2) ^ 729 < 10 ^ 5000 := by
      rw [← pow_mul]
      exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
    have w414016 : sc.T < sc.T :=
      calc sc.T = u ^ 729 := w000959
        _ < 20 ^ 729 := h1
        _ ≤ (10 ^ 2) ^ 729 := h2
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := w404670
    exact lt_irrefl _ w414016
  have hu3 : u ^ 3 ≤ ϖ := by
    refine le_trans ?_ hϖ
    rw [w000959]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have w058946 : 0 < u ^ 3 := by positivity
  have w715732 : 100 / ϖ ≤ 100 * (u ^ 3)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ w058946 hu3) (by norm_num)
  have hu2 : (400 : ℝ) ≤ u ^ 2 := by nlinarith
  have w575868 : (u ^ 2)⁻¹ ≤ (400 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hu2
  have hx : 372 * (u ^ 3)⁻¹ ≤ (u ^ 1)⁻¹ := by
    have e1 : 372 * (u ^ 3)⁻¹ = (372 * (u ^ 2)⁻¹) * (u ^ 1)⁻¹ := by
      rw [show u ^ 3 = u ^ 2 * u ^ 1 by ring, mul_inv]
      ring
    rw [e1]
    have w030319 : 372 * (u ^ 2)⁻¹ ≤ 1 := by
      have : (372 : ℝ) * (400 : ℝ)⁻¹ ≤ 1 := by norm_num
      nlinarith
    calc (372 * (u ^ 2)⁻¹) * (u ^ 1)⁻¹ ≤ 1 * (u ^ 1)⁻¹ :=
          mul_le_mul_of_nonneg_right w030319 (by positivity)
      _ = (u ^ 1)⁻¹ := one_mul _
  rw [w337467, w439291]
  linarith

end w920300.Base.w187325
