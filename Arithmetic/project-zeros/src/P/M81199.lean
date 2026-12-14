module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace w883580.Field.v690086.w993584

theorem w891026 {w465045 β w174256 nN w535036 : ℝ} (hT : 100 ≤ w465045) (hβ : 1 ≤ β) (w820497 : β ≤ w174256) (w595136 : 0 ≤ nN)
    (hN : nN ≤ w465045 ^ 6) (w416294 : 0 ≤ w535036) (hU : w535036 ≤ w465045 ^ 6) :
    w465045 ^ (-40 : ℤ) * (nN + w535036) / 2 + 12 * (β * w465045 ^ (-140 : ℤ)) / ((w465045 ^ (-40 : ℤ)) ^ 2 * w174256) +
      2 * w465045 ^ (-200 : ℤ) / w465045 ^ (-40 : ℤ) ≤ w465045 ^ (-31 : ℤ) := by
  have w404670 : 0 < w465045 := by linarith
  have w857782 : 1 ≤ w465045 := by linarith
  have w713276 : w465045 ≠ 0 := w404670.ne'
  have w801633 : 0 < w174256 := by linarith
  have hp : ∀ k : ℤ, 0 < w465045 ^ k := fun k => zpow_pos w404670 k
  have h1 : w465045 ^ (-40 : ℤ) * (nN + w535036) / 2 ≤ w465045 ^ (-34 : ℤ) := by
    have w911673 : w465045 ^ (-40 : ℤ) * w465045 ^ (6 : ℕ) = w465045 ^ (-34 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ w713276]; norm_num
    have a := mul_le_mul_of_nonneg_left hN (hp (-40)).le
    have b := mul_le_mul_of_nonneg_left hU (hp (-40)).le
    linarith
  have h2 : 12 * (β * w465045 ^ (-140 : ℤ)) / ((w465045 ^ (-40 : ℤ)) ^ 2 * w174256) ≤ 12 * w465045 ^ (-60 : ℤ) := by
    have hsq : (w465045 ^ (-40 : ℤ)) ^ 2 * w465045 ^ (-60 : ℤ) = w465045 ^ (-140 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ w713276]; norm_num
    have hq : 0 < (w465045 ^ (-40 : ℤ)) ^ 2 * w465045 ^ (-60 : ℤ) := by
      have := hp (-40); have := hp (-60); positivity
    have hd : 0 < (w465045 ^ (-40 : ℤ)) ^ 2 * w174256 := by
      have := hp (-40); positivity
    rw [div_le_iff₀ hd, ← hsq]
    have c := mul_le_mul_of_nonneg_left w820497 hq.le
    nlinarith
  have h3 : 2 * w465045 ^ (-200 : ℤ) / w465045 ^ (-40 : ℤ) = 2 * w465045 ^ (-160 : ℤ) := by
    rw [div_eq_iff (hp _).ne', mul_assoc, ← zpow_add₀ w713276]; norm_num
  have w264636 : w465045 ^ (-60 : ℤ) ≤ w465045 ^ (-34 : ℤ) := zpow_le_zpow_right₀ w857782 (by norm_num)
  have w911513 : w465045 ^ (-160 : ℤ) ≤ w465045 ^ (-34 : ℤ) := zpow_le_zpow_right₀ w857782 (by norm_num)
  have h31 : w465045 ^ (3 : ℕ) * w465045 ^ (-34 : ℤ) = w465045 ^ (-31 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ w713276]; norm_num
  have hc : (100 : ℝ) ^ 3 ≤ w465045 ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
  have w147580 : (15 : ℝ) ≤ w465045 ^ 3 := by linarith
  have d := mul_le_mul_of_nonneg_right w147580 (hp (-34)).le
  linarith

theorem w022318 {w465045 η β : ℝ} (hT : 0 < w465045) (hη : w465045⁻¹ ≤ η) (w387727 : η ≤ 1) (hβ : 0 ≤ β) :
    β / (2 * w465045) ≤ (1 - Real.exp (-η)) * β := by
  have w458178 : 0 < η := lt_of_lt_of_le (inv_pos.mpr hT) hη
  have hE : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  have hinv : (Real.exp η)⁻¹ ≤ (1 + η)⁻¹ := inv_anti₀ (by linarith) hE
  have hk : (1 + η)⁻¹ ≤ 1 - η / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  have hc : w465045⁻¹ / 2 ≤ 1 - Real.exp (-η) := by
    rw [Real.exp_neg]; linarith
  have he : β / (2 * w465045) = (w465045⁻¹ / 2) * β := by
    rw [div_eq_mul_inv, mul_inv]; ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hc hβ

theorem w636347 {w465045 : ℝ} (hT : 2 ≤ w465045) : 2 * w465045 ^ (-31 : ℤ) ≤ w465045 ^ (-30 : ℤ) := by
  have w404670 : 0 < w465045 := by linarith
  have h : w465045 ^ (-30 : ℤ) = w465045 ^ (-31 : ℤ) * w465045 := by
    rw [← zpow_add_one₀ w404670.ne']; norm_num
  have hp := zpow_pos w404670 (-31 : ℤ)
  rw [h]; nlinarith

end w883580.Field.v690086.w993584
