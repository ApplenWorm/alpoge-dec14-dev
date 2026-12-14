module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace w883580.Field.v690086.w993584.w874189


theorem w054150 {w687485 T β Q : ℝ} (hT : 100 ≤ w687485) (w414016 : T = w687485 ^ 30) (hβ : 0 < β) (w307765 : 0 ≤ Q) (hQ : Q ≤ T) :
    Q * (20 * β * T ^ (-20 : ℤ)) ≤ β * w687485 ^ (-140 : ℤ) := by
  have w846707 : 0 < w687485 := by linarith
  have h1 : (1 : ℝ) ≤ w687485 := by linarith
  have e1 : T ^ (-20 : ℤ) = (w687485 ^ 600)⁻¹ := by
    rw [w414016, ← zpow_natCast, ← zpow_mul]; norm_num
  have e2 : w687485 ^ (-140 : ℤ) = (w687485 ^ 140)⁻¹ := by
    rw [zpow_neg]; norm_num
  have hQ' : Q ≤ w687485 ^ 30 := w414016 ▸ hQ
  have w619423 : (100 : ℝ) ≤ w687485 ^ 430 := le_trans hT (le_self_pow₀ h1 (by norm_num))
  have key : 20 * Q * w687485 ^ 140 ≤ w687485 ^ 600 := by
    have hs : w687485 ^ 600 = w687485 ^ 30 * w687485 ^ 140 * w687485 ^ 430 := by ring
    have hp : 0 < w687485 ^ 140 := by positivity
    have hp2 : 0 < w687485 ^ 30 * w687485 ^ 140 := by positivity
    rw [hs]
    nlinarith
  rw [e1, e2, show Q * (20 * β * (w687485 ^ 600)⁻¹) = β * (20 * Q / w687485 ^ 600) by ring]
  gcongr
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

theorem w175275 {w687485 T x : ℝ} (hT : 100 ≤ w687485) (w414016 : T = w687485 ^ 30) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ w687485 ^ 6) :
    (x + 1) * T ^ (-8 : ℤ) ≤ w687485 ^ (-200 : ℤ) := by
  have w846707 : 0 < w687485 := by linarith
  have h1 : (1 : ℝ) ≤ w687485 := by linarith
  have e1 : T ^ (-8 : ℤ) = (w687485 ^ 240)⁻¹ := by
    rw [w414016, ← zpow_natCast, ← zpow_mul]; norm_num
  have e2 : w687485 ^ (-200 : ℤ) = (w687485 ^ 200)⁻¹ := by
    rw [zpow_neg]; norm_num
  have h3 : (1 : ℝ) ≤ w687485 ^ 3 := one_le_pow₀ h1
  have hx3 : x ≤ w687485 ^ 3 := by
    have w911673 : w687485 ^ 6 = (w687485 ^ 3) ^ 2 := by ring
    nlinarith
  have w619423 : (100 : ℝ) ≤ w687485 ^ 37 := le_trans hT (le_self_pow₀ h1 (by norm_num))
  have key : (x + 1) * w687485 ^ 200 ≤ w687485 ^ 240 := by
    have hs : w687485 ^ 240 = w687485 ^ 3 * w687485 ^ 200 * w687485 ^ 37 := by ring
    have hp : 0 < w687485 ^ 200 := by positivity
    have hp2 : 0 < w687485 ^ 3 * w687485 ^ 200 := by positivity
    rw [hs]
    nlinarith
  rw [e1, e2, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact key

theorem w037329 {w687485 T β w174256 x : ℝ} (hT : 100 ≤ w687485) (w414016 : T = w687485 ^ 30) (hβ : 0 < β) (w801633 : 0 ≤ w174256)
    (w820497 : w174256 ≤ β * w687485 ^ 2) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ w687485 ^ 6) :
    w687485 ^ (-40 : ℤ) * w174256 * ((x + 1) * T ^ (-8 : ℤ)) ≤ β * w687485 ^ (-140 : ℤ) := by
  have w846707 : 0 < w687485 := by linarith
  have h1 : (1 : ℝ) ≤ w687485 := by linarith
  have hn := w175275 hT w414016 hx0 hx
  have ha : 0 ≤ (x + 1) * T ^ (-8 : ℤ) := by
    have : 0 < T := by rw [w414016]; positivity
    positivity
  have w988032 : w687485 ^ (-40 : ℤ) = (w687485 ^ 40)⁻¹ := by rw [zpow_neg]; norm_num
  have w895369 : w687485 ^ (-200 : ℤ) = (w687485 ^ 200)⁻¹ := by rw [zpow_neg]; norm_num
  have w473081 : w687485 ^ (-140 : ℤ) = (w687485 ^ 140)⁻¹ := by rw [zpow_neg]; norm_num
  rw [w895369] at hn
  rw [w988032, w473081]
  calc (w687485 ^ 40)⁻¹ * w174256 * ((x + 1) * T ^ (-8 : ℤ))
      ≤ (w687485 ^ 40)⁻¹ * (β * w687485 ^ 2) * (w687485 ^ 200)⁻¹ := by gcongr
    _ = β * (w687485 ^ 238)⁻¹ := by field_simp
    _ ≤ β * (w687485 ^ 140)⁻¹ := by
        gcongr <;> first | exact h1 | norm_num

theorem w408000 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have w404670 : 0 < T := by linarith
  have h1 : (1 : ℝ) ≤ T := by linarith
  have p : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ h1
  have hsq : (10000 : ℝ) ≤ T ^ 2 := by nlinarith
  have w008945 : 1 + h ≤ T ^ 64 := by
    have q : T ^ 64 = T ^ 62 * T ^ 2 := by ring
    rw [q]
    nlinarith
  calc Real.log (1 + h) ≤ Real.log (T ^ 64) := Real.log_le_log (by linarith) w008945
    _ = 64 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 64 * (T - 1) := by gcongr; exact Real.log_le_sub_one_of_pos w404670
    _ ≤ T ^ 2 := by nlinarith

end w883580.Field.v690086.w993584.w874189
