module

public import Mathlib

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928.w703493

theorem w099409 {T Θ o N₃ N₄ : ℝ} (hT : 100 ≤ T) (hΘ : 100 ≤ Θ) (w671688 : Θ ^ 602000 ≤ T) (ho : 0 ≤ o)
    (ho' : o ≤ T ^ (-(3 / 5 : ℝ))) (hN₃ : 1 ≤ N₃) (w767841 : N₃ ≤ Θ ^ 301) (w563458 : 1 ≤ N₄) :
    Θ ^ 3 * o + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧ N₃ ≤ T ^ (1 / 2000 : ℝ) ∧
      Real.sqrt N₃ * (Θ ^ 3 * o + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
      Real.sqrt N₄ * (Real.sqrt N₃ * (Θ ^ 3 * o + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ))) +
          T ^ (-(9 / 10 : ℝ)) ≤ Θ ^ 100 * Real.sqrt (N₃ * N₄) * (o + T ^ (-(9 / 10 : ℝ))) := by
  have w404670 : 0 < T := by linarith
  have w650868 : 1 ≤ Θ := by linarith
  set u : ℝ := T ^ (-(1 / 10 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos w404670 _
  have hu1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have w462571 : ∀ k : ℕ, T ^ (-((k : ℝ) / 10)) = u ^ k := by
    intro k
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    congr 1
    ring
  have h5 : T ^ (-(1 / 2 : ℝ)) = u ^ 5 := by rw [← w462571 5]; norm_num
  have w911673 : T ^ (-(3 / 5 : ℝ)) = u ^ 6 := by rw [← w462571 6]; norm_num
  have w004267 : T ^ (-(9 / 10 : ℝ)) = u ^ 9 := by rw [← w462571 9]; norm_num
  have w754179 : u ^ 10 * T = 1 := by
    rw [← w462571 10]
    have e : (-(((10 : ℕ) : ℝ) / 10)) = -1 := by norm_num
    rw [e, Real.rpow_neg_one, inv_mul_cancel₀ w404670.ne']
  set a : ℝ := Θ ^ 154 * u with w112074
  have ha0 : 0 ≤ a := by positivity
  have ha : a ≤ 1 / 4 := by
    have hb : Θ ^ 1540 * 4 ^ 10 ≤ T := by
      calc Θ ^ 1540 * 4 ^ 10 ≤ Θ ^ 1540 * Θ ^ 10 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (by norm_num) (by linarith) 10
        _ = Θ ^ 1550 := by ring
        _ ≤ Θ ^ 602000 := pow_le_pow_right₀ w650868 (by norm_num)
        _ ≤ T := w671688
    have e : a ^ 10 * T = Θ ^ 1540 * (u ^ 10 * T) := by rw [w112074]; ring
    rw [w754179, mul_one] at e
    have h1 : (a ^ 10 * 4 ^ 10) * T ≤ 1 * T := by
      have : (a ^ 10 * 4 ^ 10) * T = (a ^ 10 * T) * 4 ^ 10 := by ring
      rw [this, e]
      linarith
    have h2 : a ^ 10 * 4 ^ 10 ≤ 1 := le_of_mul_le_mul_right h1 w404670
    have h3 : a ^ 10 ≤ (1 / 4) ^ 10 := by
      have : ((1 : ℝ) / 4) ^ 10 = 1 / 4 ^ 10 := by norm_num
      rw [this, le_div_iff₀ (by positivity)]
      exact h2
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h3
  have w265392 : u ^ 4 ≤ u := pow_le_of_le_one hu0.le hu1 (by norm_num)
  have w573712 : u ≤ a := by
    rw [w112074]
    exact le_mul_of_one_le_left hu0.le (one_le_pow₀ w650868)
  have w134156 : Θ ^ 3 * u ≤ a := by
    rw [w112074]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w650868 (by norm_num)) hu0.le
  have w440220 : Θ ^ 151 * u ^ 4 ≤ a := by
    rw [w112074]
    exact mul_le_mul (pow_le_pow_right₀ w650868 (by norm_num)) w265392 (by positivity) (by positivity)
  rw [w911673] at ho'
  rw [h5, w004267]
  have w150750 : 0 ≤ u ^ 5 := by positivity
  have p1 : Θ ^ 3 * o ≤ Θ ^ 3 * u ^ 6 := mul_le_mul_of_nonneg_left ho' (by positivity)
  have w087246 : Θ ^ 3 * u ^ 6 ≤ (1 / 4) * u ^ 5 := by
    have : Θ ^ 3 * u ^ 6 = (Θ ^ 3 * u) * u ^ 5 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (w134156.trans ha) w150750
  have w105579 : u ^ 9 ≤ (1 / 4) * u ^ 5 := by
    have : u ^ 9 = u ^ 4 * u ^ 5 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right ((w265392.trans w573712).trans ha) w150750
  have w874173 : Real.sqrt N₃ ≤ Θ ^ 151 := by
    have h := Real.sqrt_le_sqrt (show N₃ ≤ (Θ ^ 151) ^ 2 by
      calc N₃ ≤ Θ ^ 301 := w767841
        _ ≤ Θ ^ 302 := pow_le_pow_right₀ w650868 (by norm_num)
        _ = (Θ ^ 151) ^ 2 := by ring)
    rwa [Real.sqrt_sq (by positivity)] at h
  have w116903 : 0 ≤ Θ ^ 3 * o + u ^ 9 := by positivity
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ Θ ^ 602000) w671688 (by norm_num : (0 : ℝ) ≤ 1 / 2000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show ((602000 : ℕ) : ℝ) * (1 / 2000) = ((301 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    linarith
  · have r1 : Real.sqrt N₃ * (Θ ^ 3 * o + u ^ 9) ≤ Θ ^ 151 * (Θ ^ 3 * u ^ 6 + u ^ 9) :=
      mul_le_mul w874173 (by linarith) w116903 (by positivity)
    have r2 : Θ ^ 151 * (Θ ^ 3 * u ^ 6 + u ^ 9) = (Θ ^ 154 * u) * u ^ 5 + (Θ ^ 151 * u ^ 4) * u ^ 5 := by ring
    have w080042 : (Θ ^ 154 * u) * u ^ 5 ≤ (1 / 4) * u ^ 5 := mul_le_mul_of_nonneg_right ha w150750
    have w773159 : (Θ ^ 151 * u ^ 4) * u ^ 5 ≤ (1 / 4) * u ^ 5 := mul_le_mul_of_nonneg_right (w440220.trans ha) w150750
    linarith
  · set b : ℝ := u ^ 9 with w749989
    have hb : 0 ≤ b := by positivity
    have h3 : 1 ≤ Real.sqrt N₃ := Real.one_le_sqrt.mpr hN₃
    have h4 : 1 ≤ Real.sqrt N₄ := Real.one_le_sqrt.mpr w563458
    rw [Real.sqrt_mul (by linarith : (0 : ℝ) ≤ N₃)]
    set w862646 := Real.sqrt N₃
    set w023185 := Real.sqrt N₄
    have hP : 1 ≤ w862646 * w023185 := one_le_mul_of_one_le_of_one_le h3 h4
    have w501123 : w023185 ≤ w862646 * w023185 := le_mul_of_one_le_left (by linarith) h3
    have w285456 : Θ ^ 3 ≤ Θ ^ 100 := pow_le_pow_right₀ w650868 (by norm_num)
    have w083254 : (3 : ℝ) ≤ Θ ^ 100 := le_trans (by linarith) (le_self_pow₀ w650868 (by norm_num))
    have s1 : (w862646 * w023185) * (Θ ^ 3 * o) ≤ (w862646 * w023185) * (Θ ^ 100 * o) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w285456 ho) (by positivity)
    have s2 : w023185 * b ≤ (w862646 * w023185) * b := mul_le_mul_of_nonneg_right w501123 hb
    have w624511 : b ≤ (w862646 * w023185) * b := le_mul_of_one_le_left hb hP
    have w886459 : 3 * ((w862646 * w023185) * b) ≤ Θ ^ 100 * ((w862646 * w023185) * b) := mul_le_mul_of_nonneg_right w083254 (by positivity)
    have e1 : w023185 * (w862646 * (Θ ^ 3 * o + b) + b) + b = (w862646 * w023185) * (Θ ^ 3 * o) + (w862646 * w023185) * b + w023185 * b + b := by ring
    have e2 : Θ ^ 100 * (w862646 * w023185) * (o + b) = (w862646 * w023185) * (Θ ^ 100 * o) + Θ ^ 100 * ((w862646 * w023185) * b) := by ring
    rw [e1, e2]
    linarith

end w920300.v468098.w167928.w703493
