module
public import P.M09698

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w923998

open w883580

theorem w666324 (C : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : w816080) (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    4 * (20 * w648824.v670591 sc 5 + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ))) ≤ w648824.v670591 sc 6 ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 2 * Θ ^ 2 →
        w648824.v670591 sc 5 + x * (4 * (20 * w648824.v670591 sc 5 + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ)))) ≤ w648824.v670591 sc 6 := by
  refine ⟨729 * (C + 4), fun c hc sc Θ hΘ w731313 => ?_⟩
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) w731313
  set y : ℝ := sc.T ^ ((1 : ℝ) / 729) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos w404670 _
  have w462571 : ∀ k : ℕ, sc.T ^ (-((1 : ℝ) / 729 * k)) = (y ^ k)⁻¹ := by
    intro k
    rw [Real.rpow_neg w404670.le, hy, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
  have w479424 : sc.T ^ (-(1 / 81 : ℝ)) = (y ^ 9)⁻¹ := by
    rw [← w462571]; norm_num
  have w574061 : w648824.v670591 sc 5 = (y ^ 3)⁻¹ := by
    rw [← w462571]; unfold w648824.v670591; norm_num
  have w727708 : w648824.v670591 sc 6 = (y ^ 1)⁻¹ := by
    rw [← w462571]; unfold w648824.v670591; norm_num
  have w883883 : Θ ^ (C + 4) ≤ y := by
    have h1 : (Θ ^ c) ^ ((1 : ℝ) / 729) ≤ y := Real.rpow_le_rpow (by positivity) w731313 (by norm_num)
    have h2 : (Θ ^ c) ^ ((1 : ℝ) / 729) = Θ ^ ((c : ℝ) / 729) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1
      ring
    have h3 : Θ ^ (((C + 4 : ℕ) : ℝ)) ≤ Θ ^ ((c : ℝ) / 729) := by
      apply Real.rpow_le_rpow_of_exponent_le w650868
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : (C + 4) * 729 ≤ c)
    rw [Real.rpow_natCast] at h3
    rw [h2] at h1
    linarith
  have hPc : 1 ≤ Θ ^ C := one_le_pow₀ w650868
  have w472762 : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
  have w155282 : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by norm_num) hΘ 2
  have hy1 : Θ ^ C * Θ ^ 4 ≤ y := by rw [← pow_add]; exact w883883
  have w726338 : Θ ^ 4 ≤ Θ ^ C * Θ ^ 4 := le_mul_of_one_le_left (by positivity) hPc
  have w099918 : Θ ^ C ≤ y := by nlinarith
  have w777271 : 2 * Θ ^ 2 ≤ Θ ^ 4 := by nlinarith [show Θ ^ 4 = Θ ^ 2 * Θ ^ 2 by ring]
  have hxy : 2 * Θ ^ 2 ≤ y := by linarith
  have w007620 : 100 ≤ y := by nlinarith
  have w849434 : y ≤ y ^ 6 := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w095637 : 0 ≤ y ^ 6 := by positivity
  have hz : 0 ≤ (y ^ 9)⁻¹ := by positivity
  have a3 : (y ^ 3)⁻¹ = y ^ 6 * (y ^ 9)⁻¹ := by field_simp <;> ring
  have a1 : (y ^ 1)⁻¹ = y ^ 8 * (y ^ 9)⁻¹ := by field_simp <;> ring
  have w626904 : 80 * y ^ 6 + 4 * Θ ^ C ≤ 84 * y ^ 6 := by linarith
  have w470346 : 85 * y ^ 7 ≤ y ^ 8 := by
    have e : y ^ 8 = y ^ 7 * y := by ring
    rw [e]
    nlinarith [pow_nonneg hy0.le 7]
  have w710631 : y ^ 6 ≤ y ^ 7 := by
    have e : y ^ 7 = y ^ 6 * y := by ring
    rw [e]
    nlinarith
  constructor
  · rw [w574061, w727708, w479424, a3, a1]
    have w903881 : 0 ≤ y ^ 7 := by positivity
    have w456038 : 80 * y ^ 6 + 4 * Θ ^ C ≤ y ^ 8 := by linarith
    calc 4 * (20 * (y ^ 6 * (y ^ 9)⁻¹) + Θ ^ C * (y ^ 9)⁻¹) = (80 * y ^ 6 + 4 * Θ ^ C) * (y ^ 9)⁻¹ := by ring
      _ ≤ y ^ 8 * (y ^ 9)⁻¹ := mul_le_mul_of_nonneg_right w456038 hz
  · intro x hx0 hx
    rw [w574061, w727708, w479424, a3, a1]
    have s1 : x * (80 * y ^ 6 + 4 * Θ ^ C) ≤ y * (84 * y ^ 6) :=
      mul_le_mul (by linarith) w626904 (by positivity) (by linarith)
    have key : y ^ 6 + x * (80 * y ^ 6 + 4 * Θ ^ C) ≤ y ^ 8 := by
      have e : y * (84 * y ^ 6) = 84 * y ^ 7 := by ring
      linarith
    calc y ^ 6 * (y ^ 9)⁻¹ + x * (4 * (20 * (y ^ 6 * (y ^ 9)⁻¹) + Θ ^ C * (y ^ 9)⁻¹))
        = (y ^ 6 + x * (80 * y ^ 6 + 4 * Θ ^ C)) * (y ^ 9)⁻¹ := by ring
      _ ≤ y ^ 8 * (y ^ 9)⁻¹ := mul_le_mul_of_nonneg_right key hz

end w920300.Filter.w923998
