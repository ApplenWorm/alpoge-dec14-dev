module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace w920300.w196431.w297768

theorem w259820 {N r r' H ε e κ : ℝ} {K : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (hr' : 1 ≤ r')
    (hH : 0 ≤ H) (hε : 0 < ε) (w316566 : ε ≤ 1) (he : 0 < e) (w741042 : e ≤ (ε / (40 * N * r * r')) ^ 4)
    (hκ : 0 ≤ κ)
    (hK1 : 152 * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1)
    (hK2 : 152 * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) ≤ K) :
    e + 2 * κ ≤ 1 ∧
    2 * N * r * r' + ε / 2 + 2 * κ * N * (8 * N * r * r' / e) ≤ 8 * N * r * r' / e * e ∧
    2 * N * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) + 2 * κ * N * (8 * N * r * r' / e) ≤
      ε / 2 ∧
    8 * N * r * r' / e * (N * H) + N * (H + r * r) + N * (r * r) < K * (ε / 2) := by
  have w595136 : 0 ≤ N := by linarith
  have hr0 : 0 ≤ r := by linarith
  have w424520 : 0 ≤ r' := by linarith
  have w271105 : N ≤ N * r := le_mul_of_one_le_right w595136 hr
  have w098258 : N * r ≤ N * r * r' := le_mul_of_one_le_right (by linarith) hr'
  have w299526 : r ≤ N * r := le_mul_of_one_le_left hr0 hN
  have hM1 : 1 ≤ N * r * r' := by linarith
  have hG : N * r * r' ≤ N * (H + 1) * r * r' := by
    rw [show N * (H + 1) * r * r' = N * r * r' * (H + 1) by ring]
    exact le_mul_of_one_le_right (by linarith) (by linarith)
  have w055025 : N * (H + 1) ≤ N * (H + 1) * r * r' := by
    rw [show N * (H + 1) * r * r' = N * (H + 1) * (r * r') by ring]
    exact le_mul_of_one_le_right (mul_nonneg w595136 (by linarith)) (one_le_mul_of_one_le_of_one_le hr hr')
  have hden : (0 : ℝ) < 40 * N * r * r' := by linarith
  have w846707 : 0 < ε / (40 * N * r * r') := div_pos hε hden
  have w276637 : ε / (40 * N * r * r') ≤ ε / 40 :=
    div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
  have w038255 : ε / (40 * N * r * r') ≤ 1 := by linarith
  have w404545 : (ε / (40 * N * r * r')) ^ 4 ≤ ε / (40 * N * r * r') :=
    pow_le_of_le_one w846707.le w038255 (by norm_num)
  have w497119 : 40 * e ≤ ε := by linarith
  have he1 : e ≤ 1 / 40 := by linarith
  obtain ⟨X, w836095⟩ : ∃ X, X = N * (H + 1) * r * r' / e := ⟨_, rfl⟩
  rw [← w836095] at hK1 hK2
  have hXe : X * e = N * (H + 1) * r * r' := by
    rw [w836095]
    exact div_mul_cancel₀ _ he.ne'
  have hGX : N * (H + 1) * r * r' ≤ X := by
    rw [w836095, le_div_iff₀ he]
    nlinarith
  have hX1 : 1 ≤ X := by linarith
  have w966046 : 0 < X := by linarith
  have hX2 : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
  have w555566 : X ^ 3 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
  have w380321 : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have w012057 : X ^ 1 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have w666438 : X ^ 1 ≤ X ^ 2 := pow_le_pow_right₀ hX1 (by norm_num)
  have w284504 : 1 ≤ X ^ 4 := one_le_pow₀ hX1
  have w438729 : 1 ≤ X ^ 3 := one_le_pow₀ hX1
  have hXC : X ^ 4 ≤ X ^ (152 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hX1 (show (4 : ℝ) ≤ 152 by norm_num)
    rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  obtain ⟨q, w072005⟩ : ∃ q, q = κ ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← w072005] at hK1
  have w190203 : 0 ≤ q := w072005 ▸ Real.rpow_nonneg hκ _
  have w151521 : κ = q ^ 4 := by
    rw [w072005, ← Real.rpow_natCast, ← Real.rpow_mul hκ]
    norm_num
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have w469301 : 152 * X ^ 4 * q ≤ 1 := by
    have h1 : q ≤ (K + 1) * q := le_mul_of_one_le_left w190203 (by linarith)
    have h2 : 152 * X ^ 4 ≤ 152 * X ^ (152 : ℝ) := by linarith
    calc 152 * X ^ 4 * q ≤ 152 * X ^ (152 : ℝ) * ((K + 1) * q) :=
          mul_le_mul h2 h1 w190203 (by linarith)
      _ ≤ 1 := hK1
  have w094685 : q ≤ 1 / 152 := by nlinarith [mul_le_mul_of_nonneg_right w284504 w190203]
  have w450747 : κ ≤ q := by
    rw [w151521]
    exact pow_le_of_le_one w190203 (by linarith) (by norm_num)
  have hKX : 152 * X ^ 4 ≤ K := by linarith
  have ha0 : 0 ≤ 8 * N * r * r' / e := div_nonneg (by linarith) he.le
  have hae : 8 * N * r * r' / e * e = 8 * N * r * r' := div_mul_cancel₀ _ he.ne'
  have w913887 : 8 * N * r * r' / e ≤ 8 * X := by
    rw [w836095, div_le_iff₀ he,
      show 8 * (N * (H + 1) * r * r' / e) * e = 8 * (N * (H + 1) * r * r') by
        rw [mul_assoc, div_mul_cancel₀ _ he.ne']]
    linarith
  have hNX : N ≤ X := by linarith
  have w705641 : N * H ≤ X := by linarith
  have w754126 : N * r * r' ≤ X := by linarith
  have hrX : r ≤ X := by linarith
  have w122325 : N * r ≤ X := by linarith
  have w512981 : 40 ≤ ε * X := by
    have h := mul_le_mul_of_nonneg_right w497119 w966046.le
    linarith
  have w790720 : κ * N * (8 * N * r * r' / e) ≤ q * X * (8 * X) :=
    mul_le_mul (mul_le_mul w450747 hNX w595136 w190203) w913887 ha0 (mul_nonneg w190203 w966046.le)
  have w501265 := mul_le_mul_of_nonneg_right hX2 w190203
  have w871700 := mul_le_mul_of_nonneg_right w555566 w190203
  have hsq : √r' ≤ r' := by
    have h := Real.sqrt_le_sqrt (show r' ≤ r' ^ 2 by nlinarith)
    rwa [Real.sqrt_sq w424520] at h
  have w494859 : 0 ≤ √r' := Real.sqrt_nonneg _
  obtain ⟨t, w709570⟩ : ∃ t, t = ε / (40 * N * r * r') := ⟨_, rfl⟩
  rw [← w709570] at w846707 w404545 w741042
  have w266924 : N * r * r' * t * 40 = ε := by
    rw [w709570, show N * r * r' * (ε / (40 * N * r * r')) * 40 =
      ε / (40 * N * r * r') * (40 * N * r * r') by ring]
    exact div_mul_cancel₀ ε hden.ne'
  have h4 : e + 2 * κ ≤ (t + 2 * q) ^ 4 := by
    have w354342 : (t + 2 * q) ^ 4 =
        t ^ 4 + 16 * q ^ 4 + (8 * (t ^ 3 * q) + 24 * (t ^ 2 * q ^ 2) + 32 * (t * q ^ 3)) := by ring
    have h3 := mul_nonneg (pow_nonneg w846707.le 3) w190203
    have h2 := mul_nonneg (pow_nonneg w846707.le 2) (pow_nonneg w190203 2)
    have h1 := mul_nonneg w846707.le (pow_nonneg w190203 3)
    have h0 := pow_nonneg w190203 4
    rw [w354342, w151521]
    linarith
  have hw : (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ t + 2 * q := by
    have w428469 : (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ := by norm_num
    calc (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ ((t + 2 * q) ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by linarith) h4 (by norm_num)
      _ = t + 2 * q := by
          rw [w428469]
          exact Real.pow_rpow_inv_natCast (by linarith) (by norm_num)
  have hA1 : N * r * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ N * r * √r' * (t + 2 * q) :=
    mul_le_mul_of_nonneg_left hw (mul_nonneg (mul_nonneg w595136 hr0) w494859)
  have hA2 : N * r * √r' ≤ N * r * r' := mul_le_mul_of_nonneg_left hsq (mul_nonneg w595136 hr0)
  have w427030 : N * r * √r' * t ≤ N * r * r' * t := mul_le_mul_of_nonneg_right hA2 w846707.le
  have w848249 : N * r * √r' * q ≤ X * q := mul_le_mul_of_nonneg_right (hA2.trans w754126) w190203
  have w133273 : N * κ ≤ X * q := mul_le_mul hNX w450747 hκ w966046.le
  have w988088 : (22 * X * q + 16 * X ^ 2 * q) * X ≤ 38 * (X ^ 4 * q) := by linarith
  have w281000 : 22 * X * q + 16 * X ^ 2 * q ≤ ε / 4 := by
    have h : (22 * X * q + 16 * X ^ 2 * q) * X ≤ ε / 4 * X := by linarith
    exact le_of_mul_le_mul_right h w966046
  have hB1 : 8 * N * r * r' / e * (N * H) ≤ 8 * X * X :=
    mul_le_mul w913887 w705641 (mul_nonneg w595136 hH) (by linarith)
  have w347809 : N * (r * r) ≤ X * X := by
    rw [show N * (r * r) = N * r * r by ring]
    exact mul_le_mul w122325 hrX hr0 w966046.le
  have w789047 := mul_le_mul_of_nonneg_left w512981 (pow_nonneg w966046.le 3)
  have w503436 := mul_le_mul_of_nonneg_right hKX hε.le
  refine ⟨by linarith, ?_, by linarith, by linarith⟩
  rw [hae]
  linarith

end w920300.w196431.w297768

