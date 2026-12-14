module
public import P.M75473

@[expose] public section

noncomputable section

namespace w920300.v468098.w784141.w408135

theorem w426590 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : 1000 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (by positivity) hT)]
  refine le_trans ?_ hT
  have h3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  calc Real.exp 1000 = Real.exp 1 ^ 1000 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 3 ^ 1000 := by gcongr
    _ ≤ 10 ^ 1000 := by gcongr; norm_num
    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)

theorem w680414 {T Θ : ℝ} (hΘ : 100 ≤ Θ) (w671688 : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ)) :
    Θ ^ 1000 * 10 ^ 100 ≤ T ^ (1 / 10 ^ 5 : ℝ) := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have h2 : (10 : ℝ) ^ 100 ≤ Θ ^ 999000 := by
    calc (10 : ℝ) ^ 100 = 100 ^ 50 := by norm_num
      _ ≤ Θ ^ 50 := by gcongr
      _ ≤ Θ ^ 999000 := pow_le_pow_right₀ h1 (by norm_num)
  calc Θ ^ 1000 * 10 ^ 100 ≤ Θ ^ 1000 * Θ ^ 999000 := by gcongr
    _ = Θ ^ (10 ^ 6 : ℕ) := by rw [← pow_add]; norm_num
    _ ≤ _ := w671688

theorem w375790 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : 1 ≤ T ^ (1 / 10 ^ 5 : ℝ) :=
  Real.one_le_rpow (le_trans (one_le_pow₀ (by norm_num)) hT) (by norm_num)

theorem w494423 {T a : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : 1 / 10 ^ 5 ≤ a) :
    T ^ (1 / 10 ^ 5 : ℝ) ≤ T ^ a :=
  Real.rpow_le_rpow_of_exponent_le (le_trans (one_le_pow₀ (by norm_num)) hT) ha

theorem w051114 {T Θ : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ)
    (w671688 : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ)) : Θ ^ 2000 * 10 ^ 200 ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) ≤ T := le_trans (by positivity) hT
  have hp := w680414 hΘ w671688
  have h1 := w375790 hT
  have he : T ^ (1 / 1000 : ℝ) = (T ^ (1 / 10 ^ 5 : ℝ)) ^ (100 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
  rw [he]
  calc Θ ^ 2000 * 10 ^ 200 = (Θ ^ 1000 * 10 ^ 100) ^ 2 := by ring
    _ ≤ (T ^ (1 / 10 ^ 5 : ℝ)) ^ 2 := by gcongr
    _ ≤ (T ^ (1 / 10 ^ 5 : ℝ)) ^ (100 : ℕ) := pow_le_pow_right₀ h1 (by norm_num)

theorem w135710 {T a : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : T ^ (-a) * T ^ a = 1 := by
  have h0 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  rw [← Real.rpow_add h0]; simp

theorem w662663 {T Θ a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ)
    (w671688 : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ)) (hab : a + 1 / 10 ^ 5 ≤ b) :
    Θ ^ 1000 * 10 ^ 100 * T ^ (-b) ≤ T ^ (-a) := by
  have h0 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  have hp := w680414 hΘ w671688
  have hs : T ^ (1 / 10 ^ 5 : ℝ) ≤ T ^ (b - a) := w494423 hT (by linarith)
  have hb : T ^ (-a) = T ^ (b - a) * T ^ (-b) := by rw [← Real.rpow_add h0]; ring_nf
  rw [hb]
  have : 0 ≤ T ^ (-b) := Real.rpow_nonneg h0.le _
  nlinarith

theorem w715980 (n : ℕ) : (w021946 (1 / 20) n : ℝ) = 1200 * n := by
  unfold w021946
  rw [show (60 : ℝ) * (n : ℝ) / (1 / 20) = ((1200 * n : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
  push_cast; ring

theorem w422861 (n : ℕ) : (w288658 (1 / 20) n : ℝ) = 1202 * n := by
  unfold w288658; push_cast; rw [w715980]; ring

theorem w155355 {T h : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hh : T ^ (10 ^ 6 : ℕ) ≤ h) :
    T ^ 8 * Real.log (h * T ^ 2) * 10 ^ 12 ≤ h * T ^ 2 := by
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w767044 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hy0 : 0 < h * T ^ 2 := by positivity
  have w463900 : Real.log (h * T ^ 2) ≤ 2 * Real.sqrt (h * T ^ 2) := by
    have := Real.log_le_rpow_div hy0.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.sqrt_eq_rpow]; linarith
  have w619423 : 2 * 10 ^ 12 * T ^ 8 ≤ Real.sqrt (h * T ^ 2) := by
    rw [Real.le_sqrt (by positivity) hy0.le]
    have w147580 : T ^ 15 ≤ h := le_trans (pow_le_pow_right₀ w857782 (by norm_num)) hh
    have hc : (4 * 10 ^ 24 : ℝ) ≤ T :=
      le_trans (by norm_num : (4 * 10 ^ 24 : ℝ) ≤ 10 ^ 25) ((pow_le_pow_right₀ (by norm_num) (by norm_num)).trans hT)
    calc (2 * 10 ^ 12 * T ^ 8) ^ 2 = 4 * 10 ^ 24 * T ^ 14 * T ^ 2 := by ring
      _ ≤ T * T ^ 14 * T ^ 2 := by gcongr
      _ = T ^ 15 * T ^ 2 := by ring
      _ ≤ h * T ^ 2 := by gcongr
  have hs := Real.mul_self_sqrt hy0.le
  have w494859 := Real.sqrt_nonneg (h * T ^ 2)
  have w795835 : 0 ≤ T ^ 8 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left w463900 w795835, mul_le_mul_of_nonneg_right w619423 w494859]

theorem w033033 {c l n : ℝ} (hl : 1 ≤ l) (hc : 0 ≤ c) (h : c * l ≤ n) : c ≤ n := by nlinarith

theorem w222490 {K a b : ℝ} (hK : 10 ^ 12 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : K * (a + b) ≤ 1) :
    a * 10 ^ 12 ≤ 1 ∧ b * 10 ^ 12 ≤ 1 := by
  constructor <;> nlinarith

theorem w123167 {T Θ : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ)
    (w671688 : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ)) : T ^ (-((1 / 3 : ℝ) ^ 5)) * (Θ * 10 ^ 10) ≤ 1 := by
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have g := w662663 hT hΘ w671688 (a := 0) (b := (1 / 3) ^ 5) (by norm_num)
  rw [neg_zero, Real.rpow_zero] at g
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have : Θ * 10 ^ 10 ≤ Θ ^ 1000 * 10 ^ 100 :=
    mul_le_mul (le_self_pow₀ h1 (by norm_num)) (by norm_num) (by norm_num) (by positivity)
  nlinarith [Real.rpow_nonneg w404670.le (-((1 / 3 : ℝ) ^ 5))]

end w920300.v468098.w784141.w408135
