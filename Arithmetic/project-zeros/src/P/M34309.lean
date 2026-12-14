module
public import P.M96641

@[expose] public section

noncomputable section

namespace w920300.v468098.w784141.w408135

theorem w479184 {Θ P M n : ℝ} (hΘ : 100 ≤ Θ) (hP0 : 0 ≤ P) (hP : P ≤ Θ) (w646646 : 0 ≤ M) (hM : M ≤ Θ) (w143865 : 0 ≤ n)
    (hn : n ≤ Θ) : P * 2 * (M * (1200 * n + 1)) ≤ Θ ^ 40 := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have e1 : P * 2 * (M * (1200 * n + 1)) ≤ Θ * 2 * (Θ * (1201 * Θ)) := by
    gcongr; linarith
  have e2 : Θ * 2 * (Θ * (1201 * Θ)) ≤ Θ ^ 5 := by
    have : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
    have h3 : 0 ≤ Θ ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h3]
  exact e1.trans (e2.trans (pow_le_pow_right₀ h1 (by norm_num)))

theorem v560712 {C h M n D w007838 Θ : ℝ} (hΘ : 100 ≤ Θ) (w821773 : 1 ≤ C) (w177481 : C * 10 ^ 7 ≤ n) (hn : n ≤ Θ) (w646646 : 0 ≤ M)
    (hM : M ≤ Θ) (hh : 0 ≤ h) (hD0 : 0 ≤ D) (hD : D ≤ h * Θ) (w622188 : 0 ≤ w007838) (w640605 : w007838 ≤ Θ) :
    (1200 * n + 1) * D + C * h * (M * (1200 * n + 1)) * (1202 * n) * (w007838 + 1) ≤ h * Θ ^ 40 := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have w143865 : 0 ≤ n := by nlinarith
  have e1 : (1200 * n + 1) * D ≤ (1201 * Θ) * (h * Θ) := mul_le_mul (by linarith) hD (by positivity) (by positivity)
  have e2 : C * h * (M * (1200 * n + 1)) * (1202 * n) * (w007838 + 1) ≤
      (Θ / 10 ^ 7) * h * (Θ * (1201 * Θ)) * (1202 * Θ) * (2 * Θ) := by
    have hC : C ≤ Θ / 10 ^ 7 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have w819175 : 0 ≤ C := by linarith
    gcongr <;> linarith
  have w694113 : (1201 * Θ) * (h * Θ) + (Θ / 10 ^ 7) * h * (Θ * (1201 * Θ)) * (1202 * Θ) * (2 * Θ) ≤ h * Θ ^ 40 := by
    have : (1201 * Θ) * Θ + (Θ / 10 ^ 7) * (Θ * (1201 * Θ)) * (1202 * Θ) * (2 * Θ) ≤ Θ ^ 5 := by
      have : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
      have h3 : 0 ≤ Θ ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h3]
    have h5 : Θ ^ 5 ≤ Θ ^ 40 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left (this.trans h5) hh]
  linarith

theorem w316994 {T Θ o : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (w671688 : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ))
    (w116903 : 0 ≤ o) (ho : o ≤ T ^ (-(3 / 5 : ℝ))) :
    Θ ^ 2 * o + 2 * T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) := by
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have g1 := w662663 hT hΘ w671688 (a := 1 / 2) (b := 3 / 5) (by norm_num)
  have g2 := w662663 hT hΘ w671688 (a := 1 / 2) (b := 9 / 10) (by norm_num)
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have w155282 : Θ ^ 2 ≤ Θ ^ 1000 := pow_le_pow_right₀ h1 (by norm_num)
  have a0 := Real.rpow_nonneg w404670.le (-(3 / 5 : ℝ))
  have w277002 := Real.rpow_nonneg w404670.le (-(9 / 10 : ℝ))
  have w423507 : 0 ≤ Θ ^ 1000 := by positivity
  have e1 : Θ ^ 2 * o ≤ Θ ^ 1000 * T ^ (-(3 / 5 : ℝ)) := mul_le_mul w155282 ho w116903 w423507
  have e2 : 1 ≤ Θ ^ 1000 := one_le_pow₀ h1
  nlinarith [mul_le_mul_of_nonneg_right e2 w277002]

theorem w759922 {n X P : ℝ} (hP : 1 ≤ P) (h : P * Real.sqrt (n * X) * 10 ^ 12 ≤ 1) :
    Real.sqrt (400 * n * X) ≤ 1 := by
  have e : Real.sqrt (400 * n * X) = 20 * Real.sqrt (n * X) := by
    rw [show (400 : ℝ) * n * X = 20 ^ 2 * (n * X) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e]
  have := Real.sqrt_nonneg (n * X)
  nlinarith

theorem w130284 {Θ M n P q : ℝ} (hΘ : 100 ≤ Θ) (w646646 : 0 ≤ M) (hM : M ≤ Θ) (w143865 : 0 ≤ n) (hn : n ≤ Θ) (hP0 : 0 ≤ P)
    (hP : P ≤ Θ) (w190203 : 0 ≤ q) (hq : q ≤ Θ) : M * (1200 * n + 1) * P * q * 10 ^ 100 ≤ Θ ^ 110 := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have e1 : M * (1200 * n + 1) * P * q ≤ Θ * (1201 * Θ) * Θ * Θ := by gcongr; linarith
  have e2 : (10 : ℝ) ^ 104 ≤ Θ ^ 106 := by
    calc (10 : ℝ) ^ 104 = 100 ^ 52 := by norm_num
      _ ≤ Θ ^ 52 := by gcongr
      _ ≤ Θ ^ 106 := pow_le_pow_right₀ h1 (by norm_num)
  have w694113 : Θ * (1201 * Θ) * Θ * Θ * 10 ^ 100 ≤ Θ ^ 110 := by
    have : Θ * (1201 * Θ) * Θ * Θ * 10 ^ 100 = 1201 * 10 ^ 100 * Θ ^ 4 := by ring
    rw [this, show Θ ^ 110 = Θ ^ 106 * Θ ^ 4 by ring]
    have h4 : 0 ≤ Θ ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right e2 h4]
  nlinarith

theorem w614456 {P X h Θ t : ℝ} (hΘ : 100 ≤ Θ) (hP0 : 0 ≤ P) (hP : P ≤ Θ) (w966046 : 0 ≤ X) (hX : X ≤ h * Θ ^ 40)
    (hh : 1 ≤ h) (ht : Θ ^ 41 * 10 ^ 200 ≤ t) : P * (X + h) * 10 ^ 150 ≤ h * t := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have e1 : X + h ≤ 2 * h * Θ ^ 40 := by nlinarith [one_le_pow₀ h1 (n := 40)]
  have e2 : P * (X + h) ≤ Θ * (2 * h * Θ ^ 40) := mul_le_mul hP e1 (by linarith) (by linarith)
  have w694113 : Θ * (2 * h * Θ ^ 40) * 10 ^ 150 ≤ h * t := by
    have : Θ * (2 * h * Θ ^ 40) * 10 ^ 150 = h * (Θ ^ 41 * (2 * 10 ^ 150)) := by ring
    rw [this]
    have h0 : (0 : ℝ) ≤ Θ ^ 41 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show Θ ^ 41 * (2 * 10 ^ 150) ≤ t by nlinarith) (by linarith : (0:ℝ) ≤ h)]
  nlinarith

theorem w408590 {N X T : ℝ} (w857782 : 1 ≤ T) (w595136 : 0 ≤ N) (hN : N ≤ T ^ (1 / 2000 : ℝ)) (w966046 : 0 ≤ X)
    (hX : X ≤ T ^ (1 / 10 ^ 5 : ℝ)) : N * X ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) < T := by linarith
  have e : T ^ (1 / 1000 : ℝ) = T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add h0]; norm_num
  have hX' : X ≤ T ^ (1 / 2000 : ℝ) := hX.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
  rw [e]; exact mul_le_mul hN hX' w966046 (Real.rpow_nonneg h0.le _)

theorem w604734 {N X h T w553964 : ℝ} (w857782 : 1 ≤ T) (w595136 : 0 ≤ N) (hN : N ≤ T) (w966046 : 0 ≤ X)
    (hX : X * T * 10 ^ 20 ≤ h * T ^ 2) (w337848 : 0 ≤ w553964) (hlg : T ^ 8 * w553964 * 10 ^ 12 ≤ h * T ^ 2) :
    N * (X + T ^ 6 * w553964) + T ^ 5 * w553964 ≤ h * T ^ 2 / 10 ^ 10 := by
  have h5 : T ^ 5 ≤ T ^ 8 := pow_le_pow_right₀ w857782 (by norm_num)
  have h7 : T ^ 7 ≤ T ^ 8 := pow_le_pow_right₀ w857782 (by norm_num)
  have e1 : N * X ≤ T * X := mul_le_mul_of_nonneg_right hN w966046
  have e2 : N * (T ^ 6 * w553964) ≤ T ^ 7 * w553964 := by
    have : N * (T ^ 6 * w553964) ≤ T * (T ^ 6 * w553964) := mul_le_mul_of_nonneg_right hN (by positivity)
    nlinarith
  have w694113 : T ^ 7 * w553964 ≤ T ^ 8 * w553964 := mul_le_mul_of_nonneg_right h7 w337848
  have w033666 : T ^ 5 * w553964 ≤ T ^ 8 * w553964 := mul_le_mul_of_nonneg_right h5 w337848
  nlinarith

theorem w508537 {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ x + 1 := by
  nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]

theorem w151269 {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : η ≤ Real.sqrt η := by
  rw [Real.le_sqrt h0 h0]; nlinarith

theorem w225675 {N L n ε o w864910 T Θ : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ)
    (hps : Θ ^ 1000 * 10 ^ 100 ≤ T ^ (1 / 10 ^ 5 : ℝ)) (htT : T ^ (1 / 1000 : ℝ) * 10 ^ 100 ≤ T) (hN1 : 1 ≤ N)
    (hN : N ≤ T ^ (1 / 2000 : ℝ)) (w262360 : 0 ≤ L) (hL : L ≤ Θ ^ 4) (w143865 : 0 ≤ n) (hn : n + 1 ≤ Θ) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 2) (w116903 : 0 ≤ o) (ho : o ≤ 1) (w662980 : 0 ≤ w864910) (w180663 : w864910 ≤ Θ) :
    10 * Real.sqrt N * (ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1) * w864910 ≤ T / 2 := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h4 : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ h1
  have h5 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ h1
  have w327293 : L * (n + 1) ≤ Θ ^ 5 := by
    rw [show Θ ^ 5 = Θ ^ 4 * Θ by ring]; exact mul_le_mul hL hn (by linarith) (by positivity)
  have w114542 : Real.sqrt N ≤ 2 * N := by linarith [w508537 (by linarith : (0 : ℝ) ≤ N)]
  have w041028 : Real.sqrt L ≤ 2 * Θ ^ 4 := by linarith [w508537 w262360]
  have w873446 : Real.sqrt (L * (n + 1)) ≤ 2 * Θ ^ 5 := by
    linarith [w508537 (by positivity : (0 : ℝ) ≤ L * (n + 1))]
  have hA : ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1 ≤ 8 * Θ ^ 5 := by
    have : ε * Real.sqrt L ≤ 2 * (2 * Θ ^ 4) := mul_le_mul hε w041028 (Real.sqrt_nonneg _) (by norm_num)
    have : Θ ^ 4 ≤ Θ ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
    linarith
  have w671926 : 0 ≤ ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1 := by positivity
  have e1 : 10 * Real.sqrt N * (ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1) * w864910 ≤
      10 * (2 * N) * (8 * Θ ^ 5) * Θ := by
    gcongr
  have e2 : 10 * (2 * N) * (8 * Θ ^ 5) * Θ ≤ N * T ^ (1 / 10 ^ 5 : ℝ) := by
    have : 160 * Θ ^ 6 ≤ Θ ^ 1000 * 10 ^ 100 := by
      have : Θ ^ 6 ≤ Θ ^ 1000 := pow_le_pow_right₀ h1 (by norm_num)
      nlinarith [one_le_pow₀ h1 (n := 6)]
    have : 10 * (2 * N) * (8 * Θ ^ 5) * Θ = N * (160 * Θ ^ 6) := by ring
    rw [this]; gcongr; linarith
  have w348468 : (0 : ℝ) ≤ T := le_trans zero_le_one w857782
  have w694113 := w408590 (N := N) (X := T ^ (1 / 10 ^ 5 : ℝ)) w857782 (le_trans zero_le_one hN1) hN (Real.rpow_nonneg w348468 _) le_rfl
  have w846707 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w348468 _
  calc _ ≤ _ := e1
    _ ≤ _ := e2
    _ ≤ T ^ (1 / 1000 : ℝ) := w694113
    _ ≤ T / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      have : T ^ (1 / 1000 : ℝ) * 2 ≤ T ^ (1 / 1000 : ℝ) * 10 ^ 100 := mul_le_mul_of_nonneg_left (by norm_num) w846707
      exact this.trans htT

theorem w786661 {n X P η r w802905 : ℝ} (hP : 1 ≤ P) (w458178 : 0 ≤ η) (w730797 : η ≤ Real.sqrt (n * X))
    (hs : P * Real.sqrt (n * X) * 10 ^ 12 ≤ 1) (hr0 : 0 ≤ r) (hr : r * 10 ^ 12 ≤ 1) (ho : w802905 ≤ 1) :
    800 * (P * (Real.sqrt (400 * n * X) + η) + r) + w802905 ≤ 2 := by
  have e : Real.sqrt (400 * n * X) = 20 * Real.sqrt (n * X) := by
    rw [show (400 : ℝ) * n * X = 20 ^ 2 * (n * X) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e]
  have w546710 : P * η ≤ P * Real.sqrt (n * X) := mul_le_mul_of_nonneg_left w730797 (by linarith)
  nlinarith

theorem w240204 {n X P η r w802905 K : ℝ} (hK : 10 ^ 12 ≤ K) (hP : 1 ≤ P) (w458178 : 0 ≤ η)
    (w730797 : η ≤ Real.sqrt (n * X)) (hr0 : 0 ≤ r) (w116903 : 0 ≤ w802905) (w574403 : w802905 ≤ r) :
    800 * (P * (Real.sqrt (400 * n * X) + η) + r) + w802905 + 2 * w802905 ≤ K * (P * Real.sqrt (n * X) + r) := by
  have e : Real.sqrt (400 * n * X) = 20 * Real.sqrt (n * X) := by
    rw [show (400 : ℝ) * n * X = 20 ^ 2 * (n * X) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e]
  have hs0 := Real.sqrt_nonneg (n * X)
  have w546710 : P * η ≤ P * Real.sqrt (n * X) := mul_le_mul_of_nonneg_left w730797 (by linarith)
  have hPs : 0 ≤ P * Real.sqrt (n * X) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hK (add_nonneg hPs hr0)]

theorem w716205 {P δ η w802905 K : ℝ} (hK : 10 ^ 12 ≤ K) (hP : 1 ≤ P) (w522544 : 0 ≤ δ) (w458178 : 0 ≤ η) (w387727 : η ≤ 1)
    (w116903 : 0 ≤ w802905) (ho : w802905 ≤ Real.sqrt η) :
    800 * (P * 2 * (δ + 2 * Real.sqrt η + η)) + w802905 + 2 * w802905 ≤ K * P * (δ + Real.sqrt η) := by
  have hη := w151269 w458178 w387727
  have hs0 := Real.sqrt_nonneg η
  have w513159 : 0 ≤ P * (δ + Real.sqrt η) := by positivity
  have : K * P * (δ + Real.sqrt η) = K * (P * (δ + Real.sqrt η)) := by ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_right hK w513159, mul_le_mul_of_nonneg_left hη (by linarith : (0:ℝ) ≤ P)]

theorem w416729 {o Θ η : ℝ} (hη : 0 < η) (w289208 : η⁻¹ ≤ Θ) (w116903 : 0 ≤ o) (h : o * (Θ * 10 ^ 10) ≤ 1) : o ≤ η := by
  have h1 : 1 ≤ Θ * η := by
    have := mul_le_mul_of_nonneg_right w289208 hη.le
    rwa [inv_mul_cancel₀ hη.ne'] at this
  nlinarith [mul_le_mul_of_nonneg_left h1 w116903]

theorem w881319 {o Θ n P : ℝ} (hΘ : 1 ≤ Θ) (hn : 1 ≤ n) (hP0 : 0 < P) (hP : P ≤ Θ) (w116903 : 0 ≤ o)
    (h : o * (Θ * 10 ^ 10) ≤ 1) : o ≤ Real.sqrt (n / P) := by
  rw [Real.le_sqrt w116903 (by positivity)]
  have w329633 : o * Θ ≤ 1 := by nlinarith
  have w122121 : o ≤ 1 := by nlinarith
  rw [le_div_iff₀ hP0]
  nlinarith [mul_le_mul_of_nonneg_left hP w116903]

theorem w935031 {T Θ E : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (w671688 : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ))
    (w076856 : 0 ≤ E) (hE : E ≤ T ^ (-(1 / 2 : ℝ))) : Θ ^ 40 * E + T ^ (-(9 / 10 : ℝ)) + 2 * T⁻¹ ≤ 1 := by
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have g := w662663 hT hΘ w671688 (a := 0) (b := 1 / 2) (by norm_num)
  rw [neg_zero, Real.rpow_zero] at g
  have g2 := w662663 hT hΘ w671688 (a := 0) (b := 9 / 10) (by norm_num)
  rw [neg_zero, Real.rpow_zero] at g2
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have w560937 : Θ ^ 40 ≤ Θ ^ 1000 := pow_le_pow_right₀ h1 (by norm_num)
  have hp : (1 : ℝ) ≤ Θ ^ 1000 := one_le_pow₀ h1
  have a0 := Real.rpow_nonneg w404670.le (-(1 / 2 : ℝ))
  have w277002 := Real.rpow_nonneg w404670.le (-(9 / 10 : ℝ))
  have hTi : T⁻¹ ≤ 1 / 10 := by
    rw [inv_le_comm₀ w404670 (by norm_num)]
    have : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    norm_num; exact le_trans this hT
  have e1 : Θ ^ 40 * E ≤ Θ ^ 1000 * T ^ (-(1 / 2 : ℝ)) := mul_le_mul w560937 hE w076856 (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hp a0, mul_le_mul_of_nonneg_right hp w277002]

theorem w503165 {T Θ o N : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ)
    (w671688 : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ)) (hN1 : 1 ≤ N) (w116903 : 0 ≤ o) :
    Real.sqrt N * (Θ ^ 40 * (Θ ^ 2 * o + 2 * T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) + 2 * T⁻¹) + 1 / T +
      5 * T⁻¹ ≤ Real.sqrt N * Θ ^ 200 * (o + T ^ (-(9 / 10 : ℝ))) := by
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have g := w662663 hT hΘ w671688 (a := 9 / 10) (b := 1) (by norm_num)
  rw [Real.rpow_neg_one] at g
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have hs : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact hN1
  have hp : (1 : ℝ) ≤ Θ ^ 1000 := one_le_pow₀ h1
  have w802658 : 0 ≤ T⁻¹ := inv_nonneg.mpr w404670.le
  have hTi : T⁻¹ * 10 ^ 100 ≤ T ^ (-(9 / 10 : ℝ)) := by nlinarith [mul_le_mul_of_nonneg_right hp w802658]
  have w277002 := Real.rpow_nonneg w404670.le (-(9 / 10 : ℝ))
  have h42 : Θ ^ 42 ≤ Θ ^ 200 := pow_le_pow_right₀ h1 (by norm_num)
  have w560937 : 2 * Θ ^ 40 + 2 ≤ Θ ^ 200 := by
    have : Θ ^ 40 * 100 ≤ Θ ^ 41 := by rw [show Θ ^ 41 = Θ ^ 40 * Θ by ring]; gcongr
    have : Θ ^ 41 ≤ Θ ^ 200 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith [one_le_pow₀ h1 (n := 40)]
  rw [one_div]
  have hs0 : 0 ≤ Real.sqrt N := by linarith
  have w388186 : Θ ^ 40 * (Θ ^ 2 * o) ≤ Θ ^ 200 * o := by
    rw [show Θ ^ 40 * (Θ ^ 2 * o) = Θ ^ 42 * o by ring]; exact mul_le_mul_of_nonneg_right h42 w116903
  have eA := mul_le_mul_of_nonneg_left w388186 hs0
  nlinarith [mul_le_mul_of_nonneg_left hTi hs0, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w560937 w277002) hs0]

theorem w130127 {Θ T N : ℝ} (hΘ : 100 ≤ Θ) (w857782 : 1 ≤ T) (hN : Θ ^ 1000 ≤ N) : ((Θ ^ 40) ^ 4 + T⁻¹) ^ 2 ≤ N := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have hi : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w857782
  have w802658 : 0 ≤ T⁻¹ := inv_nonneg.mpr (by linarith)
  have hp : (1 : ℝ) ≤ Θ ^ 160 := one_le_pow₀ h1
  have e1 : (Θ ^ 40) ^ 4 + T⁻¹ ≤ 2 * Θ ^ 160 := by rw [← pow_mul]; linarith
  have e2 : (2 * Θ ^ 160) ^ 2 ≤ Θ ^ 1000 := by
    have : (2 * Θ ^ 160) ^ 2 = 4 * Θ ^ 320 := by ring
    rw [this, show Θ ^ 1000 = Θ ^ 320 * Θ ^ 680 by ring]
    have : (4 : ℝ) ≤ Θ ^ 680 := le_trans (by linarith) (le_self_pow₀ h1 (by norm_num))
    nlinarith [one_le_pow₀ h1 (n := 320)]
  calc _ ≤ (2 * Θ ^ 160) ^ 2 := by gcongr
    _ ≤ N := e2.trans hN

end w920300.v468098.w784141.w408135
