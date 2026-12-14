module

public import P.M00699

@[expose] public section

noncomputable section

namespace w920300.v468098.w167928.w062424

theorem w759621 {N h D Θ K n w221971 w079641 ε η S A b T q : ℝ} (hN1 : 1 ≤ N) (hh : 0 < h) (w348618 : D ≤ h * Θ)
    (w650868 : 1 ≤ Θ) (hK0 : 0 ≤ K) (hK : 2 * K ≤ Θ) (w143865 : 0 ≤ n) (w075696 : n ≤ Θ) (hS0 : 0 ≤ S)
    (hE : 100 ≤ w221971 * w079641) (w592360 : w221971 * w079641 ≤ Θ) (hε0 : 0 ≤ ε) (w316566 : ε ≤ 1 / 2) (w458178 : 0 ≤ η) (w387727 : η ≤ 1 / 10000)
    (hQ : N * h * (S * (A + b)) ≤ N * h * ((K * n) * (5 * n))) (w854262 : N * Θ ^ 4 ≤ q ^ 51)
    (hT : 10 ^ 11 * q ^ 51 ≤ T ^ 2) :
    (N * D + h) - N * (h * S * (w221971 * w079641 - A - b)) +
        (K + K) * N * h * (20 * (ε + η) * n * (w221971 * w079641) ^ 2 + 10 / (w221971 * w079641)) ≤ h * T ^ 2 / 10 ^ 9 := by
  have w595136 : 0 ≤ N := by linarith
  have w423507 : 0 ≤ Θ := by linarith
  have w076856 : 0 ≤ w221971 * w079641 := by linarith
  have w807147 : 0 ≤ N * h := mul_nonneg w595136 hh.le
  have w660186 : 20 * (ε + η) * n * (w221971 * w079641) ^ 2 + 10 / (w221971 * w079641) ≤ 41 * Θ ^ 3 := by
    have w425667 : n * (w221971 * w079641) ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul w075696 (pow_le_pow_left₀ w076856 w592360 2) (sq_nonneg _) w423507
    have w677144 : (ε + η) * (n * (w221971 * w079641) ^ 2) ≤ n * (w221971 * w079641) ^ 2 :=
      mul_le_of_le_one_left (mul_nonneg w143865 (sq_nonneg _)) (by linarith)
    have w754179 : 10 / (w221971 * w079641) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h3 : Θ ≤ Θ ^ 3 := by simpa using pow_le_pow_right₀ w650868 (show 1 ≤ 3 by norm_num)
    linarith
  have w096747 : 0 ≤ 20 * (ε + η) * n * (w221971 * w079641) ^ 2 + 10 / (w221971 * w079641) :=
    add_nonneg (mul_nonneg (mul_nonneg (by linarith) w143865) (sq_nonneg _)) (div_nonneg (by norm_num) w076856)
  have hm : (K + K) * N * h * (20 * (ε + η) * n * (w221971 * w079641) ^ 2 + 10 / (w221971 * w079641)) ≤ (Θ * N * h) * (41 * Θ ^ 3) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) w595136) hh.le) w660186 w096747
      (mul_nonneg (mul_nonneg w423507 w595136) hh.le)
  have f1 : N * D ≤ N * h * Θ := by have := mul_le_mul_of_nonneg_left w348618 w595136; linarith
  have w652741 : K * n * n ≤ Θ * Θ * Θ :=
    mul_le_mul (mul_le_mul (by linarith) w075696 w143865 w423507) w075696 w143865 (mul_nonneg w423507 w423507)
  have w182488 : N * h * (K * n * n) ≤ N * h * (Θ * Θ * Θ) := mul_le_mul_of_nonneg_left w652741 w807147
  have w337210 : N * h * Θ ≤ N * h * Θ ^ 4 :=
    mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ w650868 (show 1 ≤ 4 by norm_num)) w807147
  have w306584 : N * h * Θ ^ 3 ≤ N * h * Θ ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w650868 (by norm_num)) w807147
  have w075745 : h ≤ N * h * Θ ^ 4 := by
    have : (1 : ℝ) ≤ N * Θ ^ 4 := one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ w650868)
    have := mul_le_mul_of_nonneg_left this hh.le
    linarith
  have w769193 : h * (N * Θ ^ 4) ≤ h * q ^ 51 := mul_le_mul_of_nonneg_left w854262 hh.le
  have w287759 : h * (10 ^ 11 * q ^ 51) ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left hT hh.le
  have w554925 : 0 ≤ h * q ^ 51 := le_trans (mul_nonneg hh.le (mul_nonneg w595136 (pow_nonneg w423507 _))) w769193
  have hSE : 0 ≤ N * h * S * (w221971 * w079641) := mul_nonneg (mul_nonneg w807147 hS0) w076856
  linarith

theorem w001822 {N h D K n w221971 w079641 ε η S A b T w435135 : ℝ} (hN1 : 1 ≤ N) (hh : 0 < h) (hK1 : 1 ≤ K) (hn1 : 1 ≤ n)
    (hε0 : 0 ≤ ε) (hE : 100 ≤ w221971 * w079641) (w661533 : η * (w221971 * w079641) ^ 2 ≤ 1)
    (hQ : N * h * (S * (A + b)) ≤ N * h * ((K * n) * (5 * n))) (w294159 : T ^ 6 * w435135 ≤ h) :
    (N * D + h) - N * (h * S * (w221971 * w079641 - A - b)) +
        (K + K) * N * h * (20 * (ε + η) * n * (w221971 * w079641) ^ 2 + 10 / (w221971 * w079641)) + T ^ 6 * w435135 ≤
      N * (D - h * S * w221971 * w079641) + 1000 * h * K * N * (n ^ 2 + ε * n * (w221971 * w079641) ^ 2) := by
  have w595136 : 0 ≤ N := by linarith
  have w143865 : 0 ≤ n := by linarith
  have w222375 : 0 ≤ K * N * h := mul_nonneg (mul_nonneg (by linarith) w595136) hh.le
  have w660186 : 20 * (ε + η) * n * (w221971 * w079641) ^ 2 + 10 / (w221971 * w079641) ≤ 20 * ε * n * (w221971 * w079641) ^ 2 + 20 * n + 1 / 10 := by
    have h1 : η * (w221971 * w079641) ^ 2 * n ≤ n := mul_le_of_le_one_left w143865 w661533
    have w754179 : 10 / (w221971 * w079641) ≤ 1 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hm : (K + K) * N * h * (20 * (ε + η) * n * (w221971 * w079641) ^ 2 + 10 / (w221971 * w079641)) ≤
      (K + K) * N * h * (20 * ε * n * (w221971 * w079641) ^ 2 + 20 * n + 1 / 10) :=
    mul_le_mul_of_nonneg_left w660186 (mul_nonneg (mul_nonneg (by linarith) w595136) hh.le)
  have w731638 : 0 ≤ K * N * h * (ε * n * (w221971 * w079641) ^ 2) := mul_nonneg w222375 (mul_nonneg (mul_nonneg hε0 w143865) (sq_nonneg _))
  have hn2 : n ≤ n ^ 2 := le_self_pow₀ hn1 (by norm_num)
  have w322517 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have w969539 : K * N * h * n ≤ K * N * h * n ^ 2 := mul_le_mul_of_nonneg_left hn2 w222375
  have w120277 : K * N * h ≤ K * N * h * n ^ 2 := le_mul_of_one_le_right w222375 w322517
  have w393090 : h ≤ K * N * h * n ^ 2 := by
    have : (1 : ℝ) ≤ K * N * n ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK1 hN1) w322517
    have := mul_le_mul_of_nonneg_left this hh.le
    linarith
  have w652741 : N * h * ((K * n) * (5 * n)) = 5 * (K * N * h * n ^ 2) := by ring
  linarith

end w920300.v468098.w167928.w062424
