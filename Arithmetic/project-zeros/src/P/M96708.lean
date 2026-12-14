module

public import P.M04769

@[expose] public section

noncomputable section

namespace w920300.v468098.w784141.w851196

theorem v053995 {n cS cg : ℕ} {h T : ℝ} (hT : 1 ≤ T) (hh : 1 ≤ h) (hc : cg + 1 ≤ cS)
    (w621878 : (cS : ℝ) * Real.log (h * T) ≤ n) (hn : 2 ≤ n) :
    ((n : ℝ) + 1) * Real.log 5 + (cg : ℝ) * Real.log T ≤ (((6 * n : ℕ) : ℝ) - 1) * Real.log 2 := by
  have w667311 := Real.log_two_gt_d9
  have w666177 : Real.log (5 / 4 : ℝ) ≤ 5 / 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : Real.log ((2 : ℝ) ^ 2) = ((2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
    norm_num at this
    linarith
  have h5 : Real.log 5 = Real.log (5 / 4) + 2 * Real.log 2 := by
    rw [← h4, ← Real.log_mul (by norm_num : (5 / 4 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0)]
    norm_num
  have w662980 : 0 ≤ Real.log T := Real.log_nonneg hT
  have w180663 : Real.log T ≤ Real.log (h * T) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hcg : (cg : ℝ) ≤ cS := by exact_mod_cast (Nat.le_succ cg).trans hc
  have hA : (cg : ℝ) * Real.log T ≤ n :=
    (mul_le_mul hcg w180663 w662980 (Nat.cast_nonneg _)).trans w621878
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have w047994 := mul_le_mul_of_nonneg_left w666177 (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
  have w260135 := mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * (n : ℝ) - 3) (by linarith : (0 : ℝ) ≤ Real.log 2 - 0.6931471803)
  push_cast
  rw [h5]
  nlinarith

private theorem w710094 {Θ T : ℝ} {cS : ℕ} (hΘ : 1 ≤ Θ) (hc : 3000000 ≤ cS) (hT : Θ ^ cS ≤ T) {r : ℝ}
    (hr : 0 ≤ r) : Θ ^ ((3000000 : ℝ) * r) ≤ T ^ r := by
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  calc Θ ^ ((3000000 : ℝ) * r) = (Θ ^ (3000000 : ℝ)) ^ r := Real.rpow_mul w423507 _ _
    _ = (Θ ^ (3000000 : ℕ)) ^ r := by rw [← Real.rpow_natCast]; norm_num
    _ ≤ (Θ ^ cS) ^ r := Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ hΘ hc) hr
    _ ≤ T ^ r := Real.rpow_le_rpow (by positivity) hT hr

private theorem w103874 {Θ T : ℝ} {cS : ℕ} (hΘ : 1 ≤ Θ) (hc : 3000000 ≤ cS) (hT : Θ ^ cS ≤ T) {r : ℝ}
    (hr : 0 ≤ r) (a : ℕ) (ha : (a : ℝ) = 3000000 * r) : Θ ^ a ≤ T ^ r := by
  have h := w710094 hΘ hc hT hr
  rwa [← ha, Real.rpow_natCast] at h

private theorem w189020 {Θ c : ℝ} (hΘ : 1 ≤ Θ) (hc : c ≤ Θ) {a b : ℕ} (hab : a < b) : c * Θ ^ a ≤ Θ ^ b := by
  have e : Θ ^ b = Θ ^ (b - a) * Θ ^ a := by rw [← pow_add, Nat.sub_add_cancel hab.le]
  rw [e]
  have h1 : Θ ≤ Θ ^ (b - a) := le_self_pow₀ hΘ (by omega)
  exact mul_le_mul_of_nonneg_right (hc.trans h1) (pow_nonneg (by linarith) _)

theorem w370964 {Θ T : ℝ} {cS : ℕ} (hΘ : 100 ≤ Θ) (hc : 3000000 ≤ cS) (hT : Θ ^ cS ≤ T) :
    (⌈Θ ^ 1000⌉₊ : ℝ) ≤ T ^ (1 / 2000 : ℝ) ∧
      Real.sqrt (⌈Θ ^ 1000⌉₊ : ℝ) * Θ ^ 200 * (T ^ (-(4 / 5 : ℝ)) + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(3 / 4 : ℝ)) ∧
      T ^ (1 / 1000 : ℝ) / 3 ≤ 2 / 5 * T ^ (1 / 1000 : ℝ) - Θ ^ 500 := by
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w857782 : (1 : ℝ) ≤ T := (one_le_pow₀ w650868).trans hT
  have w404670 : (0 : ℝ) < T := by linarith
  have hP1 : (1 : ℝ) ≤ Θ ^ 1000 := one_le_pow₀ w650868
  have hN : (⌈Θ ^ 1000⌉₊ : ℝ) ≤ 2 * Θ ^ 1000 := by
    have := Nat.ceil_lt_add_one (pow_nonneg w423507 1000)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Θ ^ 1500 ≤ T ^ (1 / 2000 : ℝ) := w103874 w650868 hc hT (by norm_num) 1500 (by norm_num)
    have h2 : 2 * Θ ^ 1000 ≤ Θ ^ 1500 := w189020 w650868 (by linarith) (by norm_num)
    linarith
  · have hs : Real.sqrt (⌈Θ ^ 1000⌉₊ : ℝ) ≤ 2 * Θ ^ 500 := by
      have e : (2 * Θ ^ 500) ^ 2 = 4 * Θ ^ 1000 := by ring
      calc Real.sqrt (⌈Θ ^ 1000⌉₊ : ℝ) ≤ Real.sqrt ((2 * Θ ^ 500) ^ 2) :=
            Real.sqrt_le_sqrt (by rw [e]; linarith)
        _ = 2 * Θ ^ 500 := Real.sqrt_sq (mul_nonneg (by norm_num) (pow_nonneg w423507 _))
    have w004267 : T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(4 / 5 : ℝ)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have w238474 : 0 ≤ T ^ (-(4 / 5 : ℝ)) := Real.rpow_nonneg w404670.le _
    have w574867 : 0 ≤ T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg w404670.le _
    have w341115 : T ^ (-(3 / 4 : ℝ)) = T ^ (1 / 20 : ℝ) * T ^ (-(4 / 5 : ℝ)) := by
      rw [← Real.rpow_add w404670]
      norm_num
    have w739633 : 4 * Θ ^ 700 ≤ T ^ (1 / 20 : ℝ) :=
      (w189020 w650868 (by linarith) (by norm_num : 700 < 150000)).trans
        (w103874 w650868 hc hT (by norm_num) 150000 (by norm_num))
    have w155282 : 0 ≤ Θ ^ 200 := pow_nonneg w423507 _
    calc Real.sqrt (⌈Θ ^ 1000⌉₊ : ℝ) * Θ ^ 200 * (T ^ (-(4 / 5 : ℝ)) + T ^ (-(9 / 10 : ℝ)))
        ≤ (2 * Θ ^ 500) * Θ ^ 200 * (2 * T ^ (-(4 / 5 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hs w155282) (by linarith) (add_nonneg w238474 w574867)
            (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg w423507 _)) w155282)
      _ = (4 * Θ ^ 700) * T ^ (-(4 / 5 : ℝ)) := by ring
      _ ≤ T ^ (1 / 20 : ℝ) * T ^ (-(4 / 5 : ℝ)) := mul_le_mul_of_nonneg_right w739633 w238474
      _ = T ^ (-(3 / 4 : ℝ)) := w341115.symm
  · have h1 : 15 * Θ ^ 500 ≤ T ^ (1 / 1000 : ℝ) :=
      (w189020 w650868 (by linarith) (by norm_num : 500 < 3000)).trans
        (w103874 w650868 hc hT (by norm_num) 3000 (by norm_num))
    linarith

theorem w386604 {x w881715 h T : ℝ} {n P h₀ : ℕ} (hx : 3 ≤ x) (hn : (n : ℝ) ≤ x) (hn1 : 1 ≤ n)
    (h2 : (2 : ℝ) ^ h₀ ≤ 2 * (n : ℝ) ^ P) (w646872 : 1 ≤ Real.log (h * T)) (hKs : 1000 * ((P : ℝ) + 2) ≤ w881715)
    (hS : w881715 * Real.log x ^ 2 * Real.log (h * T) ^ 2 ≤ n) :
    100 * ((h₀ : ℝ) + 1) * Real.log (h * T) ≤ n := by
  have w667311 := Real.log_two_gt_d9
  have w143865 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have w246520 : 1 ≤ Real.log x := by
    have he := Real.exp_one_lt_d9
    have : Real.log (Real.exp 1) ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (by linarith)
    rwa [Real.log_exp] at this
  have hln : Real.log n ≤ Real.log x := Real.log_le_log w143865 hn
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have w463900 : (h₀ : ℝ) * Real.log 2 ≤ Real.log 2 + P * Real.log n := by
    have := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow, Real.log_mul (by norm_num) (pow_pos w143865 P).ne', Real.log_pow] at this
  have hA : (h₀ : ℝ) ≤ 1 + 2 * P * Real.log x := by
    by_contra hc
    push_neg at hc
    have m1 := mul_lt_mul_of_pos_right hc (by linarith : (0 : ℝ) < Real.log 2)
    have w066881 := mul_le_mul_of_nonneg_left hln hP0
    have w894543 := mul_nonneg (mul_nonneg hP0 (by linarith : (0 : ℝ) ≤ Real.log x))
      (by linarith : (0 : ℝ) ≤ 2 * Real.log 2 - 1)
    nlinarith
  have w262360 : (0 : ℝ) ≤ Real.log (h * T) := by linarith
  have hB : (h₀ : ℝ) + 1 ≤ 2 * ((P : ℝ) + 2) * Real.log x := by nlinarith
  have hu : 1 ≤ Real.log x * Real.log (h * T) := one_le_mul_of_one_le_of_one_le w246520 w646872
  have w074984 : 200 * ((P : ℝ) + 2) ≤ w881715 := by linarith
  calc 100 * ((h₀ : ℝ) + 1) * Real.log (h * T)
      ≤ 100 * (2 * ((P : ℝ) + 2) * Real.log x) * Real.log (h * T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) w262360
    _ = (200 * ((P : ℝ) + 2)) * (Real.log x * Real.log (h * T)) := by ring
    _ ≤ w881715 * (Real.log x * Real.log (h * T)) ^ 2 :=
        mul_le_mul w074984 (by nlinarith) (by linarith) (by linarith)
    _ = w881715 * Real.log x ^ 2 * Real.log (h * T) ^ 2 := by ring
    _ ≤ n := hS

theorem w332089 {x C w881715 h T : ℝ} {n eq : ℕ} (hx : 3 ≤ x) (hn : (n : ℝ) ≤ x) (hn1 : 1 ≤ n) (hC : 0 ≤ C)
    (heq : (eq : ℝ) * Real.log 2 ≤ C * n * Real.log n) (hh : 1 ≤ h) (hT : 1 ≤ T) (hKs : 10 ^ 6 * C ≤ w881715)
    (hS : w881715 * Real.log x ^ 2 * Real.log (h * T) ^ 2 ≤ n) :
    10 ^ 5 * (eq : ℝ) * Real.log T ^ 2 ≤ (n : ℝ) ^ 2 := by
  have w667311 := Real.log_two_gt_d9
  have w143865 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have w246520 : 1 ≤ Real.log x := by
    have he := Real.exp_one_lt_d9
    have : Real.log (Real.exp 1) ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (by linarith)
    rwa [Real.log_exp] at this
  have hln : Real.log n ≤ Real.log x := Real.log_le_log w143865 hn
  have w979414 : (0 : ℝ) ≤ eq := Nat.cast_nonneg _
  have hE : (eq : ℝ) ≤ 2 * C * n * Real.log x := by
    have m1 := mul_le_mul_of_nonneg_left hln (mul_nonneg hC w143865.le)
    have w066881 := mul_nonneg w979414 (by linarith : (0 : ℝ) ≤ 2 * Real.log 2 - 1)
    nlinarith
  have w404670 : 0 ≤ Real.log T := Real.log_nonneg hT
  have w762939 : Real.log T ≤ Real.log (h * T) := Real.log_le_log (by linarith) (by nlinarith)
  have w944431 : Real.log T ^ 2 ≤ Real.log (h * T) ^ 2 := pow_le_pow_left₀ w404670 w762939 2
  have w578897 : Real.log x ≤ Real.log x ^ 2 := by nlinarith
  have w686387 : 0 ≤ 2 * 10 ^ 5 * C * Real.log (h * T) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg _)
  have hK : 2 * 10 ^ 5 * C * Real.log x * Real.log (h * T) ^ 2 ≤ n := by
    calc 2 * 10 ^ 5 * C * Real.log x * Real.log (h * T) ^ 2
        = (2 * 10 ^ 5 * C * Real.log (h * T) ^ 2) * Real.log x := by ring
      _ ≤ (2 * 10 ^ 5 * C * Real.log (h * T) ^ 2) * Real.log x ^ 2 := mul_le_mul_of_nonneg_left w578897 w686387
      _ = (2 * 10 ^ 5 * C) * (Real.log x ^ 2 * Real.log (h * T) ^ 2) := by ring
      _ ≤ w881715 * (Real.log x ^ 2 * Real.log (h * T) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = w881715 * Real.log x ^ 2 * Real.log (h * T) ^ 2 := by ring
      _ ≤ n := hS
  calc 10 ^ 5 * (eq : ℝ) * Real.log T ^ 2
      ≤ 10 ^ 5 * (2 * C * n * Real.log x) * Real.log (h * T) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num)) w944431 (sq_nonneg _)
          (mul_nonneg (by norm_num) (by linarith))
    _ = (n : ℝ) * (2 * 10 ^ 5 * C * Real.log x * Real.log (h * T) ^ 2) := by ring
    _ ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left hK w143865.le
    _ = (n : ℝ) ^ 2 := by ring

end w920300.v468098.w784141.w851196
