module
public import P.M11065

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w798474

open w883580 w357961 w357961.w080701 w903466

theorem w733105 {N m G e Λ : ℝ} (hN1 : 1 ≤ N) (hN : N ≤ 3 * G ^ 2) (hm1 : 1 ≤ m) (hm : m ≤ G)
    (w049095 : m * e ≤ 1) (hG : 100 ≤ G) (he0 : 0 < e) (he : e ≤ 1 / 100) (hΛ : (G / e) ^ 20 ≤ Λ) :
    8 * (N * (m * G + 2)) * N ^ 3 * (N * (m * G) + 2000 * N * (N * (m * G + 2)) *
      Real.log (2 * (N * (m * G + 2)) / (m * e))) / e ^ 3 ≤ Λ := by
  set S := N * (m * G + 2) with hS
  have w736210 : 0 < G := by linarith
  have w763151 : m * G ≤ G ^ 2 := by nlinarith
  have hS0 : 0 < S := by positivity
  have hS2 : 2 ≤ S := by
    have h0 : 0 ≤ m * G := by positivity
    rw [hS]; nlinarith
  have w214926 : S ≤ 6 * G ^ 4 := by
    calc S = N * (m * G + 2) := rfl
      _ ≤ (3 * G ^ 2) * (2 * G ^ 2) := mul_le_mul hN (by nlinarith) (by positivity) (by positivity)
      _ = 6 * G ^ 4 := by ring
  have w572833 : 0 < m * e := by positivity
  have w262360 : 0 ≤ Real.log (2 * S / (m * e)) :=
    Real.log_nonneg (by rw [le_div_iff₀ w572833]; linarith)
  have hL : Real.log (2 * S / (m * e)) ≤ 12 * G ^ 4 / e := by
    refine (Real.log_le_self (by positivity)).trans ?_
    calc 2 * S / (m * e) ≤ 2 * S / e :=
          div_le_div_of_nonneg_left (by positivity) he0 (by nlinarith)
      _ ≤ 12 * G ^ 4 / e := div_le_div_of_nonneg_right (by linarith) he0.le
  have w394784 : G ^ 4 ≤ G ^ 10 / e := by
    rw [le_div_iff₀ he0]
    have h1 : G ^ 4 ≤ G ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : G ^ 4 * e ≤ G ^ 4 * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have w660186 : N * (m * G) + 2000 * N * S * Real.log (2 * S / (m * e)) ≤ 432003 * G ^ 10 / e := by
    have h1 : N * (m * G) ≤ 3 * G ^ 4 := by
      calc N * (m * G) ≤ (3 * G ^ 2) * G ^ 2 := mul_le_mul hN w763151 (by positivity) (by positivity)
        _ = 3 * G ^ 4 := by ring
    have h2 : 2000 * N * S * Real.log (2 * S / (m * e)) ≤ 2000 * (3 * G ^ 2) * (6 * G ^ 4) * (12 * G ^ 4 / e) := by
      have a1 : 2000 * N ≤ 2000 * (3 * G ^ 2) := by linarith
      have a2 : 2000 * N * S ≤ 2000 * (3 * G ^ 2) * (6 * G ^ 4) :=
        mul_le_mul a1 w214926 hS0.le (by positivity)
      exact mul_le_mul a2 hL w262360 (by positivity)
    have h3 : 2000 * (3 * G ^ 2) * (6 * G ^ 4) * (12 * G ^ 4 / e) = 432000 * G ^ 10 / e := by ring
    have h4 : 432003 * G ^ 10 / e = 3 * (G ^ 10 / e) + 432000 * G ^ 10 / e := by ring
    linarith
  have w096747 : 0 ≤ N * (m * G) + 2000 * N * S * Real.log (2 * S / (m * e)) := by positivity
  have w446516 : 8 * S * N ^ 3 * (N * (m * G) + 2000 * N * S * Real.log (2 * S / (m * e))) ≤
      559875888 * G ^ 20 / e := by
    have w747348 : 8 * S * N ^ 3 ≤ 8 * (6 * G ^ 4) * (3 * G ^ 2) ^ 3 := by
      have := pow_le_pow_left₀ (by linarith) hN 3
      have := mul_le_mul w214926 this (by positivity) (by positivity)
      nlinarith
    calc 8 * S * N ^ 3 * (N * (m * G) + 2000 * N * S * Real.log (2 * S / (m * e)))
        ≤ 8 * (6 * G ^ 4) * (3 * G ^ 2) ^ 3 * (432003 * G ^ 10 / e) :=
          mul_le_mul w747348 w660186 w096747 (by positivity)
      _ = 559875888 * G ^ 20 / e := by ring
  have w622682 : 559875888 * e ^ 16 ≤ 1 := by
    have : e ^ 16 ≤ (1 / 100) ^ 16 := pow_le_pow_left₀ he0.le he 16
    have h2 : (559875888 : ℝ) * (1 / 100) ^ 16 ≤ 1 := by norm_num
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  refine w446516.trans ?_
  have hk : (G / e) ^ 20 * e ^ 3 = G ^ 20 / e ^ 17 := by field_simp
  have hle : 559875888 * G ^ 20 / e ≤ G ^ 20 / e ^ 17 := by
    rw [div_le_div_iff₀ he0 (by positivity)]
    have w784110 : 0 ≤ G ^ 20 := by positivity
    have : 559875888 * G ^ 20 * e ^ 17 = (559875888 * e ^ 16) * (G ^ 20 * e) := by ring
    rw [this]
    have : 0 ≤ G ^ 20 * e := by positivity
    nlinarith
  calc 559875888 * G ^ 20 / e ≤ G ^ 20 / e ^ 17 := hle
    _ = (G / e) ^ 20 * e ^ 3 := hk.symm
    _ ≤ Λ * e ^ 3 := mul_le_mul_of_nonneg_right hΛ (by positivity)

theorem w665871 {T : ℝ} (hT : 100 ≤ T) : w001460 (2 * (T ^ 40)⁻¹) T ≤ (T ^ 9)⁻¹ := by
  have w404670 : 0 < T := by linarith
  set u : ℝ := T⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 100 := by rw [hu, one_div]; exact inv_anti₀ (by norm_num) hT
  have w070823 : u * T = 1 := inv_mul_cancel₀ w404670.ne'
  have w988032 : (T ^ 40)⁻¹ = u ^ 40 := by rw [hu, inv_pow]
  have w089285 : (T ^ 9)⁻¹ = u ^ 9 := by rw [hu, inv_pow]
  rw [w988032, w089285]
  unfold w001460
  set x : ℝ := 2 * u ^ 40 with hx
  have hx0 : 0 < x := by positivity
  have w815296 : x ≤ (u ^ 19) ^ 2 := by
    have : 2 * u ^ 2 ≤ 1 := by nlinarith
    have h : x = (2 * u ^ 2) * u ^ 38 := by rw [hx]; ring
    rw [h]
    have e : (u ^ 19) ^ 2 = u ^ 38 := by ring
    rw [e]
    have : 0 ≤ u ^ 38 := by positivity
    nlinarith
  have hx1 : x ≤ 1 := by
    have : (u ^ 19) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ hu0.le (by linarith))
    linarith
  have w341115 : x ^ ((3 : ℝ) / 4) ≤ u ^ 19 := by
    calc x ^ ((3 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by norm_num)
      _ = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
      _ ≤ Real.sqrt ((u ^ 19) ^ 2) := Real.sqrt_le_sqrt w815296
      _ = u ^ 19 := Real.sqrt_sq (by positivity)
  have w254762 : x * T = 2 * u ^ 39 := by
    rw [hx]
    have : u ^ 40 * T = u ^ 39 * (u * T) := by ring
    rw [mul_assoc, this, w070823]; ring
  have w660186 : 3 * x ^ ((3 : ℝ) / 4) + x * T ≤ (u ^ 9) ^ 2 := by
    rw [w254762]
    have a : u ^ 39 ≤ u ^ 19 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have b : 5 * u ^ 19 ≤ (u ^ 9) ^ 2 := by
      have : (u ^ 9) ^ 2 = u ^ 18 := by ring
      rw [this]
      have : u ^ 19 = u * u ^ 18 := by ring
      rw [this]
      have : 0 ≤ u ^ 18 := by positivity
      nlinarith
    linarith
  calc Real.sqrt (3 * x ^ ((3 : ℝ) / 4) + x * T) ≤ Real.sqrt ((u ^ 9) ^ 2) := Real.sqrt_le_sqrt w660186
    _ = u ^ 9 := Real.sqrt_sq (by positivity)

theorem w855056 (A : v746865) (P : Nat.Primes) (c : ℝ≥0) (y : A.M.F) :
    A.w420401 P (c • y) = c • A.w420401 P y := by
  unfold v746865.w420401
  exact w560912.w903514 _ _ _ c y

theorem w170960 {T e τ m : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ 20)⁻¹) (w551961 : 0 ≤ τ)
    (hτ : τ ≤ (e / T) ^ 4) (hm : m ≤ T) : (m + 4) * τ ≤ (T ^ 40)⁻¹ := by
  have w404670 : 0 < T := by linarith
  set u : ℝ := T⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 100 := by rw [hu, one_div]; exact inv_anti₀ (by norm_num) hT
  have w070823 : u * T = 1 := inv_mul_cancel₀ w404670.ne'
  have w638318 : (T ^ 20)⁻¹ = u ^ 20 := by rw [hu, inv_pow]
  have w988032 : (T ^ 40)⁻¹ = u ^ 40 := by rw [hu, inv_pow]
  rw [w638318] at he
  rw [w988032]
  have w251178 : e / T ≤ u ^ 21 := by
    rw [div_eq_mul_inv, ← hu]
    have : u ^ 21 = u ^ 20 * u := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right he hu0.le
  have hτ' : τ ≤ u ^ 84 := by
    refine hτ.trans ?_
    have := pow_le_pow_left₀ (div_nonneg he0 w404670.le) w251178 4
    calc (e / T) ^ 4 ≤ (u ^ 21) ^ 4 := this
      _ = u ^ 84 := by ring
  have w220255 : m + 4 ≤ 2 * T := by linarith
  have h1 : (m + 4) * τ ≤ 2 * T * u ^ 84 := mul_le_mul w220255 hτ' w551961 (by positivity)
  have h2 : 2 * T * u ^ 84 = 2 * u ^ 83 := by
    have : T * u ^ 84 = (u * T) * u ^ 83 := by ring
    rw [mul_assoc, this, w070823]; ring
  have h3 : 2 * u ^ 83 ≤ u ^ 40 := by
    have : u ^ 83 = u ^ 43 * u ^ 40 := by ring
    rw [this]
    have a : u ^ 43 ≤ u := by
      have := pow_le_pow_of_le_one hu0.le (by linarith : u ≤ 1) (by norm_num : 1 ≤ 43)
      simpa using this
    have : 0 ≤ u ^ 40 := by positivity
    nlinarith
  linarith

theorem w367848 {T e N m k : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ 20)⁻¹) 
    (hN : N ≤ 2 * T ^ 2) (hm0 : 0 ≤ m) (hm : m ≤ T) (w532320 : 0 ≤ k) (hk : k ≤ (T ^ 9)⁻¹) :
    20 * (N + 1) * (m * e) + e + N * (m * (e + 4 * k)) ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have w404670 : 0 < T := by linarith
  set u : ℝ := T⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 100 := by rw [hu, one_div]; exact inv_anti₀ (by norm_num) hT
  have w070823 : u * T = 1 := inv_mul_cancel₀ w404670.ne'
  have w638318 : (T ^ 20)⁻¹ = u ^ 20 := by rw [hu, inv_pow]
  have w089285 : (T ^ 9)⁻¹ = u ^ 9 := by rw [hu, inv_pow]
  rw [w638318] at he
  rw [w089285] at hk
  have w194011 : N * m ≤ 2 * T ^ 3 := by
    calc N * m ≤ (2 * T ^ 2) * T := mul_le_mul hN hm hm0 (by positivity)
      _ = 2 * T ^ 3 := by ring
  have w767946 : (N + 1) * m ≤ 3 * T ^ 3 := by
    have : T ^ 2 ≥ 1 := by nlinarith
    calc (N + 1) * m ≤ (3 * T ^ 2) * T := mul_le_mul (by linarith) hm hm0 (by positivity)
      _ = 3 * T ^ 3 := by ring
  have w207593 : T ^ 3 * u ^ 20 = u ^ 17 := by
    have : T ^ 3 * u ^ 20 = (u * T) ^ 3 * u ^ 17 := by ring
    rw [this, w070823]; ring
  have w673434 : T ^ 3 * u ^ 9 = u ^ 6 := by
    have : T ^ 3 * u ^ 9 = (u * T) ^ 3 * u ^ 6 := by ring
    rw [this, w070823]; ring
  have a1 : 20 * (N + 1) * (m * e) ≤ 60 * u ^ 17 := by
    have : 20 * (N + 1) * (m * e) = 20 * (((N + 1) * m) * e) := by ring
    rw [this]
    have := mul_le_mul w767946 he he0 (by positivity)
    nlinarith
  have a2 : N * (m * (e + 4 * k)) ≤ 2 * u ^ 17 + 8 * u ^ 6 := by
    have : N * (m * (e + 4 * k)) = (N * m) * (e + 4 * k) := by ring
    rw [this]
    have h := mul_le_mul w194011 (by linarith : e + 4 * k ≤ u ^ 20 + 4 * u ^ 9) (by positivity) (by positivity)
    have : 2 * T ^ 3 * (u ^ 20 + 4 * u ^ 9) = 2 * (T ^ 3 * u ^ 20) + 8 * (T ^ 3 * u ^ 9) := by ring
    rw [this, w207593, w673434] at h
    exact h
  have w740289 : 60 * u ^ 17 + u ^ 20 + (2 * u ^ 17 + 8 * u ^ 6) ≤ u := by
    have w355749 : u ^ 6 ≤ u * (1 / 100) ^ 5 := by
      have : u ^ 6 = u * u ^ 5 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 5) hu0.le
    have w568979 : u ^ 17 ≤ u ^ 6 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have w748224 : u ^ 20 ≤ u ^ 6 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have : (1 / 100 : ℝ) ^ 5 = 1 / 10 ^ 10 := by norm_num
    rw [this] at w355749
    nlinarith
  have hfin : u ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
    have : u = T ^ (-1 : ℝ) := by rw [hu, Real.rpow_neg_one]
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  linarith

end w920300.w798474
