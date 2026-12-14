module
public import P.M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757.w427327

open w920300.w771498

theorem w903671 {w076845 C' Θ h r R N lq w864910 : ℝ} {w007812 : ℕ} (w690237 : 1 ≤ w076845) (hC' : w076845 ≤ C') (hΘ : 100 ≤ Θ)
    (hh : 1 ≤ h) (hr0 : 0 ≤ r) (hr : r ≤ Θ) (w221876 : 0 ≤ R) (hR : R ≤ Θ) (w595136 : 0 ≤ N) (hN : N ≤ 2 * Θ ^ 2)
    (w881253 : 0 ≤ lq) (hlq : lq ≤ Θ) (w662980 : 0 ≤ w864910) (w180663 : w864910 ≤ Θ) (w569335 : 2 / 5 * h * C' * Θ ^ 6 ≤ w007812)
    (w424376 : (w007812 : ℝ) ≤ 2 / 5 * h * C' * Θ ^ 6 + 1) :
    w076845 * r ^ 2 * (R + Real.sqrt (N * lq) * w864910) * (2 / 5 * h) ≤ w007812 ∧
      (w007812 : ℝ) ≤ 2 / 5 * h * (C' * Θ ^ 7) ^ w076845 := by
  have w423507 : 0 ≤ Θ := by linarith
  have w320015 : 1 ≤ C' := le_trans w690237 hC'
  have hs : Real.sqrt (N * lq) ≤ Θ ^ 2 := by
    have h1 : N * lq ≤ 2 * Θ ^ 2 * Θ := mul_le_mul hN hlq w881253 (by positivity)
    have h3 : 0 ≤ Θ ^ 3 * (Θ - 2) := mul_nonneg (pow_nonneg w423507 3) (by linarith)
    have h2 : 2 * Θ ^ 2 * Θ ≤ (Θ ^ 2) ^ 2 := by nlinarith [h3]
    calc Real.sqrt (N * lq) ≤ Real.sqrt ((Θ ^ 2) ^ 2) := Real.sqrt_le_sqrt (le_trans h1 h2)
      _ = Θ ^ 2 := Real.sqrt_sq (by positivity)
  have w966046 : 0 ≤ R + Real.sqrt (N * lq) * w864910 := add_nonneg w221876 (mul_nonneg (Real.sqrt_nonneg _) w662980)
  have hX : R + Real.sqrt (N * lq) * w864910 ≤ Θ + Θ ^ 2 * Θ :=
    add_le_add hR (mul_le_mul hs w180663 w662980 (by positivity))
  have w367731 : r ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have w911673 : r ^ 2 * (R + Real.sqrt (N * lq) * w864910) ≤ Θ ^ 6 := by
    have h1 : r ^ 2 * (R + Real.sqrt (N * lq) * w864910) ≤ Θ ^ 2 * (Θ + Θ ^ 2 * Θ) :=
      mul_le_mul w367731 hX w966046 (by positivity)
    have h5 : 0 ≤ Θ ^ 5 * (Θ - 2) := mul_nonneg (pow_nonneg w423507 5) (by linarith)
    have w329684 : Θ ^ 3 ≤ Θ ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith [h5, w329684]
  have hϖ : 0 ≤ 2 / 5 * h := by linarith
  refine ⟨?_, ?_⟩
  · calc w076845 * r ^ 2 * (R + Real.sqrt (N * lq) * w864910) * (2 / 5 * h)
          = w076845 * (r ^ 2 * (R + Real.sqrt (N * lq) * w864910)) * (2 / 5 * h) := by ring
      _ ≤ C' * Θ ^ 6 * (2 / 5 * h) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hC' w911673 (mul_nonneg (by positivity) w966046) (by linarith)) hϖ
      _ = 2 / 5 * h * C' * Θ ^ 6 := by ring
      _ ≤ w007812 := w569335
  · have hP : 2 / 5 ≤ 2 / 5 * h * C' * Θ ^ 6 := by
      have h1 : (1 : ℝ) ≤ Θ ^ 6 := one_le_pow₀ (by linarith)
      have h2 : 1 ≤ C' * Θ ^ 6 := by nlinarith
      nlinarith
    have hbase : 1 ≤ C' * Θ ^ 7 := by
      have h1 : (1 : ℝ) ≤ Θ ^ 7 := one_le_pow₀ (by linarith)
      nlinarith
    have w462571 : C' * Θ ^ 7 ≤ (C' * Θ ^ 7) ^ w076845 := by
      calc C' * Θ ^ 7 = (C' * Θ ^ 7) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (C' * Θ ^ 7) ^ w076845 := Real.rpow_le_rpow_of_exponent_le hbase w690237
    have w134757 : 2 / 5 * h * (C' * Θ ^ 7) = 2 / 5 * h * C' * Θ ^ 6 * Θ := by ring
    have w812891 : 2 / 5 * h * C' * Θ ^ 6 * 100 ≤ 2 / 5 * h * C' * Θ ^ 6 * Θ :=
      mul_le_mul_of_nonneg_left hΘ (by linarith)
    calc (w007812 : ℝ) ≤ 2 / 5 * h * (C' * Θ ^ 7) := by rw [w134757]; linarith
      _ ≤ 2 / 5 * h * (C' * Θ ^ 7) ^ w076845 := mul_le_mul_of_nonneg_left w462571 hϖ

theorem w685474 {h W w696482 D X s e L nn m ε ν N₀ C₂ C w525304 : ℝ} {r : ℕ} (hh : 0 ≤ h) (w547309 : 0 ≤ W)
    (w716797 : w696482 = ((r : ℝ) + 1) / 2 * W) (hW : W ≤ N₀ * nn) (hD : D ≤ h * W * s + h * N₀ * X)
    (hs : s ≤ e + 4 * nn * L) (w262360 : 0 ≤ L) (hL : L ≤ 1) (hX : 0 ≤ X) (hr : 1 ≤ r) (hrn : (r : ℝ) ≤ nn)
    (hm0 : 0 ≤ m) (hmn : m ≤ nn) (hN₀ : 1 ≤ N₀) (hε0 : 0 ≤ ε) (w316566 : ε ≤ 1) (w221587 : 0 ≤ ν)
    (hν : ν ≤ (ε + Real.sqrt (m + 1)) * Real.sqrt N₀) (hC₂ : 0 ≤ C₂) (hC : C₂ + 3 ≤ C) (htc : w525304 ≤ h) :
    (10 * (r : ℝ))⁻¹ * (10 * (((r + 1).choose 2 : ℕ) : ℝ) * D + C₂ * (2 / 5 * h) * (r : ℝ) ^ 3 * (ν + 1) ^ 2) + w525304 ≤
      h * w696482 * e + C * h * (N₀ * ((r : ℝ) + 1)) * (X + nn ^ 2) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hnn : 1 ≤ nn := le_trans hr1 hrn
  have hch : (((r + 1).choose 2 : ℕ) : ℝ) = ((r : ℝ) + 1) * r / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have hLHS : (10 * (r : ℝ))⁻¹ * (10 * (((r + 1).choose 2 : ℕ) : ℝ) * D + C₂ * (2 / 5 * h) * (r : ℝ) ^ 3 * (ν + 1) ^ 2) =
      ((r : ℝ) + 1) / 2 * D + C₂ * h * ((r : ℝ) ^ 2 * (ν + 1) ^ 2) / 25 := by
    rw [hch]; field_simp; ring
  rw [hLHS, w716797]
  have w595136 : (0 : ℝ) ≤ N₀ := by linarith
  have hs1 : 1 ≤ Real.sqrt (m + 1) := Real.one_le_sqrt.mpr (by linarith)
  have hs0 : 1 ≤ Real.sqrt N₀ := Real.one_le_sqrt.mpr hN₀
  have w563615 : ν + 1 ≤ 3 * Real.sqrt (m + 1) * Real.sqrt N₀ := by
    have a1 : ε * Real.sqrt N₀ ≤ Real.sqrt N₀ := mul_le_of_le_one_left (Real.sqrt_nonneg _) w316566
    have a2 : Real.sqrt N₀ ≤ Real.sqrt (m + 1) * Real.sqrt N₀ := le_mul_of_one_le_left (Real.sqrt_nonneg _) hs1
    have a3 : ν ≤ ε * Real.sqrt N₀ + Real.sqrt (m + 1) * Real.sqrt N₀ := by linarith [hν, add_mul ε (Real.sqrt (m + 1)) (Real.sqrt N₀)]
    linarith
  have w678936 : (ν + 1) ^ 2 ≤ 9 * (nn + 1) * N₀ := by
    have h1 : (ν + 1) ^ 2 ≤ (3 * Real.sqrt (m + 1) * Real.sqrt N₀) ^ 2 := pow_le_pow_left₀ (by linarith) w563615 2
    have h2 : (3 * Real.sqrt (m + 1) * Real.sqrt N₀) ^ 2 = 9 * (m + 1) * N₀ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
    have h3 : 9 * (m + 1) * N₀ ≤ 9 * (nn + 1) * N₀ := mul_le_mul_of_nonneg_right (by linarith) w595136
    linarith
  have w701365 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
  have hQ : 0 ≤ h * ((r : ℝ) + 1) * N₀ := mul_nonneg (mul_nonneg hh w701365) w595136
  have w398051 : 0 ≤ h * ((r : ℝ) + 1) * N₀ * nn ^ 2 := mul_nonneg hQ (by positivity)
  have w216735 : 0 ≤ h * ((r : ℝ) + 1) * N₀ * X := mul_nonneg hQ hX
  have hA : ((r : ℝ) + 1) / 2 * D ≤ ((r : ℝ) + 1) / 2 * (h * W * e) + ((r : ℝ) + 1) / 2 * (h * W * (4 * nn * L)) +
      h * ((r : ℝ) + 1) * N₀ * X / 2 := by
    have h1 : h * W * s ≤ h * W * (e + 4 * nn * L) := mul_le_mul_of_nonneg_left hs (mul_nonneg hh w547309)
    have h2 : ((r : ℝ) + 1) / 2 * D ≤ ((r : ℝ) + 1) / 2 * (h * W * (e + 4 * nn * L) + h * N₀ * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : ((r : ℝ) + 1) / 2 * (h * W * (e + 4 * nn * L) + h * N₀ * X) = ((r : ℝ) + 1) / 2 * (h * W * e) +
        ((r : ℝ) + 1) / 2 * (h * W * (4 * nn * L)) + h * ((r : ℝ) + 1) * N₀ * X / 2 := by ring
    linarith
  have hB : ((r : ℝ) + 1) / 2 * (h * W * (4 * nn * L)) ≤ 2 * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) := by
    have h1 : W * L ≤ N₀ * nn := le_trans (mul_le_of_le_one_right w547309 hL) hW
    have h2 : h * ((r : ℝ) + 1) * nn * (W * L) ≤ h * ((r : ℝ) + 1) * nn * (N₀ * nn) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hh w701365) (by linarith))
    calc ((r : ℝ) + 1) / 2 * (h * W * (4 * nn * L)) = 2 * (h * ((r : ℝ) + 1) * nn * (W * L)) := by ring
      _ ≤ 2 * (h * ((r : ℝ) + 1) * nn * (N₀ * nn)) := by linarith
      _ = 2 * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) := by ring
  have w177481 : C₂ * h * ((r : ℝ) ^ 2 * (ν + 1) ^ 2) / 25 ≤ C₂ * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) := by
    have h1 : (r : ℝ) ^ 2 * (ν + 1) ^ 2 ≤ (r : ℝ) ^ 2 * (9 * (nn + 1) * N₀) :=
      mul_le_mul_of_nonneg_left w678936 (by positivity)
    have w747348 : (r : ℝ) ^ 2 ≤ ((r : ℝ) + 1) * nn := by
      calc (r : ℝ) ^ 2 = (r : ℝ) * r := by ring
        _ ≤ ((r : ℝ) + 1) * nn := mul_le_mul (by linarith) hrn (by positivity) w701365
    have h2 : (r : ℝ) ^ 2 * (nn + 1) ≤ 2 * ((r : ℝ) + 1) * nn ^ 2 := by
      calc (r : ℝ) ^ 2 * (nn + 1) ≤ (((r : ℝ) + 1) * nn) * (nn + 1) := mul_le_mul_of_nonneg_right w747348 (by linarith)
        _ ≤ (((r : ℝ) + 1) * nn) * (2 * nn) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg w701365 (by linarith))
        _ = 2 * ((r : ℝ) + 1) * nn ^ 2 := by ring
    have h3 : (r : ℝ) ^ 2 * (9 * (nn + 1) * N₀) ≤ 9 * N₀ * (2 * ((r : ℝ) + 1) * nn ^ 2) := by
      calc (r : ℝ) ^ 2 * (9 * (nn + 1) * N₀) = 9 * N₀ * ((r : ℝ) ^ 2 * (nn + 1)) := by ring
        _ ≤ 9 * N₀ * (2 * ((r : ℝ) + 1) * nn ^ 2) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 : C₂ * h * ((r : ℝ) ^ 2 * (ν + 1) ^ 2) ≤ C₂ * h * (9 * N₀ * (2 * ((r : ℝ) + 1) * nn ^ 2)) :=
      mul_le_mul_of_nonneg_left (le_trans h1 h3) (mul_nonneg hC₂ hh)
    have h5 : 0 ≤ C₂ * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) := mul_nonneg hC₂ w398051
    have w911673 : C₂ * h * (9 * N₀ * (2 * ((r : ℝ) + 1) * nn ^ 2)) = 18 * (C₂ * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2)) := by
      ring
    linarith
  have hE : w525304 ≤ h * ((r : ℝ) + 1) * N₀ * nn ^ 2 := by
    have h1 : 1 ≤ ((r : ℝ) + 1) * N₀ * nn ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hN₀) (one_le_pow₀ hnn)
    have h2 : h * 1 ≤ h * (((r : ℝ) + 1) * N₀ * nn ^ 2) := mul_le_mul_of_nonneg_left h1 hh
    have h3 : h * (((r : ℝ) + 1) * N₀ * nn ^ 2) = h * ((r : ℝ) + 1) * N₀ * nn ^ 2 := by ring
    linarith
  have hK : (C₂ + 3) * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) ≤ C * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) :=
    mul_le_mul_of_nonneg_right hC w398051
  have hKX : (1 / 2 : ℝ) * (h * ((r : ℝ) + 1) * N₀ * X) ≤ C * (h * ((r : ℝ) + 1) * N₀ * X) :=
    mul_le_mul_of_nonneg_right (by linarith) w216735
  have hR : h * (((r : ℝ) + 1) / 2 * W) * e + C * h * (N₀ * ((r : ℝ) + 1)) * (X + nn ^ 2) =
      ((r : ℝ) + 1) / 2 * (h * W * e) + C * (h * ((r : ℝ) + 1) * N₀ * X) +
        C * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) := by ring
  rw [hR]
  linarith

theorem w779990 {ν ε m N₀ : ℝ} (hm : 0 ≤ m) (hN₀ : 1 ≤ N₀) (w316566 : ε ≤ 1)
    (hν : ν ≤ (ε + Real.sqrt (m + 1)) * Real.sqrt N₀) : ν + 1 ≤ 3 * Real.sqrt (m + 1) * Real.sqrt N₀ := by
  have hs1 : 1 ≤ Real.sqrt (m + 1) := Real.one_le_sqrt.mpr (by linarith)
  have hs0 : 1 ≤ Real.sqrt N₀ := Real.one_le_sqrt.mpr hN₀
  have a1 : ε * Real.sqrt N₀ ≤ Real.sqrt N₀ := mul_le_of_le_one_left (Real.sqrt_nonneg _) w316566
  have a2 : Real.sqrt N₀ ≤ Real.sqrt (m + 1) * Real.sqrt N₀ := le_mul_of_one_le_left (Real.sqrt_nonneg _) hs1
  have a3 : ν ≤ ε * Real.sqrt N₀ + Real.sqrt (m + 1) * Real.sqrt N₀ := by
    linarith [hν, add_mul ε (Real.sqrt (m + 1)) (Real.sqrt N₀)]
  linarith

theorem w100122 {η : ℝ} (hη : 0 < η) (w018422 : η ≤ 1 / 10000) : Real.exp (((w355499 η : ℤ) : ℝ) * η) ≤ 2 := by
  have a1 : ((w355499 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by unfold w355499; exact Int.ceil_lt_add_one _
  have a2 : ((w355499 η : ℤ) : ℝ) * η < Real.log 1.8 + η := by
    have := mul_lt_mul_of_pos_right a1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have a3 : Real.log 1.8 + 1 / 10 ≤ Real.log 2 := by
    have b := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2 / 1.8)
    rw [Real.log_div (by norm_num) (by norm_num)] at b
    norm_num at b ⊢
    linarith
  calc Real.exp (((w355499 η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    _ = 2 := Real.exp_log (by norm_num)

end w920300.v599355.w148757.w427327
