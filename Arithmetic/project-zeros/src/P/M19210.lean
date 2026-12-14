module
public import P.M14122
public import P.M23067

@[expose] public section

noncomputable section
namespace w920300.w665743.w578811

theorem w281674 {x a₄ ρ T B c c' L R : ℝ} (hx : 10000 ≤ x) (hB : 100 * |B| ≤ x) (w857782 : 1 ≤ T)
    (hX1 : 1 ≤ x ^ a₄) (hρ : ρ ≤ x ^ a₄) (hc1 : 1 ≤ c) (hc : c ≤ x ^ a₄ * (2 * x)) (w265974 : 1 ≤ c')
    (hc' : c' ≤ x ^ a₄ * x) (w262360 : 0 ≤ L) (hL : L ≤ |B| * x) (hR : x ^ (3 * a₄ + 10) ≤ R) :
    ρ * Real.sqrt c + 1 / T + 100 * Real.sqrt (c' * x ^ 4) * L ≤ R := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have hB0 := abs_nonneg B
  have hsq : ∀ y : ℝ, 1 ≤ y → Real.sqrt y ≤ y := fun y hy =>
    (Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ y); linarith)).trans
      (Real.sqrt_sq (by linarith)).le
  have w555566 : x ^ (3 * a₄ + 10) = (x ^ a₄) ^ 3 * x ^ 10 := by
    rw [Real.rpow_add hxpos, show (3 : ℝ) * a₄ = a₄ * ((3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul_natCast hxpos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [w555566] at hR
  have w401770 : 0 ≤ ρ ∨ ρ < 0 := le_or_gt 0 ρ
  have e1 : ρ * Real.sqrt c ≤ x ^ a₄ * (x ^ a₄ * (2 * x)) := by
    rcases w401770 with w401770 | w401770
    · exact mul_le_mul hρ ((hsq _ hc1).trans hc) (Real.sqrt_nonneg _) (by positivity)
    · have : ρ * Real.sqrt c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg w401770.le (Real.sqrt_nonneg _)
      have : 0 ≤ x ^ a₄ * (x ^ a₄ * (2 * x)) := by positivity
      linarith
  have w344415 : (1 : ℝ) ≤ c' * x ^ 4 := one_le_mul_of_one_le_of_one_le w265974 (one_le_pow₀ hx1)
  have e2 : Real.sqrt (c' * x ^ 4) ≤ x ^ a₄ * x * x ^ 4 :=
    (hsq _ w344415).trans (mul_le_mul_of_nonneg_right hc' (by positivity))
  have w694113 : 100 * Real.sqrt (c' * x ^ 4) * L ≤ 100 * (x ^ a₄ * x * x ^ 4) * (|B| * x) :=
    mul_le_mul (by linarith) hL w262360 (by positivity)
  have w033666 : 100 * |B| * (x ^ a₄ * x ^ 6) ≤ x * (x ^ a₄ * x ^ 6) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  have w574061 : 1 / T ≤ 1 := (div_le_one w404670).mpr w857782
  have hX2 : (x ^ a₄) ^ 2 ≤ (x ^ a₄) ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have w477127 : x ^ a₄ ≤ (x ^ a₄) ^ 3 := by simpa using pow_le_pow_right₀ hX1 (by norm_num : 1 ≤ 3)
  have h13 : (1 : ℝ) ≤ (x ^ a₄) ^ 3 := one_le_pow₀ hX1
  have f1 := mul_le_mul_of_nonneg_right hX2 (by positivity : (0 : ℝ) ≤ 2 * x)
  have f2 := mul_le_mul_of_nonneg_right w477127 (by positivity : (0 : ℝ) ≤ x ^ 7)
  have w207706 := mul_le_mul_of_nonneg_right h13 (by positivity : (0 : ℝ) ≤ x)
  have g1 : 3 * x ≤ x ^ 2 := by nlinarith
  have g2 : 2 * x ^ 9 ≤ x ^ 10 := by nlinarith [pow_nonneg hxpos.le 9]
  have w754179 : 3 * x + x ^ 7 ≤ x ^ 10 := by
    linarith [pow_le_pow_right₀ hx1 (show 2 ≤ 9 by norm_num), pow_le_pow_right₀ hx1 (show 7 ≤ 9 by norm_num)]
  have w816711 := mul_le_mul_of_nonneg_left w754179 (by positivity : (0 : ℝ) ≤ (x ^ a₄) ^ 3)
  linarith

theorem w757984 {x A ε o T Φ F c c' w w802905 : ℝ} (w751243 a : ℕ) (hx : 10000 ≤ x) (w857782 : 1 ≤ T)
    (hw : x ^ (w751243 + a + 6) ≤ w) (w738511 : w ≤ T) (w503105 : w ≤ Real.sqrt T) (hε0 : 0 ≤ ε) (w316566 : ε ≤ x ^ (-(A + 1)))
    (hA : A ≤ w751243) (ho : o ≤ w⁻¹) (w122121 : w802905 = w⁻¹) (w133111 : 1 ≤ Φ) (w217865 : Φ ≤ x ^ a * x) (hF : F ≤ Φ)
    (hc' : 0 < c') (hcc : c ≤ 4 * c') :
    o + 2 * (1 / T) + 5 * (1 / T) + (ε * Real.sqrt (c / c') + w802905 + w802905 + F / Real.sqrt T) * Real.sqrt Φ +
      2 * Φ / T ≤ x ^ (-A) * Real.sqrt Φ := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have hw0 : 0 < w := lt_of_lt_of_le (pow_pos hxpos _) hw
  have w125194 : 0 ≤ w⁻¹ := by positivity
  have w234203 : 0 < Real.sqrt T := Real.sqrt_pos.mpr w404670
  have w019127 : 0 < x ^ (-A) := Real.rpow_pos_of_pos hxpos _
  have w660618 : (x ^ w751243)⁻¹ ≤ x ^ (-A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hxpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hA)
  have w991838 : ε ≤ x ^ (-A) / x := by
    refine w316566.trans (le_of_eq ?_)
    rw [show -(A + 1) = -A - 1 by ring, Real.rpow_sub hxpos, Real.rpow_one]
  have w502249 : c / c' ≤ 4 := by
    rw [div_le_iff₀ hc']
    exact hcc
  have hsr : Real.sqrt (c / c') ≤ 2 := by
    calc _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt w502249
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hε₁ : ε * Real.sqrt (c / c') + w802905 + w802905 ≤ x ^ (-A) / 4 + 2 * w⁻¹ := by
    have h1 := mul_le_mul w991838 hsr (Real.sqrt_nonneg _) (by positivity)
    have h2 : x ^ (-A) / x * 2 ≤ x ^ (-A) / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hxpos (by norm_num)]
      have := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ x by linarith) w019127.le
      linarith
    rw [w122121]
    linarith
  have w600426 : 1 / T ≤ w⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hw0 w738511
  have w601808 : F / Real.sqrt T ≤ Φ * w⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hF (inv_anti₀ hw0 w503105) (by positivity) (by linarith)
  have w538297 : 2 * Φ / T ≤ 2 * Φ * w⁻¹ := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left w600426 (by linarith)
  have w036682 : 26 * Φ * x ^ w751243 ≤ w := by
    refine le_trans ?_ hw
    rw [pow_add, pow_add]
    have w492433 : 26 * x ≤ x ^ 6 := by
      have h2 : 26 * x ≤ x ^ 2 := by nlinarith
      linarith [pow_le_pow_right₀ hx1 (show 2 ≤ 6 by norm_num)]
    have h1 : 26 * Φ ≤ x ^ a * x ^ 6 := by
      have := mul_le_mul_of_nonneg_left w492433 (by positivity : (0 : ℝ) ≤ x ^ a)
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ x ^ w751243)
    linarith
  have w490319 : 13 * Φ * w⁻¹ ≤ x ^ (-A) / 2 := by
    have hxA : 0 < x ^ w751243 := by positivity
    have h1 : 13 * Φ * w⁻¹ ≤ (x ^ w751243)⁻¹ / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hw0]
      have h2 : (x ^ w751243)⁻¹ / 2 * (26 * Φ * x ^ w751243) ≤ (x ^ w751243)⁻¹ / 2 * w :=
        mul_le_mul_of_nonneg_left w036682 (by positivity)
      have h3 : (x ^ w751243)⁻¹ / 2 * (26 * Φ * x ^ w751243) = 13 * Φ := by
        field_simp
        ring
      linarith
    linarith
  have w607915 : (1 : ℝ) ≤ Real.sqrt Φ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt w133111
  have hsum : ε * Real.sqrt (c / c') + w802905 + w802905 + F / Real.sqrt T ≤ x ^ (-A) / 4 + 2 * w⁻¹ + Φ * w⁻¹ := by
    linarith
  have g1 := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ Real.sqrt Φ)
  have g2 : o + 2 * (1 / T) + 5 * (1 / T) ≤ 8 * w⁻¹ * Real.sqrt Φ := by
    have := le_mul_of_one_le_right w125194 w607915
    linarith
  have w731638 : 2 * Φ * w⁻¹ ≤ 2 * Φ * w⁻¹ * Real.sqrt Φ := le_mul_of_one_le_right (by positivity) w607915
  have w969539 : (x ^ (-A) / 4 + 13 * Φ * w⁻¹) * Real.sqrt Φ ≤ x ^ (-A) * Real.sqrt Φ :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have w120277 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w133111 w125194) (Real.sqrt_nonneg Φ)
  linarith

theorem w703336 {H T : ℝ} {ω : w883580.v052466} (hT : 10 ^ 12 ≤ T) (hH : T ^ 3 ≤ H) (hΛ : (H * T) ^ 280 ≤ ω.Λ) :
    w920300.v477383.w142918 ((H * T) ^ 2) T (1 / T) := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have w404670 : (0 : ℝ) < T := by linarith
  have w119855 : 1 ≤ H := le_trans (one_le_pow₀ w857782) hH
  have w188413 : T ≤ H * T := le_mul_of_one_le_left w404670.le w119855
  have w616052 : 1 ≤ H * T := w857782.trans w188413
  have w427622 : H * T ≤ (H * T) ^ 2 := by
    have := mul_le_mul_of_nonneg_left w616052 (by linarith : (0 : ℝ) ≤ H * T)
    linarith
  refine ⟨le_trans (by norm_num) (hT.trans (w188413.trans w427622)), le_trans (by norm_num) hT, w188413.trans w427622, ?_,
    le_rfl, (div_le_one w404670).mpr w857782, ⟨ω, ?_⟩⟩
  · calc T ^ 8 = (T ^ 3) ^ 2 * T ^ 2 := by ring
      _ ≤ H ^ 2 * T ^ 2 := by gcongr
      _ = (H * T) ^ 2 := by ring
  · calc ((H * T) ^ 2) ^ 140 = (H * T) ^ 280 := by ring
      _ ≤ ω.Λ := hΛ

theorem w479346 {x T : ℝ} (hx1 : 1 ≤ x) (w404670 : 0 < T) (k n : ℕ) (hn : n ≠ 0) (h : x ^ (k * n) ≤ T) :
    x ^ k ≤ T ^ ((n : ℝ)⁻¹) := by
  have h1 : (x ^ k) ^ n ≤ (T ^ ((n : ℝ)⁻¹)) ^ n := by
    rw [← pow_mul, Real.rpow_inv_natCast_pow w404670.le hn]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn).mp h1

theorem w187392 {T : ℝ} (w404670 : 0 < T) (hu : 4 ≤ T ^ (1 / 1000 : ℝ)) : 3 * T ^ (1 / 1000 : ℝ) ≤ T := by
  have w195143 : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have h2 : (T ^ (1 / 1000 : ℝ)) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [w195143] at h2
  have := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ T ^ (1 / 1000 : ℝ) by linarith)
    (by linarith : (0 : ℝ) ≤ T ^ (1 / 1000 : ℝ))
  nlinarith

theorem w775751 {x A ε o T Φ F c c' w802905 : ℝ} (w751243 a : ℕ) (hx : 10000 ≤ x) (w857782 : 1 ≤ T)
    (hw : x ^ (w751243 + a + 6) ≤ T ^ (1 / 243 : ℝ)) (hε0 : 0 ≤ ε) (w316566 : ε ≤ x ^ (-(A + 1))) (hA : A ≤ w751243)
    (ho : o ≤ T ^ (-(1 / 2 : ℝ))) (w122121 : w802905 = T ^ (-((1 / 3 : ℝ) ^ 5))) (w133111 : 1 ≤ Φ) (w217865 : Φ ≤ x ^ a * x)
    (hF : F ≤ Φ) (hc' : 0 < c') (hcc : c ≤ 4 * c') :
    o + 2 * (1 / T) + 5 * (1 / T) + (ε * Real.sqrt (c / c') + w802905 + w802905 + F / Real.sqrt T) * Real.sqrt Φ +
      2 * Φ / T ≤ x ^ (-A) * Real.sqrt Φ := by
  have w404670 : (0 : ℝ) < T := by linarith
  have hw0 : 0 < T ^ (1 / 243 : ℝ) := by positivity
  have w738511 : T ^ (1 / 243 : ℝ) ≤ T := by
    calc T ^ (1 / 243 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = T := Real.rpow_one _
  have w503105 : T ^ (1 / 243 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w965737 : w802905 = (T ^ (1 / 243 : ℝ))⁻¹ := by
    rw [w122121, show ((1 / 3 : ℝ) ^ 5) = 1 / 243 by norm_num, Real.rpow_neg w404670.le]
  have ho' : o ≤ (T ^ (1 / 243 : ℝ))⁻¹ := by
    refine ho.trans ?_
    rw [Real.rpow_neg w404670.le]
    exact inv_anti₀ hw0 w503105
  refine w757984 w751243 a hx w857782 hw w738511 ?_ hε0 w316566 hA ho' w965737 w133111 w217865 hF hc' hcc
  rw [Real.sqrt_eq_rpow]
  exact w503105

end w920300.w665743.w578811
