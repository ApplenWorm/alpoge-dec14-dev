import Mathlib
import P.M62595
import P.M10184

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K

open UpperHalfPlane ModularForm EisensteinSeries

namespace w847787

noncomputable section

def w488423 (k : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ+, ((ArithmeticFunction.sigma k (n : ℕ) : ℕ) : ℂ) * q ^ (n : ℕ)

theorem w535030 (k : ℕ) (hk : k ≤ 5) (q : ℂ) (hq : ‖q‖ ≤ 1 / 80) : ‖w488423 k q‖ ≤ 5 * ‖q‖ := by
  unfold w488423
  set r := ‖q‖ with hr
  have w575353 : 0 ≤ r := norm_nonneg _
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => ((ArithmeticFunction.sigma k n : ℕ) : ℂ) * q ^ n)]
  have h0 : 0 ≤ 64 * r := by positivity
  have h1 : 64 * r < 1 := by linarith
  have hs := (hasSum_geometric_of_lt_one h0 h1).mul_left r
  have hb : ∀ n : ℕ, ‖((ArithmeticFunction.sigma k (n + 1) : ℕ) : ℂ) * q ^ (n + 1)‖ ≤
      r * (64 * r) ^ n := by
    intro n
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hn : ArithmeticFunction.sigma k (n + 1) ≤ 64 ^ n := by
      calc ArithmeticFunction.sigma k (n + 1) ≤ (n + 1) ^ (k + 1) :=
            ArithmeticFunction.sigma_le_pow_succ k (n + 1)
        _ ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (2 ^ n) ^ 6 := Nat.pow_le_pow_left (Nat.lt_two_pow_self) 6
        _ = 64 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hn' : ((ArithmeticFunction.sigma k (n + 1) : ℕ) : ℝ) ≤ (64 : ℝ) ^ n := by exact_mod_cast hn
    calc ((ArithmeticFunction.sigma k (n + 1) : ℕ) : ℝ) * r ^ (n + 1) ≤ (64 : ℝ) ^ n * r ^ (n + 1) := by
          gcongr
      _ = r * (64 * r) ^ n := by rw [mul_pow, pow_succ]; ring
  refine (tsum_of_norm_bounded hs hb).trans ?_
  have h2 : 0 < 1 - 64 * r := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ h2]
  nlinarith

theorem w803120 (z : ℂ) (hz : 7 / 10 ≤ z.im) : ‖w099071.w221971 z‖ ≤ 1 / 80 := by
  have e : ‖w099071.w221971 z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
    unfold w099071.w221971
    rw [Complex.norm_exp]; congr 1; simp
  have hpi := Real.pi_gt_d4
  have h12 : Real.exp (-(2 * Real.pi * z.im)) ≤ Real.exp (-(4 + 398 / 1000)) := by
    apply Real.exp_le_exp.mpr; nlinarith
  rw [e]
  refine h12.trans ?_
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), Real.exp_add]
  have he := Real.exp_one_gt_d9
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have w353514 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith
  have h5 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 398 / 1000 by norm_num)
  rw [h4]
  calc ((1 / 80)⁻¹ : ℝ) ≤ (2718 / 1000) ^ 4 * (1 + 398 / 1000 + (398 / 1000) ^ 2 / 2) := by norm_num
    _ ≤ Real.exp 1 ^ 4 * Real.exp (398 / 1000) := by gcongr

theorem w556486 (τ : ℍ) : E2 τ = 1 - 24 * w488423 1 (w099071.w221971 τ) := E2_eq_tsum_cexp τ

theorem w746512 (τ : ℍ) : E₄ τ = 1 + 240 * w488423 3 (w099071.w221971 τ) := by
  have h : E₄ τ = _ := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) ⟨2, rfl⟩ τ
  have hc := EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ 1
  have h1 : (PowerSeries.coeff 1) (qExpansion 1 ⇑E₄) = 240 := E₄_qExpansion_coeff_one
  simp only [one_ne_zero, if_false] at hc
  rw [h1] at hc
  norm_num at hc
  have hs : (∑' n : ℕ+, ((ArithmeticFunction.sigma (4 - 1) (n : ℕ) : ℕ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ ((n : ℕ) : ℤ)) = w488423 3 (w099071.w221971 τ) := by
    simp only [zpow_natCast]; rfl
  rw [h, hs]
  linear_combination (-(w488423 3 (w099071.w221971 τ))) * hc

theorem w235232 (τ : ℍ) : E₆ τ = 1 - 504 * w488423 5 (w099071.w221971 τ) := by
  have h : E₆ τ = _ := EisensteinSeries.q_expansion_bernoulli (k := 6) (by norm_num) ⟨3, rfl⟩ τ
  have hc := EisensteinSeries.E_qExpansion_coeff (k := 6) (by norm_num) ⟨3, rfl⟩ 1
  have h1 : (PowerSeries.coeff 1) (qExpansion 1 ⇑E₆) = -504 := E₆_qExpansion_coeff_one
  simp only [one_ne_zero, if_false] at hc
  rw [h1] at hc
  norm_num at hc
  have hs : (∑' n : ℕ+, ((ArithmeticFunction.sigma (6 - 1) (n : ℕ) : ℕ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ ((n : ℕ) : ℤ)) = w488423 5 (w099071.w221971 τ) := by
    simp only [zpow_natCast]; rfl
  rw [h, hs]
  linear_combination (w488423 5 (w099071.w221971 τ)) * hc

theorem v094816 (q : ℂ) (hq : ‖q‖ ≤ 1 / 80) :
    ‖(∏' n : ℕ, (1 - q ^ (n + 1))) - 1‖ ≤ 21 / 10 * ‖q‖ := by
  set r := ‖q‖ with hr
  have w575353 : 0 ≤ r := norm_nonneg _
  have r1 : r < 1 := by linarith
  have hp := (multipliable_one_sub_pow (q := q) r1).hasProd
  have hs := (hasSum_geometric_of_lt_one w575353 r1).mul_left r
  refine le_of_tendsto ((hp.sub_const 1).norm) (Filter.Eventually.of_forall fun t => ?_)
  have h1 := Finset.norm_prod_one_add_sub_one_le t (fun n : ℕ => -q ^ (n + 1))
  have h2 : ∑ n ∈ t, ‖-q ^ (n + 1)‖ ≤ r * (1 - r)⁻¹ := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
      (sum_le_hasSum t (fun n _ => by positivity) hs)
    rw [norm_neg, norm_pow, pow_succ']
  have h3 : r * (1 - r)⁻¹ ≤ 21 / 20 * r := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    nlinarith
  have h4 := Real.abs_exp_sub_one_le (x := 21 / 20 * r) (by rw [abs_of_nonneg (by positivity)]; linarith)
  rw [abs_of_nonneg (show 0 ≤ 21 / 20 * r by positivity)] at h4
  have h5 := Real.exp_le_exp.2 (h2.trans h3)
  have w911673 := le_abs_self (Real.exp (21 / 20 * r) - 1)
  simp only [← sub_eq_add_neg] at h1
  linarith

theorem w972058 (P : ℂ) (r : ℝ) (hr : r ≤ 1 / 80) (h : ‖P - 1‖ ≤ 21 / 10 * r) :
    ‖P ^ 4 - 1‖ ≤ 10 * r := by
  obtain ⟨u, rfl⟩ : ∃ u, P = 1 + u := ⟨P - 1, by ring⟩
  rw [add_sub_cancel_left] at h
  have e : (1 + u) ^ 4 - 1 = u * (4 + u * (6 + u * (4 + u))) := by ring
  have u0 := norm_nonneg u
  have u1 : ‖u‖ ≤ 1 / 20 := by linarith
  have a1 : ‖4 + u‖ ≤ 5 := (norm_add_le _ _).trans (by simp only [Complex.norm_ofNat]; linarith)
  have a2 : ‖6 + u * (4 + u)‖ ≤ 7 := (norm_add_le _ _).trans (by
    simp only [Complex.norm_ofNat, norm_mul]; nlinarith [norm_nonneg (4 + u)])
  have a3 : ‖4 + u * (6 + u * (4 + u))‖ ≤ 9 / 2 := (norm_add_le _ _).trans (by
    simp only [Complex.norm_ofNat, norm_mul]; nlinarith [norm_nonneg (6 + u * (4 + u))])
  rw [e, norm_mul]
  nlinarith [norm_nonneg (4 + u * (6 + u * (4 + u)))]

theorem w072226 (z : ℂ) : w763186 z / w099071.w221971 (z / 6) = (∏' n : ℕ, (1 - w099071.w221971 z ^ (n + 1))) ^ 4 := by
  have h0 : w099071.w221971 (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have h1 : Function.Periodic.qParam 24 z ^ 4 = w099071.w221971 (z / 6) := by
    unfold w099071.w221971 Function.Periodic.qParam
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [div_eq_iff h0, w763186, eta, mul_pow, h1, mul_comm]
  simp only [eta_q_eq_pow]
  rfl

theorem w444202 (h : w211692.Z.w141886) (z : ℂ) (hz : z ∈ w099071.v017302) :
    HasDerivAt w188036 (w520537 * ((w188036 z ^ 2 - w137746 z) / 12)) z ∧
    HasDerivAt w137746 (w520537 * ((w188036 z * w137746 z - w316332 z) / 3)) z ∧
    HasDerivAt w316332 (w520537 * ((w188036 z * w316332 z - w137746 z ^ 2) / 2)) z ∧
    HasDerivAt eta (w520537 / 24 * w188036 z * eta z) z ∧ w849597 z = eta z ^ 24 ∧
    w099071.w478872 z = w137746 z ^ 3 / eta z ^ 24 ∧ eta z ^ 24 = (w137746 z ^ 3 - w316332 z ^ 2) / 1728 := by
  obtain ⟨r1, r2, w080042⟩ := h ⟨z, hz⟩
  rw [Derivative.normalizedDerivOfComplex, inv_mul_eq_iff_eq_mul₀ Complex.two_pi_I_ne_zero] at r1 r2 w080042
  have e : eta z ^ 24 = _ := discriminant_eq_E₄_cube_sub_E₆_sq ⟨z, hz⟩
  have n := eta_ne_zero hz
  have v2 : w188036 z = E2 ⟨z, hz⟩ := by simp only [w188036, ofComplex_apply_of_im_pos hz]
  have w490815 : w137746 z = E₄ ⟨z, hz⟩ := by simp only [w137746, ofComplex_apply_of_im_pos hz]
  have v6 : w316332 z = E₆ ⟨z, hz⟩ := by simp only [w316332, ofComplex_apply_of_im_pos hz]
  rw [v2, w490815, v6]
  simp only [w849597, w099071.w478872, w099071.w796585, ofComplex_apply_of_im_pos hz]
  exact ⟨(mdifferentiableAt_iff.1 (E2_mdifferentiable ⟨z, hz⟩)).hasDerivAt.congr_deriv r1,
    (mdifferentiableAt_iff.1 (ModularFormClass.holo E₄ ⟨z, hz⟩)).hasDerivAt.congr_deriv r2,
    (mdifferentiableAt_iff.1 (ModularFormClass.holo E₆ ⟨z, hz⟩)).hasDerivAt.congr_deriv w080042,
    (differentiableAt_eta_of_mem_upperHalfPlaneSet hz).hasDerivAt.congr_deriv (((div_eq_iff n).1
      (logDeriv_eta_eq_E2 ⟨z, hz⟩)).trans (by unfold w520537; ring)), rfl, rfl, e⟩

end

end w847787

open w847787 in
theorem w869256 (h : w211692.Z.w141886) : w847787 := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, w911673, h7⟩ := w444202 h z hz
    have n := eta_ne_zero hz
    have s0 : w763186 z ≠ 0 := pow_ne_zero 4 n
    have w215507 : w763186 z ^ 6 = eta z ^ 24 := (pow_mul _ 4 6).symm
    have hs : HasDerivAt w763186 (w520537 * w763186 z * w188036 z / 6) z :=
      (h4.fun_pow 4).congr_deriv (by unfold w763186; push_cast; ring)
    rw [← w215507] at h5 w911673 h7
    refine ⟨s0, h5.symm, ?_, ?_, hs.congr_deriv ?_,
      (h2.fun_div (hs.fun_pow 2) (pow_ne_zero 2 s0)).congr_deriv ?_,
      (h3.fun_div (hs.fun_pow 3) (pow_ne_zero 3 s0)).congr_deriv ?_,
      (h1.fun_div hs s0).congr_deriv ?_, h1.congr_deriv (by ring), h2.congr_deriv (by ring),
      h3.congr_deriv (by ring)⟩
    · unfold v113116 w731638
      field_simp
      linear_combination -1728 * h7
    · rw [w911673, v113116, div_pow, ← pow_mul]
    · unfold v153280; field_simp
    · unfold w731638; push_cast; field_simp; ring
    · unfold v113116; push_cast; field_simp; ring
    · unfold v153280 v113116; field_simp; ring
  · have hz' : 0 < z.im := by linarith
    have hq := w803120 z hz
    have v2 : w188036 z = 1 - 24 * w488423 1 (w099071.w221971 z) := by
      simp only [w188036, ofComplex_apply_of_im_pos hz']; exact w556486 ⟨z, hz'⟩
    have w490815 : w137746 z = 1 + 240 * w488423 3 (w099071.w221971 z) := by
      simp only [w137746, ofComplex_apply_of_im_pos hz']; exact w746512 ⟨z, hz'⟩
    have v6 : w316332 z = 1 - 504 * w488423 5 (w099071.w221971 z) := by
      simp only [w316332, ofComplex_apply_of_im_pos hz']; exact w235232 ⟨z, hz'⟩
    have w747348 := w535030 1 (by norm_num) _ hq
    have w462446 := w535030 3 (by norm_num) _ hq
    have w623347 := w535030 5 (by norm_num) _ hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [v2, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_ofNat]; linarith
    · rw [w490815, add_sub_cancel_left, norm_mul, Complex.norm_ofNat]; linarith
    · rw [v6, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_ofNat]; linarith
    · rw [w072226]; exact w972058 _ _ hq (v094816 _ hq)

end w160848.K
