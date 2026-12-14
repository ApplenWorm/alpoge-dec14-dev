module

public import P.M40988
public import P.M03828
public import P.M39391

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology Set

theorem w210614 {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) :
    w155627 y = 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
  unfold w155627
  rw [max_eq_left (by linarith)]
  field_simp
  ring

theorem w351082 {y : ℝ} (h : 1 ≤ y) : w155627 y = y⁻¹ := by
  unfold w155627
  rw [max_eq_right (by linarith)]
  simp

theorem w655852 (u : ℝ) :
    HasDerivAt (fun u : ℝ => 4 * u - 3 * u ^ 2 + 4 / 3 * u ^ 3 - u ^ 4 / 4)
      (4 - 6 * u + 4 * u ^ 2 - u ^ 3) u := by
  have h := ((((hasDerivAt_id u).const_mul 4).sub ((hasDerivAt_pow 2 u).const_mul 3)).add
    ((hasDerivAt_pow 3 u).const_mul (4 / 3))).sub ((hasDerivAt_pow 4 u).div_const 4)
  convert h using 1
  · ext x
    simp
  · norm_num
    ring

theorem w150666 {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    w873176 y = 4 * y - 3 * y ^ 2 + 4 / 3 * y ^ 3 - y ^ 4 / 4 := by
  unfold w873176
  have hc : ∫ u in (0 : ℝ)..y, w155627 u =
      ∫ u in (0 : ℝ)..y, (4 - 6 * u + 4 * u ^ 2 - u ^ 3) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le h0] at hu
    exact w210614 hu.1 (hu.2.trans h1)
  rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => w655852 u) (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

theorem w628524 :
    IntervalIntegrable w155627 volume 0 1 := by
  have hp : IntervalIntegrable (fun u : ℝ => 4 - 6 * u + 4 * u ^ 2 - u ^ 3) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegrable_iff] at hp ⊢
  refine hp.congr_fun (fun u hu => ?_) measurableSet_uIoc
  rw [Set.uIoc_of_le zero_le_one] at hu
  exact (w210614 hu.1 hu.2).symm

theorem w274622 {y : ℝ} (h : 1 ≤ y) :
    w873176 y = 25 / 12 + Real.log y := by
  have heq : Set.EqOn w155627 (fun u : ℝ => u⁻¹) (Set.uIcc 1 y) := by
    intro u hu
    rw [Set.uIcc_of_le h] at hu
    exact w351082 hu.1
  have hcont : ContinuousOn w155627 (Set.uIcc 1 y) := by
    refine (continuousOn_inv₀.mono fun u hu => ?_).congr heq
    rw [Set.uIcc_of_le h] at hu
    exact Set.mem_compl_singleton_iff.2 (zero_lt_one.trans_le hu.1).ne'
  have h1 := w150666 zero_le_one le_rfl
  unfold w873176 at h1 ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals w628524
    hcont.intervalIntegrable, h1, intervalIntegral.integral_congr heq,
    integral_inv_of_pos zero_lt_one (by linarith)]
  norm_num

theorem w984127 (k : ℕ) (u : ℝ) : rexp (-(k * u)) = rexp (-u) ^ k := by
  rw [← Real.exp_nat_mul]
  ring_nf

theorem w531286 {u : ℝ} (hu : 0 ≤ u) :
    w507377 0 u * rexp (-u) = 4 * rexp (-(1 * u)) - 12 * rexp (-(2 * u)) +
      12 * rexp (-(3 * u)) - 4 * rexp (-(4 * u)) := by
  have h1 : 0 ≤ 1 - rexp (-u) := by
    have := Real.exp_le_one_iff.2 (by linarith : -u ≤ 0)
    linarith
  have e1 : rexp (-(1 * u)) = rexp (-u) ^ 1 := by exact_mod_cast w984127 1 u
  have e2 : rexp (-(2 * u)) = rexp (-u) ^ 2 := by exact_mod_cast w984127 2 u
  have w694113 : rexp (-(3 * u)) = rexp (-u) ^ 3 := by exact_mod_cast w984127 3 u
  have w033666 : rexp (-(4 * u)) = rexp (-u) ^ 4 := by exact_mod_cast w984127 4 u
  simp only [w507377, zero_sub, max_eq_left h1, e1, e2, w694113, w033666]
  ring

theorem w113657 {b σ : ℝ} (hb : 0 ≤ b) (hσ : 0 < σ) :
    IntegrableOn (fun t => max (t - b) 0 * rexp (-(σ * t))) (Ioi 0) := by
  refine (w379520 hσ).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (max_le (by linarith) (le_of_lt ht)) (Real.exp_pos _).le

end w883580
