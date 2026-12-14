module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

namespace w920300.w983485

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

private theorem w797615 {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : 0 < δ ^ 2 + s ^ 2 := by
  have h1 := pow_pos hδ 2
  have h2 := sq_nonneg s
  linarith

private theorem w395142 {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun s : ℝ => δ / (δ ^ 2 + s ^ 2) :=
  continuous_const.div (continuous_const.add (continuous_pow 2))
    fun s => (w797615 hδ s).ne'

private theorem w637831 {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) = 2 * Real.arctan (r / δ) := by
  have hderiv : ∀ x ∈ Set.uIcc (-r) r,
      HasDerivAt (fun x : ℝ => Real.arctan (x / δ)) (δ / (δ ^ 2 + x ^ 2)) x := by
    intro x _
    have h := ((hasDerivAt_id' x).div_const δ).arctan
    convert h using 1
    have hx := w797615 hδ x
    have w522544 := hδ.ne'
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((w395142 hδ).intervalIntegrable _ _), neg_div, Real.arctan_neg]
  ring

private theorem w607330 {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun δ : ℝ => 2 * Real.arctan (r / δ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds Real.pi) := by
  have h1 : Filter.Tendsto (fun δ : ℝ => r / δ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simp_rw [div_eq_mul_inv]
    exact Filter.Tendsto.const_mul_atTop hr tendsto_inv_nhdsGT_zero
  have h2 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1).const_mul 2
  have h3 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  rw [h3] at h2
  exact h2

private theorem w808308 {h : ℝ → ℝ} (hh : Continuous h) {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun δ : ℝ => ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * (h s - h 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc : Continuous fun x => h x - h 0 := hh.sub continuous_const
  rw [Metric.tendsto_nhds]
  intro ε hε
  have w316566 : 0 < ε / (2 * Real.pi) := div_pos hε (by positivity)
  obtain ⟨η, hη, w749976⟩ := Metric.continuousAt_iff.mp hh.continuousAt (ε / (2 * Real.pi)) w316566
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn hc.continuousOn
  have w527486 := pow_pos hη 2
  have htail : Filter.Tendsto (fun δ : ℝ => 2 * r * max D 0 * δ / η ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Filter.Tendsto (fun δ : ℝ => 2 * r * max D 0 * δ / η ^ 2) (nhds 0)
        (nhds (2 * r * max D 0 * 0 / η ^ 2)) :=
      ((continuous_const.mul continuous_id).div_const _).tendsto 0
    rw [mul_zero, zero_div] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  filter_upwards [self_mem_nhdsWithin, htail.eventually (gt_mem_nhds (half_pos hε))] with δ hδ ht
  have w472162 : 0 < δ := hδ
  have hk := w395142 w472162
  have hbound : ∀ s ∈ Set.Icc (-r) r, ‖δ / (δ ^ 2 + s ^ 2) * (h s - h 0)‖ ≤
      ε / (2 * Real.pi) * (δ / (δ ^ 2 + s ^ 2)) + max D 0 * δ / η ^ 2 := by
    intro s hs
    have w541066 : 0 < δ / (δ ^ 2 + s ^ 2) := div_pos w472162 (w797615 w472162 s)
    have hT : 0 ≤ max D 0 * δ / η ^ 2 :=
      div_nonneg (mul_nonneg (le_max_right D 0) w472162.le) w527486.le
    have h5 : 0 ≤ ε / (2 * Real.pi) * (δ / (δ ^ 2 + s ^ 2)) := mul_nonneg w316566.le w541066.le
    rw [norm_mul, Real.norm_of_nonneg w541066.le]
    by_cases hs' : |s| < η
    · have h1 : ‖h s - h 0‖ ≤ ε / (2 * Real.pi) := by
        have w911673 := w749976 (show dist s 0 < η by rwa [Real.dist_0_eq_abs])
        rw [dist_eq_norm] at w911673
        exact w911673.le
      nlinarith [mul_le_mul_of_nonneg_left h1 w541066.le]
    · push_neg at hs'
      have hK : δ / (δ ^ 2 + s ^ 2) ≤ δ / η ^ 2 := by
        apply div_le_div_of_nonneg_left w472162.le w527486
        have h7 : η ^ 2 ≤ s ^ 2 := by
          rw [← sq_abs s]
          exact pow_le_pow_left₀ hη.le hs' 2
        have w376869 := pow_pos w472162 2
        linarith
      have h2 : ‖h s - h 0‖ ≤ max D 0 := (hD s hs).trans (le_max_left D 0)
      have h3 : δ / (δ ^ 2 + s ^ 2) * ‖h s - h 0‖ ≤ δ / η ^ 2 * max D 0 :=
        mul_le_mul hK h2 (norm_nonneg _) (div_nonneg w472162.le w527486.le)
      have h4 : δ / η ^ 2 * max D 0 = max D 0 * δ / η ^ 2 := by ring
      linarith
  have hg : IntervalIntegrable
      (fun s => ε / (2 * Real.pi) * (δ / (δ ^ 2 + s ^ 2)) + max D 0 * δ / η ^ 2) volume (-r) r :=
    ((continuous_const.mul hk).add continuous_const).intervalIntegrable _ _
  have hle := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -r ≤ r)
    (Filter.Eventually.of_forall fun s hs => hbound s (Set.Ioc_subset_Icc_self hs)) hg
  beta_reduce at hle
  have w578897 : Continuous fun s : ℝ => ε / (2 * Real.pi) * (δ / (δ ^ 2 + s ^ 2)) :=
    continuous_const.mul hk
  have w053627 : Continuous fun _ : ℝ => max D 0 * δ / η ^ 2 := continuous_const
  rw [intervalIntegral.integral_add (w578897.intervalIntegrable _ _)
    (w053627.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    w637831 w472162 r, intervalIntegral.integral_const, smul_eq_mul] at hle
  have ha : ε / (2 * Real.pi) * (2 * Real.arctan (r / δ)) ≤ ε / 2 := by
    have h1 := Real.arctan_lt_pi_div_two (r / δ)
    have h2 : ε / (2 * Real.pi) * (2 * Real.arctan (r / δ)) ≤ ε / (2 * Real.pi) * Real.pi :=
      mul_le_mul_of_nonneg_left (by linarith) w316566.le
    have h3 : ε / (2 * Real.pi) * Real.pi = ε / 2 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ Real.pi_ne_zero]
    linarith
  have hb : (r - -r) * (max D 0 * δ / η ^ 2) = 2 * r * max D 0 * δ / η ^ 2 := by ring
  rw [dist_zero_right]
  linarith

theorem w181822 {h : ℝ → ℝ} (hh : Continuous h) {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun δ : ℝ => ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * h s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi * h 0)) := by
  have hc : Continuous fun x => h x - h 0 := hh.sub continuous_const
  have hsplit : ∀ δ : ℝ, 0 < δ → ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * h s =
      h 0 * (2 * Real.arctan (r / δ)) + ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * (h s - h 0) := by
    intro δ hδ
    have hk := w395142 hδ
    have w532320 : Continuous fun s : ℝ => h 0 * (δ / (δ ^ 2 + s ^ 2)) := continuous_const.mul hk
    have w809222 : Continuous fun s : ℝ => δ / (δ ^ 2 + s ^ 2) * (h s - h 0) := hk.mul hc
    rw [← w637831 hδ r, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (w532320.intervalIntegrable _ _) (w809222.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    ring
  have w137697 := ((w607330 hr).const_mul (h 0)).add (w808308 hh hr)
  rw [show h 0 * Real.pi + 0 = Real.pi * h 0 by ring] at w137697
  refine w137697.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (hsplit δ hδ).symm

end w920300.w983485
