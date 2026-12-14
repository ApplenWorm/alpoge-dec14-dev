import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w314470

open MeasureTheory

theorem w320488 (R : ℝ) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (Metric.ball (0 : ℂ) R) := by
  refine integrableOn_ball_of_norm_le_rpow (μ := volume)
    (by rw [Complex.finrank_real_complex]; norm_num) (C := 1) (α := 1)
    (by rw [Complex.finrank_real_complex]; norm_num) ?_ ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.rpow_neg_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
  · exact (continuous_norm.measurable.inv).aestronglyMeasurable

theorem w098369 (R : ℝ) (b : Prop) [Decidable b] :
    Integrable ((Metric.ball (0 : ℂ) R).indicator fun z => if b then (1 : ℝ) else ‖z‖⁻¹) := by
  rw [integrable_indicator_iff measurableSet_ball]
  by_cases hb : b
  · simp only [hb, ite_true]
    exact integrableOn_const measure_ball_lt_top.ne
  · simp only [hb, ite_false]
    exact w320488 R

theorem v044035 : w337106 := by
  intro n U C g l hU hC w768911 hg w822889
  classical
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (hg.mono w768911)
  obtain ⟨R, hR⟩ := hC.isBounded.subset_ball (0 : Fin n → ℂ)
  obtain ⟨F, hF⟩ : ∃ F : Fin n → ℂ → ℝ, F = fun i =>
      (Metric.ball (0 : ℂ) R).indicator fun z => if i = l then (1 : ℝ) else ‖z‖⁻¹ := ⟨_, rfl⟩
  have w548380 : ∀ i, Integrable (F i) := fun i => by rw [hF]; exact w098369 R (i = l)
  have w936847 : ∀ i z, 0 ≤ F i z := fun i z => by
    rw [hF]
    exact Set.indicator_nonneg (fun z _ => by split_ifs <;> positivity) z
  have w736063 : Integrable (fun w : Fin n → ℂ => ∏ i, F i (w i)) :=
    Integrable.fintype_prod (μ := fun _ => volume) w548380
  have hG : Integrable (fun w : Fin n → ℂ => max M 0 * ∏ i, F i (w i)) := w736063.const_mul _
  have hcont : Continuous (v926624 l : (Fin n → ℂ) → ℂ) := by
    unfold v926624
    fun_prop
  have hmeas : AEStronglyMeasurable (fun w => g w / v926624 l w) (volume.restrict U) := by
    have h1 := hg.aestronglyMeasurable (μ := volume) hU.measurableSet
    have h2 : Measurable (fun w : Fin n → ℂ => (v926624 l w)⁻¹) := hcont.measurable.inv
    simp only [div_eq_mul_inv]
    exact h1.mul h2.aestronglyMeasurable
  refine Integrable.mono' hG.integrableOn hmeas ?_
  filter_upwards [ae_restrict_mem hU.measurableSet] with w hw
  by_cases w932404 : w ∈ C
  · have hball : ∀ i, w i ∈ Metric.ball (0 : ℂ) R := fun i => by
      have h := hR w932404
      rw [mem_ball_zero_iff] at h ⊢
      exact (norm_le_pi_norm w i).trans_lt h
    have w728137 : ∏ i, F i (w i) = ∏ i ∈ Finset.univ.erase l, ‖w i‖⁻¹ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      rw [hF]
      simp only [Set.indicator_of_mem (hball _), ite_true, one_mul]
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [Finset.ne_of_mem_erase hi, ite_false]
    rw [w728137, norm_div, v926624, norm_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib]
    exact mul_le_mul_of_nonneg_right ((hM w w932404).trans (le_max_left _ _))
      (Finset.prod_nonneg fun i _ => inv_nonneg.2 (norm_nonneg _))
  · rw [w822889 w ⟨hw, w932404⟩, zero_div, norm_zero]
    exact mul_nonneg (le_max_right _ _) (Finset.prod_nonneg fun i _ => w936847 i (w i))

end w314470

theorem w314470 : w337106 := by
  exact w314470.v044035

end w439130.w691679
