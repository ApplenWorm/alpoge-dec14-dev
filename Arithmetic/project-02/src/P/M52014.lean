import P.M24923

noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped ENNReal

namespace w439130.w705092.w303889

private theorem w211426 {G : ℂ → ℝ≥0∞} {c : ℝ} {S : Set ℝ} (hc : 0 < c) (hS : MeasurableSet S)
    (hpos : S ⊆ Ioi 0) (hint : ¬ IntegrableOn (fun y : ℝ => y⁻¹) S)
    (h : ∀ T : ℂ, ‖T‖ ∈ S → ENNReal.ofReal (c / ‖T‖ ^ 2) ≤ G T) : ∫⁻ T, G T = ⊤ := by
  by_contra hG
  have hf : Measurable (S.indicator fun y : ℝ => c / y ^ 2) := Measurable.indicator (by fun_prop) hS
  have h1 : Integrable (fun T : ℂ => S.indicator (fun y : ℝ => c / y ^ 2) ‖T‖) := by
    refine ⟨(hf.comp measurable_norm).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun T => ?_) (lt_top_iff_ne_top.2 hG)
    by_cases hT : ‖T‖ ∈ S
    · simp only [indicator_of_mem hT]
      rw [Real.enorm_eq_ofReal (by positivity)]
      exact h T hT
    · simp [indicator_of_notMem hT]
  have h2 := ((integrable_fun_norm_addHaar (volume : Measure ℂ)).1 h1).mono_set hpos
  refine hint ((h2.const_mul c⁻¹).congr ?_)
  filter_upwards [ae_restrict_mem hS] with y hy
  have hy0 : y ≠ 0 := (hpos hy).ne'
  simp only [indicator_of_mem hy, Complex.finrank_real_complex, smul_eq_mul, Nat.add_one_sub_one, pow_one]
  field_simp

theorem w777152 {G : ℂ → ℝ≥0∞} {β : ℂ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ T in 𝓝[≠] β, ENNReal.ofReal (c / ‖T - β‖ ^ 2) ≤ G T) : ∫⁻ T, G T = ⊤ := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.1 h
  rw [← lintegral_add_right_eq_self G β]
  refine w211426 (S := Ioo 0 r) hc measurableSet_Ioo Ioo_subset_Ioi_self (fun hi => ?_)
    fun T hT => ?_
  · have := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) hr).1 (by simpa only [Real.rpow_neg_one] using hi)
    exact lt_irrefl _ this
  · have := hb (a := T + β) ⟨by simpa using hT.2, by simpa using hT.1⟩
    simpa using this

theorem w139919 {G : ℂ → ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ T in cobounded ℂ, ENNReal.ofReal (c / ‖T‖ ^ 2) ≤ G T) : ∫⁻ T, G T = ⊤ := by
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 h
  refine w211426 (S := Ioi (max R 0)) hc measurableSet_Ioi (Ioi_subset_Ioi (le_max_right _ _))
    not_integrableOn_Ioi_inv fun T hT => hR ?_
  simpa using (le_max_left _ _).trans_lt hT

end w439130.w705092.w303889
