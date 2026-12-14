module

public import Mathlib

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace w357961

private def v036057 (s b : ℝ) : ℝ := (if b ≤ s then 1 else 0) - if b < 0 then 1 else 0

private theorem w705388 (s : ℝ) : v036057 s = fun b => (Icc 0 s).indicator 1 b - (Ioo s 0).indicator 1 b := by
  funext b
  simp only [v036057, indicator, mem_Icc, mem_Ioo, Pi.one_apply]
  by_cases h₁ : b ≤ s <;> by_cases h₂ : b < 0 <;> simp [h₁, h₂, not_le.1, not_lt.1, not_lt.2, not_le.2]

private theorem w416500 (s b : ℝ) : |v036057 s b| = (Icc 0 s).indicator 1 b + (Ioo s 0).indicator 1 b := by
  simp only [v036057, indicator, mem_Icc, mem_Ioo, Pi.one_apply]
  by_cases h₁ : b ≤ s <;> by_cases h₂ : b < 0 <;> simp [h₁, h₂, not_le.1, not_lt.1, not_lt.2, not_le.2]

private theorem w724068 (a b : ℝ) : Integrable ((Icc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

private theorem w855345 (a b : ℝ) : Integrable ((Ioo a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo

private theorem w314542 (s : ℝ) : ∫ b, v036057 s b = s := by
  rw [w705388, integral_sub (w724068 _ _) (w855345 _ _), integral_indicator_one measurableSet_Icc,
    integral_indicator_one measurableSet_Ioo, Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem w738952 (s : ℝ) : ∫ b, |v036057 s b| = |s| := by
  simp only [w416500]
  rw [integral_add (w724068 _ _) (w855345 _ _), integral_indicator_one measurableSet_Icc,
    integral_indicator_one measurableSet_Ioo, Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem w350915 (hX : Measurable X) (int : Integrable X μ) :
    Integrable (fun q : Ω × ℝ => v036057 (X q.1) q.2) (μ.prod volume) := by
  have w766448 : Measurable fun q : Ω × ℝ => v036057 (X q.1) q.2 := by
    refine Measurable.sub ?_ ?_
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff w766448.aestronglyMeasurable).2 ⟨.of_forall fun ω => ?_, ?_⟩
  · simp only [w705388]
    exact (w724068 _ _).sub (w855345 _ _)
  · simpa only [Real.norm_eq_abs, w738952] using int.abs

private theorem w796080 (hX : Measurable X) (b : ℝ) :
    μ.real {ω | b ≤ X ω} - (if b < 0 then 1 else 0) = ∫ ω, v036057 (X ω) b ∂μ := by
  have hm : MeasurableSet {ω | b ≤ X ω} := measurableSet_le measurable_const hX
  have e : (fun ω => if b ≤ X ω then (1 : ℝ) else 0) = {ω | b ≤ X ω}.indicator 1 := by
    funext ω
    simp [indicator]
  simp only [v036057]
  rw [integral_sub (e ▸ (integrable_const 1).indicator hm) (integrable_const _), e, integral_indicator_one hm,
    integral_const, probReal_univ, one_smul]

theorem w095578 (hX : Measurable X) (int : Integrable X μ) :
    Integrable fun b => μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0 := by
  simp only [w796080 hX]
  exact (w350915 hX int).integral_prod_right

theorem w785086 (hX : Measurable X) (int : Integrable X μ) :
    ∫ b, (μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0) = ∫ ω, X ω ∂μ := by
  simp only [w796080 hX]
  rw [← integral_integral_swap (w350915 hX int)]
  simp only [w314542]

end w357961
