module

public import Mathlib

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace w357961

private def v036057 (s b : ℝ) : ℝ := (if b ≤ s then 1 else 0) - if b < 0 then 1 else 0

private theorem w705388 (s : ℝ) :
    v036057 s = fun b => (Icc 0 s).indicator 1 b - (Ioo s 0).indicator 1 b := by
  funext b; simp only [v036057, indicator_apply, mem_Icc, mem_Ioo, Pi.one_apply]; grind
private theorem w416500 (s b : ℝ) :
    |v036057 s b| = (Icc 0 s).indicator 1 b + (Ioo s 0).indicator 1 b := by
  simp only [v036057, indicator_apply, mem_Icc, mem_Ioo, Pi.one_apply]; split_ifs <;> norm_num <;> grind
private theorem w724068 (a b : ℝ) : Integrable ((Icc a b).indicator (1 : ℝ → ℝ)) := by
  exact continuous_one.integrableOn_Icc.integrable_indicator measurableSet_Icc
private theorem w855345 (a b : ℝ) : Integrable ((Ioo a b).indicator (1 : ℝ → ℝ)) := by
  exact (continuous_one.integrableOn_Icc.mono_set Ioo_subset_Icc_self).integrable_indicator
    measurableSet_Ioo
private theorem w314542 (s : ℝ) : ∫ b, v036057 s b = s := by
  rw [w705388, integral_sub (w724068 0 s) (w855345 s 0),
    integral_indicator_one measurableSet_Icc, integral_indicator_one measurableSet_Ioo,
    Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub, max_zero_sub_eq_self]
private theorem w738952 (s : ℝ) : ∫ b, |v036057 s b| = |s| := by
  simp only [w416500]
  rw [integral_add (w724068 0 s) (w855345 s 0),
    integral_indicator_one measurableSet_Icc, integral_indicator_one measurableSet_Ioo,
    Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem w350915 (hX : Measurable X) (int : Integrable X μ) :
    Integrable (fun q : Ω × ℝ => v036057 (X q.1) q.2) (μ.prod volume) := by
  have hm : Measurable fun q : Ω × ℝ => v036057 (X q.1) q.2 :=
    (Measurable.ite (measurableSet_le measurable_snd (hX.comp measurable_fst)) measurable_const
      measurable_const).sub
      (Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const
        measurable_const)
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨.of_forall fun ω => ?_, ?_⟩
  · show Integrable (v036057 (X ω)); rw [w705388]; exact (w724068 _ _).sub (w855345 _ _)
  · simpa only [Real.norm_eq_abs, w738952] using int.abs
private theorem w796080 (hX : Measurable X) (b : ℝ) :
    μ.real {ω | b ≤ X ω} - (if b < 0 then 1 else 0) = ∫ ω, v036057 (X ω) b ∂μ := by
  have hm : MeasurableSet {ω | b ≤ X ω} := measurableSet_le measurable_const hX
  have h1 : Integrable (fun ω => if b ≤ X ω then (1 : ℝ) else 0) μ :=
    ((integrable_const (1 : ℝ)).indicator hm).congr (.of_forall fun ω => by simp [indicator_apply])
  simp only [v036057, integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul,
    ← integral_indicator_one hm]
  simp [indicator_apply]
theorem w095578 (hX : Measurable X) (int : Integrable X μ) :
    Integrable fun b => μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0 := by
  simpa only [w796080 hX] using (w350915 hX int).integral_prod_right
theorem w785086 (hX : Measurable X) (int : Integrable X μ) :
    ∫ b, (μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0) = ∫ ω, X ω ∂μ := by
  simp only [w796080 hX]
  rw [← integral_integral_swap (f := fun ω b => v036057 (X ω) b) (w350915 hX int)]
  simp only [w314542]
end w357961
