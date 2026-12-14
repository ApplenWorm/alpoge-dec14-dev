module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912.w575358

def v036057 (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem w705388 (s : ℝ) : v036057 s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  simp only [v036057, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem w416500 (s a : ℝ) : |v036057 s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [v036057, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem w146848 (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem w743129 (a b : ℝ) : ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

theorem w350915 (s : ℝ) : Integrable (v036057 s) := by
  rw [w705388]; exact (w146848 _ _).sub (w146848 _ _)

theorem w314542 (s : ℝ) : ∫ a, v036057 s a = s := by
  rw [w705388, integral_sub (w146848 _ _) (w146848 _ _), w743129, w743129, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem w738952 (s : ℝ) : ∫ a, |v036057 s a| = |s| := by
  simp only [w416500]
  rw [integral_add (w146848 _ _) (w146848 _ _), w743129, w743129, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

section Weighted
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {f g : Ω → ℝ}

omit [SFinite μ] in
private theorem w211369 (hf : Measurable f) (hg : Measurable g) (int : Integrable (fun ω => g ω * f ω) μ) :
    Integrable (fun q : Ω × ℝ => g q.1 * v036057 (f q.1) q.2) (μ.prod volume) := by
  have w766448 : Measurable fun q : Ω × ℝ => g q.1 * v036057 (f q.1) q.2 := by
    refine Measurable.mul (by fun_prop) (Measurable.sub ?_ ?_)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff w766448.aestronglyMeasurable).2
    ⟨.of_forall fun ω => (w350915 (f ω)).const_mul (g ω), ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_const_mul, w738952]
  simpa only [abs_mul] using int.abs

omit [SFinite μ] in
private theorem w371685 (hf : Measurable f) (hg : Integrable g μ) (a : ℝ) :
    (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - (if a ≤ 0 then ∫ ω, g ω ∂μ else 0) = ∫ ω, g ω * v036057 (f ω) a ∂μ := by
  have int : Integrable (fun ω => g ω * (if a ≤ f ω then 1 else 0)) μ :=
    (hg.indicator (measurableSet_le (f := fun _ => a) measurable_const hf)).congr
      (.of_forall fun p => by simp [indicator])
  split_ifs with h
  · rw [← integral_sub int hg]
    exact integral_congr_ae (.of_forall fun p => by simp [v036057, h, mul_sub])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [v036057, h])

theorem w527455 (hf : Measurable f) (hg : Measurable g) (hg' : Integrable g μ)
    (int : Integrable (fun ω => g ω * f ω) μ) :
    Integrable fun a => (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0 := by
  simp only [w371685 hf hg']
  exact (w211369 hf hg int).integral_prod_right

theorem w889422 (hf : Measurable f) (hg : Measurable g) (hg' : Integrable g μ)
    (int : Integrable (fun ω => g ω * f ω) μ) :
    ∫ a, ((∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0) = ∫ ω, g ω * f ω ∂μ := by
  simp only [w371685 hf hg']
  rw [← integral_integral_swap (w211369 hf hg int)]
  simp only [integral_const_mul, w314542]
end Weighted

theorem w626992 {u : ℝ → ℝ} {t : ℝ} (int : Integrable fun a => u a - if a ≤ 0 then t else 0) :
    (∫ a in Ioi (0 : ℝ), u a) + ∫ a in Iic (0 : ℝ), (u a - t) = ∫ a, (u a - if a ≤ 0 then t else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

end w357961.w560912.w575358
