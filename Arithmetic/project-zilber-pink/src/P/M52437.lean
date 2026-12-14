module

public import P.M64137

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
namespace w357961

theorem w358454 (d ϑ : ℝ) : 0 ≤ w480239 d ϑ :=
  integral_nonneg fun _ => le_max_right _ _

theorem w303187 (d ϑ : ℝ) :
    w480239 d ϑ ≤ (∫ z, Real.exp (d * z) ∂gaussianReal 0 1) * Real.exp (-ϑ) := by
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => le_max_right _ _)
    ((integrable_exp_mul_gaussianReal d).mul_const _) (Eventually.of_forall fun z => ?_)
  show max (d * z - ϑ) 0 ≤ Real.exp (d * z) * Real.exp (-ϑ)
  rw [← Real.exp_add, ← sub_eq_add_neg]
  exact max_le ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    (Real.exp_pos _).le

theorem w427835 (d : ℝ) : Tendsto (w480239 d) atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul
    (∫ z, Real.exp (d * z) ∂gaussianReal 0 1)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (w358454 d) (w303187 d)

theorem w515077 {g : ℝ → ℝ} (anti : Antitone g) (h₀ : ∀ r, 0 ≤ g r) {d : ℝ}
    (h : ∀ r, g r ≤ w480239 d r) : IntegrableOn g (Set.Ioi 0) := by
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul
    (∫ z, Real.exp (d * z) ∂gaussianReal 0 1)) anti.measurable.aestronglyMeasurable
    (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (h₀ r)]
  exact (h r).trans (w303187 d r)

end w357961
