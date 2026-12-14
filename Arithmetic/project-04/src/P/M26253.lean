import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w439130.w772194.w438592.w465949.w354787

private lemma w753513 (g : ℂ → ℂ → ℝ) (s : ℝ)
    (hg : ContinuousOn (fun p : ℂ × ℂ => g p.1 p.2) (sphere 0 |s| ×ˢ sphere 0 1)) :
    Continuous (fun p : ℝ × ℝ => g (circleMap 0 s p.1) (circleMap 0 1 p.2)) := by
  have hc : Continuous (fun p : ℝ × ℝ => (circleMap 0 s p.1, circleMap 0 1 p.2)) := by
    fun_prop
  exact hg.comp_continuous hc fun p =>
    ⟨circleMap_mem_sphere' 0 s p.1, by simp⟩

theorem w116943 (g : ℂ → ℂ → ℝ) (s : ℝ)
    (hg : ContinuousOn (fun p : ℂ × ℂ => g p.1 p.2) (sphere 0 |s| ×ˢ sphere 0 1)) :
    CircleIntegrable (fun t => Real.circleAverage (g t) 0 1) 0 s ∧
      Real.circleAverage (fun t => Real.circleAverage (g t) 0 1) 0 s =
        Real.circleAverage (fun z => Real.circleAverage (fun t => g t z) 0 s) 0 1 := by
  have hG := w753513 g s hg
  have w660186 : Continuous fun θ : ℝ => ∫ φ in (0 : ℝ)..2 * Real.pi,
      g (circleMap 0 s θ) (circleMap 0 1 φ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ φ => g (circleMap 0 s θ) (circleMap 0 1 φ)) hG _ _
  refine ⟨?_, ?_⟩
  · rw [circleIntegrable_def]
    simp only [Real.circleAverage_def]
    exact (w660186.const_smul ((2 * Real.pi)⁻¹ : ℝ)).intervalIntegrable _ _
  · simp only [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_const_mul]
    congr 1
    congr 1
    apply intervalIntegral_intervalIntegral_swap
    have hK : IsCompact (uIcc (0 : ℝ) (2 * Real.pi) ×ˢ uIcc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_uIcc.prod isCompact_uIcc
    exact (hG.continuousOn.integrableOn_compact hK).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

end w439130.w772194.w438592.w465949.w354787
