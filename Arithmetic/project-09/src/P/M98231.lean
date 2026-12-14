import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w439130.w772194.w438592.w465949.w284420

theorem w547083 (g : ℂ → ℂ → ℝ) (s : ℝ)
    (hg : ContinuousOn (fun p : ℂ × ℂ => g p.1 p.2) (sphere 0 |s| ×ˢ sphere 0 1)) :
    CircleIntegrable (fun z => Real.circleAverage (fun t => g t z) 0 s) 0 1 := by
  have hc : Continuous (fun p : ℝ × ℝ => (circleMap 0 s p.2, circleMap 0 1 p.1)) := by
    fun_prop
  have hG : Continuous (fun p : ℝ × ℝ => g (circleMap 0 s p.2) (circleMap 0 1 p.1)) :=
    hg.comp_continuous hc fun p => ⟨circleMap_mem_sphere' 0 s p.2, by simp⟩
  have w660186 : Continuous fun φ : ℝ => ∫ θ in (0 : ℝ)..2 * Real.pi,
      g (circleMap 0 s θ) (circleMap 0 1 φ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun φ θ => g (circleMap 0 s θ) (circleMap 0 1 φ)) hG _ _
  rw [circleIntegrable_def]
  simp only [Real.circleAverage_def]
  exact (w660186.const_smul ((2 * Real.pi)⁻¹ : ℝ)).intervalIntegrable _ _

end w439130.w772194.w438592.w465949.w284420
