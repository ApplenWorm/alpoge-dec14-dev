module
public import P.M62182

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

theorem w845010 {φ g : ℍ → ℂ}
    (hφ : ∀ τ : ℍ, HasDerivAt (fun z : ℂ => φ (ofComplex z)) (g τ) τ) : Continuous φ := by
  refine continuous_iff_continuousAt.2 fun τ ↦ ?_
  have h : ContinuousAt ((fun z : ℂ ↦ φ (ofComplex z)) ∘ ((↑) : ℍ → ℂ)) τ :=
    ContinuousAt.comp (x := τ) (hφ τ).continuousAt continuous_coe.continuousAt
  simpa [Function.comp_def, ofComplex_apply] using h

theorem w344156 {φ g : ℍ → ℂ}
    (hφ : ∀ τ : ℍ, HasDerivAt (fun z : ℂ => φ (ofComplex z)) (g τ) τ) {τ₀ : ℍ} (h₀ : g τ₀ ≠ 0) :
    ∃ U ∈ 𝓝 τ₀, Set.InjOn φ U := by
  set F : ℂ → ℂ := fun z ↦ φ (ofComplex z) with hF
  have hdiff : DifferentiableOn ℂ F upperHalfPlaneSet := fun z hz ↦
    (hφ ⟨z, hz⟩).differentiableAt.differentiableWithinAt
  have han : AnalyticAt ℂ F (τ₀ : ℂ) :=
    hdiff.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds τ₀.im_pos)
  have hstrict : HasStrictDerivAt F (g τ₀) τ₀ := by
    have h := han.hasStrictDerivAt
    rwa [(hφ τ₀).deriv] at h
  have hF' := hstrict.hasStrictFDerivAt_equiv h₀
  refine ⟨((↑) : ℍ → ℂ) ⁻¹' (hF'.toOpenPartialHomeomorph F).source,
    continuous_coe.continuousAt.preimage_mem_nhds
      ((hF'.toOpenPartialHomeomorph F).open_source.mem_nhds hF'.mem_toOpenPartialHomeomorph_source),
    fun a ha b hb hab ↦ UpperHalfPlane.ext ?_⟩
  refine (hF'.toOpenPartialHomeomorph F).injOn ha hb ?_
  simpa [HasStrictFDerivAt.toOpenPartialHomeomorph_coe, hF, ofComplex_apply] using hab

end w387988
