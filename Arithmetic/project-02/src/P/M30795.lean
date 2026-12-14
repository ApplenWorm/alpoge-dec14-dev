import Mathlib

open Filter Topology

namespace w439130.w705092.v262492.w438592.w107924.w248325

theorem w936558 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ} (hm : 0 < m)
    {O : Set E} {h G : E → ℂ} (hO : IsOpen O) (hh : ContinuousOn h O) (hG : DifferentiableOn ℂ G O)
    (w462571 : ∀ ξ ∈ O, h ξ ^ m = G ξ) (w713276 : ∀ ξ ∈ O, G ξ ≠ 0) : DifferentiableOn ℂ h O := by
  intro ξ hξ
  have w618577 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hw₀ : h ξ ≠ 0 := by
    intro h0
    apply w713276 ξ hξ
    rw [← w462571 ξ hξ, h0, zero_pow hm.ne']
  have hd : HasStrictDerivAt (fun w : ℂ => w ^ m) ((m : ℂ) * h ξ ^ (m - 1)) (h ξ) := hasStrictDerivAt_pow m (h ξ)
  have w579870 : (m : ℂ) * h ξ ^ (m - 1) ≠ 0 := mul_ne_zero w618577 (pow_ne_zero _ hw₀)
  have hleft := hd.eventually_left_inverse w579870
  have hcont : ContinuousAt h ξ := hh.continuousAt (hO.mem_nhds hξ)
  have w000881 : ∀ᶠ ζ in 𝓝 ξ, h ζ = (hd.localInverse _ _ _ w579870 ∘ G) ζ := by
    filter_upwards [hcont.eventually hleft, hO.mem_nhds hξ] with ζ h1 h2
    rw [Function.comp_apply, ← w462571 ζ h2]
    exact h1.symm
  have hgd : DifferentiableAt ℂ (hd.localInverse _ _ _ w579870) (G ξ) := by
    have := (hd.to_localInverse w579870).hasDerivAt.differentiableAt
    rwa [w462571 ξ hξ] at this
  have w779249 : DifferentiableAt ℂ G ξ := (hG ξ hξ).differentiableAt (hO.mem_nhds hξ)
  exact ((hgd.comp ξ w779249).congr_of_eventuallyEq w000881).differentiableWithinAt

end w439130.w705092.v262492.w438592.w107924.w248325
