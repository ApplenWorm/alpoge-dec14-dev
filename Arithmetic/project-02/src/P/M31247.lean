import P.M86068

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w995386
open w772194 (v506607 w142498)

theorem w861648 (hk : w772194.w316825) {n : ℕ} {S : Set (v506607 n)} {f : v506607 n → ℂ}
    (hS : IsOpen S) (hf : DifferentiableOn ℂ f S) {ξ v : v506607 n} {ρ : ℝ}
    (h : ∀ z ∈ closedBall ξ ρ, ∀ t ∈ sphere (0 : ℂ) 1, z + t • v ∈ S) :
    DifferentiableOn ℂ (fun z => Real.circleAverage (fun t : ℂ => f (z + t • v)) 0 1) (ball ξ ρ) := by
  intro z hz
  have hc : ContinuousOn (fderiv ℂ f) S := (((hk n S hS).1 f hf).1.fderiv).continuousOn
  have hK : IsCompact ((fun p : v506607 n × ℂ => p.1 + p.2 • v) '' closedBall ξ ρ ×ˢ sphere (0 : ℂ) 1) :=
    ((isCompact_closedBall ξ ρ).prod (isCompact_sphere 0 1)).image (by fun_prop)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono (by
    rintro _ ⟨p, hp, rfl⟩
    exact h _ hp.1 _ hp.2))
  have hm : ∀ θ : ℝ, circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 := fun θ => circleMap_mem_sphere 0 zero_le_one θ
  have hs : ∀ x ∈ ball ξ ρ, ∀ θ : ℝ, x + circleMap 0 1 θ • v ∈ S := fun x hx θ =>
    h x (ball_subset_closedBall hx) _ (hm θ)
  have hl : ∀ x : v506607 n, Continuous fun θ : ℝ => x + circleMap 0 1 θ • v := fun x => by fun_prop
  have hF : ∀ x ∈ ball ξ ρ, Continuous fun θ : ℝ => f (x + circleMap 0 1 θ • v) := fun x hx =>
    hf.continuousOn.comp_continuous (hl x) (hs x hx)
  have hb := isOpen_ball.mem_nhds hz
  have key := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (μ := volume) (a := 0)
    (b := 2 * Real.pi) (bound := fun _ => B) (F := fun x θ => f (x + circleMap 0 1 θ • v))
    (F' := fun x θ => fderiv ℂ f (x + circleMap 0 1 θ • v)) hb
    (mem_of_superset hb fun x hx => (hF x hx).aestronglyMeasurable) ((hF z hz).intervalIntegrable _ _)
    (hc.comp_continuous (hl z) (hs z hz)).aestronglyMeasurable
    (ae_of_all _ fun θ _ x hx => hB _ ⟨(x, circleMap 0 1 θ), ⟨ball_subset_closedBall hx, hm θ⟩, rfl⟩)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ x hx => (hasFDerivAt_comp_add_right _).2
      (hf.differentiableAt (hS.mem_nhds (hs x hx θ))).hasFDerivAt)
  exact (key.differentiableAt.const_smul (2 * Real.pi)⁻¹).differentiableWithinAt

end w439130.w705092.v776857.w995386
