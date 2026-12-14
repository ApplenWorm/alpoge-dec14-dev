import P.M18942
import P.M07553

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

theorem w016488 : w348619 := by
  intro w292208 sh n μ X _ U A ξ hU hξ hA
  obtain ⟨r, hr, σ, -, hσ, hbij⟩ := w653116 sh hU hξ
  obtain ⟨l, hl⟩ := w503146.w008413 n μ ξ
  refine ⟨LinearMap.pi fun k => LinearMap.proj (finProdFinEquiv.symm k).2 ∘ₗ l ∘ₗ
    LinearMap.funLeft ℂ ℂ (σ (finProdFinEquiv.symm k).1) ∘ₗ A.subtype, fun f hf => ?_⟩
  have h (i : Fin U.v957260) : ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ξ, ‖f.1 (σ i ζ)‖ ≤ C * ‖ζ - ξ‖ ^ μ := by
    refine hl (f.1 ∘ σ i) (((w292208.w357069 n _ isOpen_ball).1 _ (hA f.1 f.2 _ _ (hσ i))).1 ξ (mem_ball_self hr))
      (funext fun j => ?_)
    have := congrFun hf (finProdFinEquiv (i, j))
    rw [LinearMap.pi_apply, Equiv.symm_apply_apply] at this
    exact this
  choose C hC using h
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  refine ⟨B, ?_⟩
  filter_upwards [eventually_all.2 hC, ball_mem_nhds ξ hr] with ζ hζ hb x hx
  obtain ⟨i, -, rfl⟩ := (hbij ζ hb).surjOn hx
  exact (hζ i).trans (mul_le_mul_of_nonneg_right (hB ⟨i, rfl⟩) (by positivity))

end w439130.w705092.v776857
