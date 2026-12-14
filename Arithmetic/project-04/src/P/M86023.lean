import P.M18942
import P.M03102
import P.M42318

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w187047

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X (n + 1)} {a : v506607 (n + 1)}

theorem w189779 (w846178 : w698173) (hU : U.w169128) : ∀ᵐ a : v506607 (n + 1), (U.slice a).Δ ≠ 0 := by
  obtain ⟨ξ, hξ⟩ := w060488 hU.1
  have hd : Differentiable ℂ fun a : v506607 (n + 1) => MvPolynomial.eval (v076777 a (Fin.tail ξ)) U.Δ :=
    (w247572 U.Δ).comp (w327566 _)
  have h0 := (w846178 (n + 1) univ _ isOpen_univ isPreconnected_univ hd.differentiableOn
    ⟨Pi.single 0 (ξ 0), mem_univ _, by rwa [w612031]⟩).2.1
  refine measure_mono_null (fun a ha => ?_) h0
  have ha' : (U.slice a).Δ = 0 := not_not.1 ha
  refine ⟨mem_univ _, ?_⟩
  rw [← w328206, ha', map_zero]

theorem w119896 (sh : w742713) (hU : U.w169128) (ha : (U.slice a).Δ ≠ 0) : (U.slice a).w169128 := by
  obtain ⟨hp, -, -, hloc, -⟩ := sh _ X U hU
  have hsub : (U.slice a).Ω ⊆ U.Ω := fun x hx => hx.1
  have hg : Continuous (v076777 a) := (w052072 a).continuous
  refine w498878 ha (fun x hx => ?_) ?_ fun z hz => ?_
  · rw [w328206, ((w475707 U a x).1 hx).2]
    exact hU.2.1 x hx.1
  · exact continuousOn_pi.2 fun i => (continuousOn_pi.1 hp i.succ).mono hsub
  · rw [w328206] at hz
    obtain ⟨r, hr, σ, -, hσ, hb⟩ := w653116 sh hU hz
    refine ⟨Fin U.v957260, inferInstance, v076777 a ⁻¹' ball (v076777 a z) r, fun i => σ i ∘ v076777 a,
      isOpen_ball.preimage hg, mem_ball_self hr, fun i => w435333 U a (hσ i), fun i ζ hζ => ?_,
      fun ζ hζ => ?_⟩
    · filter_upwards [nhdsWithin_mono _ hsub (hloc _ _ (hσ i) _ hζ), self_mem_nhdsWithin] with x hx hx'
      rw [Function.comp_apply, ((w475707 U a x).1 hx').2, hx]
    · rw [w104286]
      exact hb _ hζ

theorem w107992 (sh : w742713) (hU : U.w169128) (ha : (U.slice a).Δ ≠ 0) : (U.slice a).v957260 = U.v957260 := by
  obtain ⟨z, hz⟩ := w060488 ha
  rw [← (sh _ X _ (w119896 sh hU ha)).2.1 z hz, w104286]
  exact (sh _ X U hU).2.1 _ (by rwa [w328206] at hz)

end w187047

end w439130.w705092.v776857
