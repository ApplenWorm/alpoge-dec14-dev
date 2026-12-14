import P.M09940
import P.M84215

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w673113

private theorem w407638 {X : Type} {N : ℕ → Set X} (F : X → ℝ≥0∞) {x : X} (hx : x ∈ ⋃ k, N k) :
    ∑' k, (disjointed N k).indicator F x = F x := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (iUnion_disjointed (f := N) ▸ hx)
  rw [tsum_eq_single k fun j hj => indicator_of_notMem
    (fun h => Set.disjoint_left.1 (disjoint_disjointed N hj) h hk) F, indicator_of_mem hk]

end w673113

open w673113 in
theorem w669875 : w728261 := by
  intro sh w845128 _ n X _ U V J hU h g hg
  borelize X
  obtain ⟨N, w194282, w291209, hN⟩ := w575774 sh w845128 hU.1 h
  have hA : ∀ k, MeasurableSet (disjointed N k) := MeasurableSet.disjointed fun k => (w194282 k).measurableSet
  have hVU : V.Ω ⊆ U.Ω := w376503 h
  have w030833 : ∀ k, disjointed N k ∩ U.Ω ⊆ V.Ω := fun k => by
    obtain ⟨O, σ, -, hV, -, hs⟩ := hN k
    exact ((inter_subset_inter_left _ (disjointed_subset N k)).trans hs).trans hV.image_subset
  have w513829 : ContinuousOn J V.Ω := (sh n X V h.1).2.2.2.2.2.1 J h.2.2.2.2.1.1
  have hF : ContinuousOn (fun x => ‖J x‖ₑ ^ 2 * g x) V.Ω :=
    ((ENNReal.continuous_pow 2).comp_continuousOn w513829.enorm).ennreal_mul hg
      (fun x hx => Or.inl (pow_ne_zero 2 (enorm_ne_zero.2 (h.2.2.2.2.2.1 x hx))))
      fun x _ => Or.inr (ENNReal.pow_ne_top enorm_ne_top)
  have w189907 : ∀ k, V.v296260 ((disjointed N k).indicator g) =
      U.v296260 ((disjointed N k).indicator fun x => ‖J x‖ₑ ^ 2 * g x) := fun k => by
    obtain ⟨O, σ, hσ, hV, hi, hs⟩ := hN k
    have key := w761090 h hσ hV hi (G := (disjointed N k ∩ U.Ω).indicator g) fun x hx =>
      indicator_of_notMem (fun hx' => hx (hs ⟨disjointed_subset N k hx'.1, hx'.2⟩)) g
    refine (w922756 fun x hx => ?_).trans (key.trans (w922756 fun x hx => ?_))
    · by_cases hk : x ∈ disjointed N k <;> simp [hk, hVU hx]
    · by_cases hk : x ∈ disjointed N k <;> simp [hk, hx]
  calc V.v296260 g = V.v296260 fun x => ∑' k, (disjointed N k).indicator g x :=
        w922756 fun x hx => (w407638 g (w291209 hx)).symm
    _ = ∑' k, V.v296260 ((disjointed N k).indicator g) :=
        w039963 w845128 h.1 fun k => w913773 (hA k) (hg.mono inter_subset_right)
    _ = U.v296260 fun x => ∑' k, (disjointed N k).indicator (fun x => ‖J x‖ₑ ^ 2 * g x) x := by
        rw [tsum_congr w189907,
          w039963 w845128 hU.1 fun k => w913773 (hA k) (hF.mono (w030833 k))]
    _ = _ := w899902 (w550263 sh hU h) fun x hx =>
        w407638 _ (w291209 (by_contra fun hV => hx.2 ⟨hx.1, hV⟩))

end w439130.w705092.v776857
