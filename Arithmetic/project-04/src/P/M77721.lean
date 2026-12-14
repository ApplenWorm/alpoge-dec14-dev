import P.M18942

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w200227
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n}

private theorem w375057 (hU : U.w169128) (x : U.Ω) :
    ∃ (W : Set U.Ω) (I : Type) (_ : TopologicalSpace I) (_ : DiscreteTopology I) (e : W → v506607 n × I),
      IsOpen W ∧ IsOpenEmbedding e ∧ ∀ y : U.Ω, U.p y = U.p x → y ∈ W := by
  obtain ⟨hI, V, hx, hV, hW, H, -⟩ := hU.2.2.1 (U.p x) (hU.2.1 x x.2)
  exact ⟨_, _, _, hI, _, hW, (hV.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id).comp H.isOpenEmbedding,
    fun y hy => show U.p y ∈ V from hy ▸ hx⟩

theorem v967968 (hU : U.w169128) : T2Space U.Ω := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases h : U.p y = U.p x
  · obtain ⟨W, I, _, _, e, hW, he, hm⟩ := w375057 hU x
    have := he.isEmbedding.t2Space
    exact separated_by_isOpenEmbedding hW.isOpenEmbedding_subtypeVal (x := ⟨x, hm x rfl⟩) (y := ⟨y, hm y h⟩)
      fun e => hxy (congrArg Subtype.val e)
  · exact separated_by_continuous (f := U.Ω.domRestrict U.p)
      (continuous_iff_continuousAt.2 fun z => hU.2.2.1.continuousAt (hU.2.1 z z.2)) (Ne.symm h)

theorem v269802 (sh : w742713) (hU : U.w169128) : SecondCountableTopology U.Ω := by
  obtain ⟨c, r, w652731⟩ := w513128 (w637747 U.Δ)
  obtain ⟨hp, -, hs, hl, -⟩ := sh n X U hU
  choose σ hσ hb using fun k => hs (ball (c k) (r k)) isOpen_ball (convex_ball _ _)
    fun ξ hξ => w652731.subset (mem_iUnion_of_mem k hξ)
  have hq : Continuous fun x : U.Ω => U.p x := hp.domRestrict
  let W : ℕ × Fin U.v957260 → Set U.Ω := fun j => {x | U.p x ∈ ball (c j.1) (r j.1) ∧ σ j.1 j.2 (U.p x) = x}
  have : ∀ j, SecondCountableTopology (W j) := by
    intro j
    have hf : Continuous fun x : W j => (⟨U.p x.1, x.2.1⟩ : ball (c j.1) (r j.1)) :=
      (hq.comp continuous_subtype_val).subtype_mk _
    refine (IsInducing.of_comp hf (hσ j.1 j.2).2.1.domRestrict ?_).secondCountableTopology
    convert IsInducing.subtypeVal.comp (IsInducing.subtypeVal (t := W j)) using 1
    exact funext fun x => x.2.2
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := W) (fun j => ?_) ?_
  · refine isOpen_iff_mem_nhds.2 fun x hx => inter_mem (hq.continuousAt (isOpen_ball.mem_nhds hx.1)) ?_
    have h := hl _ _ (hσ j.1 j.2) _ hx.1
    rwa [hx.2, ← map_nhds_subtype_val] at h
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 (w652731.superset (hU.2.1 x x.2))
    obtain ⟨i, -, hi⟩ := (hb k _ hk).surjOn ⟨x.2, rfl⟩
    exact mem_iUnion_of_mem (k, i) ⟨hk, hi⟩

theorem v430694 (hU : U.w169128) : LocallyCompactSpace U.Ω := by
  refine ⟨fun x s hs => ?_⟩
  obtain ⟨W, I, _, _, e, hW, he, hm⟩ := w375057 hU x
  have := he.locallyCompactSpace
  obtain ⟨K, hK, hKs, hc⟩ := local_compact_nhds (x := (⟨x, hm x rfl⟩ : W))
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hs)
  exact ⟨_, hW.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hK, image_subset_iff.2 hKs,
    hc.image continuous_subtype_val⟩

end w439130.w705092.v776857.w200227
