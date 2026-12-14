import P.M08963

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal Classical

theorem w941708 : w868326 := by
  intro F M E _ _ _ _ _ _ _ N
  refine ⟨fun S hS h _ => ?_, fun S d ⟨f, hf, hl⟩ => by_contra fun h => ?_⟩
  · have h1 : adjoin N (range (algebraMap M E)) = ⊤ := eq_top_iff.2 fun z _ =>
      (Subfield.closure_le (t := (adjoin N (range (algebraMap M E))).toSubfield)).2 (union_subset (subset_adjoin _ _)
        fun a ha => (adjoin N _).algebraMap_mem ⟨a, hS ha⟩) (show z ∈ adjoin M S from h ▸ mem_top)
    have h2 : Submodule.span N (range (algebraMap M E)) = ⊤ := by
      have h3 := Algebra.adjoin_eq_span N (range (algebraMap M E))
      rw [← adjoin_toSubalgebra_of_isAlgebraic fun x _ => Algebra.IsAlgebraic.isAlgebraic x, h1,
        show Submonoid.closure (range (algebraMap M E)) = _ from (MonoidHom.mrange (algebraMap M E)).closure_eq] at h3
      exact h3.symm
    obtain ⟨b, hb, h4, h5⟩ := exists_linearIndependent N (range (algebraMap M E))
    have := h5.finite
    have := Fintype.ofFinite b
    refine v753664.v868780 _ (fun i => hb i.2) h5 ?_
    rw [← finrank_span_eq_card h5, Subtype.range_coe, h4, h2, finrank_top]
  · have h1 : ∀ e, v753664 F S e → e < d := fun e ⟨g, hg, hi⟩ => not_le.1 fun k => h (v753664.v868780 g hg hi (by simpa))
    obtain ⟨e, g, -, hg, hi, h2⟩ := w964388.w079297 fun e he => (h1 e he).le
    have h3 : Submodule.span N (range f) ≤ Submodule.span N (range (algebraMap M E ∘ g)) := by
      refine Submodule.span_le.2 ((range_subset_iff.2 hf).trans (Submodule.span_le.2 ?_))
      rintro _ ⟨z, hz, rfl⟩
      rw [range_comp]
      exact Submodule.span_le_restrictScalars F N _
        (Submodule.apply_mem_span_image_of_mem_span (IsScalarTower.toAlgHom F M E).toLinearMap (h2 hz))
    have := Module.Finite.span_of_finite N (finite_range (algebraMap M E ∘ g))
    have := (Submodule.finrank_mono h3).trans (finrank_range_le_card _)
    rw [finrank_span_eq_card hl, Fintype.card_fin, Fintype.card_fin] at this
    exact (h1 e ⟨g, hg, hi⟩).not_ge this

end w439130.w034418.v610620
