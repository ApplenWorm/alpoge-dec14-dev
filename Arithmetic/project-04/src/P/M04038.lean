module
public import P.M68380
public import P.M41116

@[expose] public section

noncomputable section
namespace w439130.w056610.w794688
open w351061 MvPolynomial w439130.V w439130.V.w618655

theorem w475537 (P : Pair) {ι : Type} [Finite ι] (y : ι → P.K)
    (hy : IntermediateField.adjoin ℚ (Set.range y) = ⊤) :
    ∃ S : Fin P.n → ι, IsTranscendenceBasis ℚ (y ∘ S) := by
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) P.K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hy, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, w082701, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range y)
  have : Finite t := ((Set.finite_range y).subset w082701).to_subtype
  let e := (Finite.equivFin t).symm
  have hT : IsTranscendenceBasis ℚ (((↑) : t → P.K) ∘ e) := ht.comp_equiv e
  obtain ⟨b⟩ := w439130.w408040.w597018.w372995 hT
  have hc : Nat.card t = P.n := by
    have := Module.Finite.of_basis P.w107538
    have h := (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis P.w107538)
    rwa [Fintype.card_fin, Fintype.card_fin] at h
  choose S hS using fun j : Fin (Nat.card t) => w082701 (e j).2
  refine ⟨S ∘ finCongr hc.symm, ?_⟩
  have hyS : y ∘ (S ∘ finCongr hc.symm) = (((↑) : t → P.K) ∘ e) ∘ finCongr hc.symm := by
    funext j
    exact hS _
  rw [hyS]
  exact hT.comp_equiv _

end w439130.w056610.w794688
