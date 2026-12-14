import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import P.M87860

namespace w595962.w325710

open Finset Matrix

variable {α β : Type} [Fintype α] [Fintype β]

private theorem w078815 {K : Type} [Field K] {A : Matrix α β K} {r : ℕ} (h : A.rank = r) :
    ∃ i : Fin r → α, LinearIndependent K (A.submatrix i id).row := by
  obtain ⟨κ, a, ha, span, ind⟩ := exists_linearIndependent' K A.row
  have := Fintype.ofInjective a ha
  have card : Fintype.card κ = r := by
    rw [← h, rank_eq_finrank_span_row, ← span, finrank_span_eq_card ind]
  exact ⟨a ∘ (Fintype.equivFinOfCardEq card).symm, ind.comp _ (Equiv.injective _)⟩

theorem w399833 {R S : Type} [CommRing R] [DecidableEq R] [CommRing S] [DecidableEq S]
    {φ : R →+* S}
    (h : Function.Injective φ) (A : α → β → R) :
      w345566 (fun a b => φ (A a b)) = w345566 A := by
  refine Finset.sup_congr rfl fun r _ => if_congr (exists₂_congr fun i j => not_congr ?_) rfl rfl
  rw [← map_eq_zero_iff φ h, RingHom.map_det]
  rfl

theorem w956838 {K : Type} [Field K] [DecidableEq K] (A : α → β → K) :
    w345566 A = Module.finrank K (Submodule.span K (Set.range A)) := by
  refine Eq.trans (le_antisymm (Finset.sup_le fun r _ => ?_) ?_) (of A).rank_eq_finrank_span_row
  · split_ifs with h
    · obtain ⟨i, j, h⟩ := h
      have := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 h.isUnit)
      rw [Fintype.card_fin] at this
      exact this.ge.trans (rank_submatrix_le (of A) i j)
    · exact Nat.zero_le _
  · obtain ⟨i, hi⟩ := w078815 (A := of A) rfl
    obtain ⟨j, hj⟩ := w078815 (A := ((of A).submatrix i id)ᵀ)
      ((rank_transpose _).trans (hi.rank_matrix.trans (Fintype.card_fin _)))
    refine le_sup_of_le (mem_range_succ_iff.2 (of A).rank_le_card_width) (ite_eq_left ⟨i, j, ?_⟩).ge
    rw [← det_transpose]
    exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 hj)).ne_zero

theorem w593635 {K : Type} [Field K] [DecidableEq K] (v : β → K) (A : α → β → K) :
    w345566 (fun o : Option α => o.elim v A) = w345566 A ↔
      v ∈ Submodule.span K (Set.range A) := by
  have e : Set.range (fun o : Option α => o.elim v A) = insert v (Set.range A) := Option.range_eq _
  rw [w956838, w956838, e]
  refine ⟨fun h => ?_, fun h => by rw [Submodule.span_insert_eq_span h]⟩
  rw [Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.subset_insert v _)) h.symm]
  exact Submodule.subset_span (Set.mem_insert _ _)

omit [Fintype α] in
theorem w406136 {K : Type} [Field K] (v : β → K) (A : α → β → K) :
    v ∈ Submodule.span K (Set.range A) ↔ ∀ c : β → K, (∀ a, c ⬝ᵥ A a = 0) → c ⬝ᵥ v = 0 := by
  classical
  refine ⟨fun h c hc => ?_, fun h =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ v).1 fun φ hφ => ?_⟩
  · exact (Submodule.span_le (p := LinearMap.ker (dotProductEquiv K β c))).2
      (Set.range_subset_iff.2 hc) h
  · obtain ⟨c, rfl⟩ := (dotProductEquiv K β).surjective φ
    exact h c fun a => (Submodule.mem_dualAnnihilator _).1 hφ _ (Submodule.subset_span ⟨a, rfl⟩)

end w595962.w325710
