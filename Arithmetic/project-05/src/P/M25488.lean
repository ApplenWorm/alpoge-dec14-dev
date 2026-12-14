module

public import P.M94209
import P.M81150

@[expose] public section

noncomputable section

namespace w439130.v861911.w063824

open MvPolynomial

namespace w897731

theorem w318562 {K : Type} [Field K] {q : ℕ} {α : Type} (ω : α → MvPolynomial (Fin q) K)
    (h : ∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (ω a) = 0) → t = 0) (j : Fin q) :
    X j ∈ (Ideal.span (Set.range ω)).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure K)]
  intro t ht
  have w846707 : t = 0 := h t fun a => ht _ (Ideal.subset_span ⟨a, rfl⟩)
  simp [w846707]

theorem w591062 {K : Type} [Field K] {q : ℕ} (J : Ideal (MvPolynomial (Fin q) K))
    (h : ∀ j, X j ∈ J.radical) : ∃ k : ℕ, ∀ j, X j ^ k ∈ J := by
  choose k hk using h
  exact ⟨Finset.univ.sup k, fun j => J.pow_mem_of_pow_mem (hk j) (Finset.le_sup (Finset.mem_univ j))⟩

theorem w500559 {K : Type} [Field K] (g : MvPolynomial (Fin 0) K) (hg : g.IsHomogeneous 1) :
    g = 0 := by
  ext μ
  refine (hg.coeff_eq_zero ?_).trans (by simp)
  rw [Subsingleton.elim μ 0]
  simp

end w897731

theorem w842437 : w897731 := by
  intro K _ q m α _ ω _ h
  obtain ⟨k, hk⟩ := w897731.w591062 _ (w897731.w318562 ω h)
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact ⟨1, fun g hg => by rw [w897731.w500559 g hg]; exact zero_mem _⟩
  · exact ⟨q * k, w408040.w064542.w396009 K q k _ hq hk⟩

end w439130.v861911.w063824
