import P.M92743
import P.M17540
import P.M43362

noncomputable section

namespace w439130.w680124

open MvPolynomial V.w052580 V.w618655 v518328 IntermediateField

namespace w710469

theorem w131308 {K : Type} [Field K] [CharZero K] {n : ℕ} {t : Fin n → K}
    (ht : IsTranscendenceBasis ℚ t) (a : K) :
    ∃ P : MvPolynomial (Option (Fin n)) ℤ, P ≠ 0 ∧ aeval (fun o : Option (Fin n) => o.elim a t) P = 0 := by
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim a t := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, h⟩
    have := ht.isAlgebraic
    exact h (Algebra.IsAlgebraic.isAlgebraic a)
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic (R := ℤ) (S := ℚ) (nonZeroDivisors ℤ)
  have w512847 : ¬ AlgebraicIndependent ℤ fun o : Option (Fin n) => o.elim a t :=
    fun h => hQ (h.extendScalars ℚ)
  simp only [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero, not_forall] at w512847
  obtain ⟨P, hP, w713276⟩ := w512847
  exact ⟨P, w713276, hP⟩

theorem w878051 {σ : Type} (P : MvPolynomial σ ℤ) :
    v992012 (P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs) P :=
  ⟨Nat.le_add_right _ _, (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le⟩

end w710469

open w710469 in
theorem w738091 (dual : w824234.w945519) (h : w965742) (h' : w089004) :
    ∃ (M g : ℕ) (X : w379801 M), 0 < X.n ∧ M ≤ g ∧ X.v074912 g ∧ w776944 ℚ X.K X.n := by
  obtain ⟨K, _, inst, Y, hY⟩ := h
  have hG := h' ℚ K 1 Y hY
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have top := Y.w501751
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range Y.x)) K :=
    isAlgebraic_adjoin_iff_top.1 ⟨fun a => isAlgebraic_algebraMap (⟨a, top.ge trivial⟩ : adjoin ℚ (Set.range Y.x))⟩
  obtain ⟨t, sub, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range Y.x)
  have := ((Set.finite_range Y.x).subset sub).fintype
  choose T hT using fun i : Fin (Fintype.card t) => sub ((Fintype.equivFin t).symm i).2
  have basis : IsTranscendenceBasis ℚ (Y.x ∘ T) :=
    (funext hT : Y.x ∘ T = _).symm ▸ ht.comp_equiv (Fintype.equivFin t).symm
  obtain ⟨D, hD⟩ := (dual _ _ _ basis).1
  have hn : Fintype.card t = 1 := by
    obtain ⟨s, hs⟩ := hG.1
    have h1 := basis.cardinalMk_eq_trdeg
    rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin, Nat.cast_inj] at h1
    exact h1
  choose P hP0 hP using fun b => w131308 basis (Y.x b)
  let sz : Fin (Y.M + 1) → ℕ := fun b => (P b).totalDegree + ∑ a ∈ (P b).support, ((P b).coeff a).natAbs
  refine ⟨Y.M, Y.M + ∑ b, sz b, ⟨K, Fintype.card t, Y.x, T, D, Y.x_zero, top, basis, hD⟩, ?_, Nat.le_add_right _ _,
    fun b => ⟨P b, hP0 b, w586498 ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
      (Nat.le_add_left _ _)) (w878051 (P b)), hP b⟩, ?_⟩
  · show 0 < Fintype.card t
    omega
  · show w776944 ℚ K (Fintype.card t)
    rw [hn]
    exact hG

end w439130.w680124
