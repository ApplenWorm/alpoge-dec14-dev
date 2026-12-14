import P.M09808

noncomputable section

namespace w439130.w902588.Pair.w363944

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w944406 [IsAlgClosed k] {z : K} (h : IsAlgebraic k z) :
    ∃ c : k, z = algebraMap k K c := by
  have hint : IsIntegral k z := h.isIntegral
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k z
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint))
  exact ⟨c, hc.symm⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w131308 {x y : K} (hfin : FiniteDimensional k⟮x⟯ K) (hy : y ≠ 0) :
    ∃ (d : ℕ) (c : ℕ → k[X]), 0 < d ∧ c 0 ≠ 0 ∧
      ∑ i ∈ Finset.range d, aeval x (c i) * y ^ i = 0 := by
  have h1 : IsAlgebraic k⟮x⟯ y := (Algebra.IsIntegral.isIntegral y).isAlgebraic
  have h2 : IsAlgebraic (Algebra.adjoin k {x}) y := h1.restrictScalars _
  obtain ⟨p, hp0, hpy⟩ := h2
  obtain ⟨q, hpq, hdvd⟩ :=
    exists_eq_pow_rootMultiplicity_mul_and_not_dvd (R := Algebra.adjoin k {x}) p hp0 0
  simp only [map_zero, sub_zero] at hpq hdvd
  have w190203 : q.coeff 0 ≠ 0 := fun h => hdvd (X_dvd_iff.mpr h)
  have w566506 : aeval y q = 0 := by
    rw [hpq, map_mul, map_pow, aeval_X] at hpy
    exact (mul_eq_zero.mp hpy).resolve_left (pow_ne_zero _ hy)
  have hlift : ∀ i, ∃ c : k[X], aeval x c = (q.coeff i : K) := by
    intro i
    have hmem : (q.coeff i : K) ∈ (aeval (R := k) x).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact (q.coeff i).2
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, hc⟩
  choose c hc using hlift
  refine ⟨q.natDegree + 1, c, Nat.succ_pos _, ?_, ?_⟩
  · intro h
    apply w190203
    apply Subtype.ext
    rw [← hc, h, map_zero]
    rfl
  · rw [aeval_eq_sum_range] at w566506
    rw [← w566506]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc]
    rfl

end w439130.w902588.Pair.w363944
