module
public import Mathlib

@[expose] public section

noncomputable section
namespace w387988.w430892.w122540
open Polynomial Module

variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F L] [FiniteDimensional F L]

theorem w783976 {A : Type} [CommRing A] {k : ℕ} (a : Fin k → A) (i : Fin k) :
    (∑ j : Fin k, C (a j) * X ^ (j : ℕ)).coeff i = a i := by
  rw [finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow]
    split_ifs with h
    · exact absurd (Fin.ext h.symm) hj
    · rfl
  · simp

theorem w161535 {k : ℕ} (u : Fin k → L)
    (hu : ∀ (A : Type) [Field A] [Algebra F A] (φ ψ : L →ₐ[F] A), (∀ i, φ (u i) = ψ (u i)) → φ = ψ) :
    ∃ c : ℕ, c ≤ finrank F L ^ 2 * k ∧
      IntermediateField.adjoin F {∑ i : Fin k, (c : L) ^ (i : ℕ) * u i} = ⊤ := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let A := AlgebraicClosure F
  have hA : ∀ x : L, ((minpoly F x).map (algebraMap F A)).Splits := fun _ => IsAlgClosed.splits _
  have w855606 : ∀ φ ψ : L →ₐ[F] A, (∀ i, φ (u i) = ψ (u i)) → φ = ψ := hu A
  let Q : (L →ₐ[F] A) × (L →ₐ[F] A) → A[X] := fun pr =>
    ∑ j : Fin k, C (pr.1 (u j) - pr.2 (u j)) * X ^ (j : ℕ)
  have w382668 : ∀ pr, (Q pr).natDegree ≤ k := fun pr =>
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans j.2.le
  let w757149 : Finset A := (Finset.univ.filter fun pr : (L →ₐ[F] A) × (L →ₐ[F] A) => pr.1 ≠ pr.2).biUnion
    fun pr => (Q pr).roots.toFinset
  have w373821 : w757149.card ≤ finrank F L ^ 2 * k := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ pr ∈ Finset.univ.filter (fun pr : (L →ₐ[F] A) × (L →ₐ[F] A) => pr.1 ≠ pr.2),
          (Q pr).roots.toFinset.card
        ≤ ∑ w714862 ∈ (Finset.univ : Finset ((L →ₐ[F] A) × (L →ₐ[F] A))), k :=
          (Finset.sum_le_sum fun pr _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (w382668 pr))).trans
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      _ = finrank F L ^ 2 * k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, AlgHom.card_of_splits F L A hA, smul_eq_mul, sq]
  let w027734 : Finset A := (Finset.range (finrank F L ^ 2 * k + 1)).image fun n : ℕ => (n : A)
  have w132604 : w027734.card = finrank F L ^ 2 * k + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  obtain ⟨e, he, w665557⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := w757149) (t := w027734) (by omega)
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 he
  refine ⟨c, Nat.lt_succ_iff.1 (Finset.mem_range.1 hc), ?_⟩
  rw [Field.primitive_element_iff_algHom_eq_of_eval' F A hA]
  intro φ ψ hφψ
  by_contra w713276
  apply w665557
  have w307765 : Q (φ, ψ) ≠ 0 := by
    intro h0
    apply w713276
    refine w855606 φ ψ fun i => ?_
    have := congrArg (fun q : A[X] => q.coeff i) h0
    simp only [Q, w783976, coeff_zero] at this
    exact sub_eq_zero.1 this
  have w432456 : (Q (φ, ψ)).IsRoot (c : A) := by
    have h := sub_eq_zero.2 hφψ
    simp only [map_sum, map_mul, map_pow, map_natCast] at h
    rw [IsRoot.def, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [← h, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  exact Finset.mem_biUnion.2 ⟨(φ, ψ), Finset.mem_filter.2 ⟨Finset.mem_univ _, w713276⟩,
    Multiset.mem_toFinset.2 ((mem_roots w307765).2 w432456)⟩

end w387988.w430892.w122540
