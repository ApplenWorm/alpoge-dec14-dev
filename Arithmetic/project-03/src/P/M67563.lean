module
public import P.M07400

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {k K : Type*} [Field k] [CharZero k] [Field K] [Algebra k K] [FiniteDimensional k K]

theorem w509224 (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (u : K) :
    (Algebra.lmul k K u).charpoly.map (algebraMap k Ω) = ∏ σ : K →ₐ[k] Ω, (X - C (σ u)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (algebraMap k Ω).injective)
  rintro _ ⟨c, rfl⟩
  have w557112 : Algebra.lmul k K (algebraMap k K c - u) = algebraMap k (Module.End k K) c - Algebra.lmul k K u := by
    ext x
    simp [Algebra.smul_def]
  change eval _ _ = eval _ _
  rw [eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval, LinearMap.eval_charpoly, ← w557112,
    ← Algebra.norm_apply, Algebra.norm_eq_prod_embeddings k Ω, eval_prod]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [map_sub, AlgHom.commutes, eval_sub, eval_X, eval_C]

private theorem w803254 (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (u : K) (m : ℕ) :
    algebraMap k Ω ((Algebra.lmul k K u).charpoly.coeff m) = (∏ σ : K →ₐ[k] Ω, (X - C (σ u))).coeff m := by
  rw [← w509224 Ω u, coeff_map]

theorem w859005 (u : K) {j : ℕ} (hj : j ≤ finrank k K) :
    ∑ i ∈ Finset.range j, (Algebra.lmul k K u).charpoly.coeff (finrank k K - i) * Algebra.trace k K (u ^ (j - i)) =
      -(j : k) * (Algebra.lmul k K u).charpoly.coeff (finrank k K - j) := by
  apply (algebraMap k (AlgebraicClosure k)).injective
  have hcard := AlgHom.card k K (AlgebraicClosure k)
  have hN := w794107 (fun σ : K →ₐ[k] AlgebraicClosure k ↦ σ u) (hcard ▸ hj)
  simp only [hcard] at hN
  rw [map_sum, map_mul, map_neg, map_natCast, w803254, ← hN]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, w803254, trace_eq_sum_embeddings]
  simp only [map_pow]

theorem w824102 {u : K} (h : ∀ j, j < finrank k K → Algebra.trace k K (u ^ (j + 1)) = 0) :
    u = 0 := by
  have w800715 : ∀ j, 1 ≤ j → j ≤ finrank k K → (Algebra.lmul k K u).charpoly.coeff (finrank k K - j) = 0 := by
    intro j hj1 hjn
    have hs := w859005 u hjn
    rw [Finset.sum_eq_zero] at hs
    · have hj0 : (j : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa [hj0] using hs.symm
    · intro i hi
      rw [Finset.mem_range] at hi
      obtain ⟨m, hm⟩ : ∃ m, j - i = m + 1 := ⟨j - i - 1, by omega⟩
      rw [hm, h m (by omega), mul_zero]
  have hp : (Algebra.lmul k K u).charpoly = X ^ finrank k K := by
    ext i
    rw [coeff_X_pow]
    rcases lt_trichotomy i (finrank k K) with hi | hi | hi
    · simp only [hi.ne, ↓reduceIte]
      simpa [Nat.sub_sub_self hi.le] using w800715 (finrank k K - i) (by omega) (by omega)
    · simp only [hi, ↓reduceIte]
      rw [← LinearMap.charpoly_natDegree]
      exact (LinearMap.charpoly_monic _).coeff_natDegree
    · simp only [hi.ne', ↓reduceIte]
      exact coeff_eq_zero_of_natDegree_lt (by rwa [LinearMap.charpoly_natDegree])
  have h0 := Algebra.aeval_self_charpoly_lmul (R := k) u
  rw [hp, map_pow, aeval_X] at h0
  exact (pow_eq_zero_iff Module.finrank_pos.ne').mp h0

theorem w872922 {A : Type*} [CommRing A] [Algebra A k] [Algebra A K] [IsScalarTower A k K]
    {u : K} (hu : IsIntegral A u) (j : ℕ) : IsIntegral A ((Algebra.lmul k K u).charpoly.coeff j) := by
  let S := integralClosure A (AlgebraicClosure k)
  have hσ : ∀ σ : K →ₐ[k] AlgebraicClosure k, IsIntegral A (σ u) := fun σ ↦ hu.map (σ.restrictScalars A)
  have w728137 : ∏ σ : K →ₐ[k] AlgebraicClosure k, (X - C (σ u)) =
      (∏ σ : K →ₐ[k] AlgebraicClosure k, (X - C (⟨σ u, hσ σ⟩ : S))).map (algebraMap S _) := by
    simp [Polynomial.map_prod]
  have hmem : algebraMap S _ ((∏ σ : K →ₐ[k] AlgebraicClosure k, (X - C (⟨σ u, hσ σ⟩ : S))).coeff j) ∈ S :=
    ((∏ σ : K →ₐ[k] AlgebraicClosure k, (X - C (⟨σ u, hσ σ⟩ : S))).coeff j).2
  rw [← coeff_map, ← w728137, ← w803254] at hmem
  exact isIntegral_algebraMap_iff.mp hmem

theorem w947542 (c : k) (u : K) (j : ℕ) :
    (Algebra.lmul k K (c • u)).charpoly.coeff j =
      c ^ (finrank k K - j) * (Algebra.lmul k K u).charpoly.coeff j := by
  classical
  apply (algebraMap k (AlgebraicClosure k)).injective
  have w269974 : ∀ s : Finset (K →ₐ[k] AlgebraicClosure k),
      (∏ σ ∈ s, (X - C (σ u))).scaleRoots (algebraMap k _ c) = ∏ σ ∈ s, (X - C (σ (c • u))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_scaleRoots_of_noZeroDivisors, ih,
        X_sub_C_scaleRoots, map_smul, Algebra.smul_def c (a u), mul_comm (a u)]
  have w795580 : (∏ σ : K →ₐ[k] AlgebraicClosure k, (X - C (σ u))).natDegree = finrank k K := by
    rw [← w509224, natDegree_map, LinearMap.charpoly_natDegree]
  rw [map_mul, map_pow, w803254, w803254, ← w269974, coeff_scaleRoots, w795580,
    mul_comm]

end w439130.w250134
