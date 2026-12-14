module
public import P.M83000
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w666779

open Matrix

namespace w539977

variable {S : Type} [Field S] {r k g : ℕ}

theorem w699382 (σ : Fin r ⊕ Fin k ≃ Fin g) (j : Fin r → Fin g) (hj : Function.Injective j) :
    ∃ τ : Fin r ⊕ Fin k ≃ Fin g, ∀ i, τ (.inl i) = j i := by
  classical
  have hg : r + k = g := by simpa using Fintype.card_congr σ
  have hc : Fintype.card ((Set.range j)ᶜ : Set (Fin g)) = k := by
    rw [Fintype.card_compl_set, Set.card_range_of_injective hj]
    simp; omega
  refine ⟨(Equiv.sumCongr (Equiv.ofInjective j hj) (Fintype.equivFinOfCardEq hc).symm).trans
    (Equiv.Set.sumCompl (Set.range j)), fun i => ?_⟩
  simp

theorem w178697 (σ τ : Fin r ⊕ Fin k ≃ Fin g) (C : Matrix (Fin r) (Fin g) S)
    (H : Matrix (Fin g) (Fin g) S) :
    ∃ ε : ℤˣ, (Matrix.of fun i j => Sum.elim (fun i => (C * H) i) (fun l => H (τ (.inr l))) i (σ j)).det =
      ((ε : ℤ) : S) * (H.det * (Matrix.of fun i i' => C i (τ (.inl i'))).det) := by
  classical
  let N : Matrix (Fin r ⊕ Fin k) (Fin g) S :=
    Matrix.of (Sum.elim (fun i => C i) fun l => Pi.single (τ (.inr l)) 1)
  have hM : (Matrix.of fun i j => Sum.elim (fun i => (C * H) i) (fun l => H (τ (.inr l))) i (σ j)) =
      N.submatrix id τ * H.submatrix τ σ := by
    rw [submatrix_mul_equiv N H id τ σ]
    ext (i | l) j <;> simp [N, Matrix.mul_apply, Pi.single_apply]
  have hN : N.submatrix id τ = fromBlocks (Matrix.of fun i i' => C i (τ (.inl i')))
      (Matrix.of fun i l => C i (τ (.inr l))) 0 1 := by
    ext (i | l) (i' | l') <;> simp [N, fromBlocks, Pi.single_apply, τ.injective.eq_iff, Matrix.one_apply]
    all_goals split_ifs <;> first | rfl | simp_all
  have hH : (H.submatrix τ σ).det = Equiv.Perm.sign (τ.trans σ.symm) * H.det := by
    have : H.submatrix τ σ = (H.submatrix σ σ).submatrix (τ.trans σ.symm) id := by
      ext a b; simp
    rw [this, det_permute, det_submatrix_equiv_self]
  refine ⟨Equiv.Perm.sign (τ.trans σ.symm), ?_⟩
  rw [hM, det_mul, hN, det_fromBlocks_zero₂₁, det_one, mul_one, hH]
  ring

end w539977

open w539977 in
public theorem w536089 : w539977 := by
  intro S _ O r k g σ ν A h β hA
  classical
  set v := O.valuation
  let M : (Fin k → Fin g) → S := fun E => (Matrix.of fun i j => Sum.elim ν (h ∘ E) i (σ j)).det
  obtain ⟨E, -, hE⟩ := Finset.exists_max_image Finset.univ (fun E => v (M E))
    ⟨fun l => σ (.inr l), Finset.mem_univ _⟩
  refine ⟨E, ?_⟩
  set H : Matrix (Fin g) (Fin g) S := Matrix.of h
  by_cases hH : H.det = 0
  · rw [hH, zero_mul, map_zero]; exact zero_le'
  set C : Matrix (Fin r) (Fin g) S := Matrix.of ν * H⁻¹
  have hν : ∀ i, ν i = (C * H) i := fun i => by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH), Matrix.mul_one]; rfl
  have w354342 : (Matrix.of fun i i' => A i ⬝ᵥ ν i').det =
      ∑ j : Fin r → Fin g, (∏ i, A i ⬝ᵥ h (j i)) * (Matrix.of fun i i' => C i' (j i)).det := by
    have w908846 : (Matrix.of fun i i' => A i ⬝ᵥ ν i') = fun i => ∑ e, (A i ⬝ᵥ h e) • fun i' => C i' e := by
      ext i i'
      simp only [of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hν, Matrix.mul_apply, dotProduct]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      simp only [H, of_apply]; ring
    rw [w908846]
    change (detRowAlternating : (Fin r → S) [⋀^Fin r]→ₗ[S] S) _ = _
    rw [← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [AlternatingMap.coe_multilinearMap, AlternatingMap.map_smul_univ, smul_eq_mul]
    rfl
  have w220495 : ∀ j : Fin r → Fin g,
      v (H.det * (Matrix.of fun i i' => C i' (j i)).det) ≤ v (M E) := by
    intro j
    by_cases hj : Function.Injective j
    · obtain ⟨τ, hτ⟩ := w699382 σ j hj
      obtain ⟨ε, hε⟩ := w178697 σ τ C H
      have h1 : v (H.det * (Matrix.of fun i i' => C i' (j i)).det) = v (M (fun l => τ (.inr l))) := by
        have hM : M (fun l => τ (.inr l)) =
            ((ε : ℤ) : S) * (H.det * (Matrix.of fun i i' => C i (τ (.inl i'))).det) := by
          rw [← hε]
          simp only [M]
          congr 1
          ext (i | l) j <;> simp [hν, H]
        have h2 : (Matrix.of fun i i' => C i' (j i)).det = (Matrix.of fun i i' => C i (τ (.inl i'))).det := by
          rw [← det_transpose]
          congr 1
          ext a b
          simp [hτ]
        have w573381 : v ((ε : ℤ) : S) = 1 := by
          rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
        rw [hM, h2, map_mul v ((ε : ℤ) : S), w573381, one_mul]
      rw [h1]; exact hE _ (Finset.mem_univ _)
    · obtain ⟨a, b, hab, w713276⟩ : ∃ a b, j a = j b ∧ a ≠ b := by
        simpa [Function.Injective] using hj
      rw [det_zero_of_row_eq w713276 (funext fun i' => by simp [hab]), mul_zero, map_zero]
      exact zero_le'
  rw [w354342, Finset.mul_sum]
  refine Valuation.map_sum_le _ fun j _ => ?_
  show v (H.det * ((∏ i, A i ⬝ᵥ h (j i)) * _)) ≤ v (β ^ r * M E)
  rw [mul_left_comm, map_mul v (∏ i, A i ⬝ᵥ h (j i)), map_mul v (β ^ r), map_pow, map_prod]
  refine mul_le_mul' ?_ (w220495 j)
  calc ∏ i, v (A i ⬝ᵥ h (j i)) ≤ ∏ _i : Fin r, v β := Finset.prod_le_prod' fun i _ => hA _ _
    _ = v β ^ r := by simp

end w439130.w611278.w960669.w666779
