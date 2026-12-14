module
public import Mathlib

@[expose] public section

noncomputable section
namespace w387988.w607049
open Matrix

theorem w655251 {K T : Type} [Field K] [Fintype T] {c d : ℕ}
    (C : Fin c ⊕ Fin d ≃ T) (A : Matrix (Fin c) T K)
    (hA : (Matrix.of fun i j => A i (C (.inl j))).det ≠ 0) (u : Fin d → T → K)
    (hu : ∀ j, A *ᵥ u j = 0) (B : Matrix (Fin d) T K)
    (hB : ∀ i j, (B *ᵥ u j) i = if i = j then 1 else 0)
    {y : T → K} (hy : A *ᵥ y = 0) : y = ∑ j, (B *ᵥ y) j • u j := by
  classical
  set M : Matrix (Fin c) (Fin c) K := Matrix.of fun i j => A i (C (.inl j)) with hM
  have hsurj : Function.Surjective (mulVecLin A) := by
    intro v
    refine ⟨fun t => Sum.elim (M⁻¹ *ᵥ v) 0 (C.symm t), ?_⟩
    have key : M *ᵥ (M⁻¹ *ᵥ v) = v := by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]
    rw [mulVecLin_apply]
    funext i
    rw [← congrFun key i]
    simp only [mulVec, dotProduct]
    rw [← Equiv.sum_comp C, Fintype.sum_sum_type]
    simp [hM]
    rfl
  have w441061 : Module.finrank K (LinearMap.ker (mulVecLin A)) = d := by
    have := LinearMap.finrank_range_add_finrank_ker (mulVecLin A)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← Fintype.card_congr C,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
    omega
  have w734527 : ∀ a : Fin d → K, B *ᵥ (∑ j, a j • u j) = a := by
    intro a
    funext i
    rw [mulVec_sum]
    simp only [mulVec_smul, Finset.sum_apply, Pi.smul_apply, hB, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hli : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have h := w734527 a
    rw [ha, mulVec_zero] at h
    exact (congrFun h j).symm
  have w477261 : Submodule.span K (Set.range u) = LinearMap.ker (mulVecLin A) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hu j
    · rw [finrank_span_eq_card hli, Fintype.card_fin, w441061]
  have w441031 : y ∈ Submodule.span K (Set.range u) := w477261 ▸ hy
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp w441031
  rw [w734527]

end w387988.w607049
