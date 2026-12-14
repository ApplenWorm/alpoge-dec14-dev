import Mathlib
set_option autoImplicit false

namespace w675311.C.w009958
open MvPolynomial Set IntermediateField
variable {σ K R : Type} [Field K] [Field R] [Algebra K R]

theorem w074208 : ENat.card (R ≃ₐ[K] R) ≤ ENat.card (R →ₐ[K] R) := ENat.card_le_card_of_injective AlgEquiv.coe_toAlgHom_injective

theorem w844245 [IsAlgClosed K] [Finite σ] {T : Set (MvPolynomial σ K)} {ξ : σ → R} (h : ∀ A ∈ T, aeval ξ A = 0) {P : MvPolynomial σ K}
    (z : ∀ x : σ → K, (∀ A ∈ T, eval x A = 0) → eval x P = 0) : aeval ξ P = 0 := by
  obtain ⟨k, m⟩ := (vanishingIdeal_zeroLocus_eq_radical (K := K) (Ideal.span T)).le
    (mem_vanishingIdeal_iff.2 fun x u => z x fun A a => u A (Ideal.subset_span a))
  exact eq_zero_of_pow_eq_zero ((map_pow _ _ _).symm.trans
    ((Ideal.span_le.2 h : _ ≤ RingHom.ker (aeval ξ : MvPolynomial σ K →ₐ[K] R)) m))

theorem v121055 {ξ : σ → R} {l : σ} (h : ξ l = 1) : ∃ (R₀ : Type) (_ : Field R₀) (_ : Algebra K R₀) (j : R₀ →ₐ[K] R) (x : σ → R₀),
    range ξ ⊆ range j ∧ (∀ f : MvPolynomial σ K, aeval ξ f = 0 ↔ aeval x f = 0) ∧ adjoin K {w | ∃ a b, w = x a / x b} = ⊤ := by
  refine ⟨adjoin K (range ξ), inferInstance, inferInstance, (adjoin K (range ξ)).val, fun i => ⟨ξ i, subset_adjoin _ _ ⟨i, rfl⟩⟩,
    fun z m => ⟨⟨z, subset_adjoin _ _ m⟩, rfl⟩, fun f => ?_, lift_injective _ (le_antisymm (lift_le _ |>.trans (lift_top K _).ge) ?_)⟩
  · rw [← map_eq_zero_iff (adjoin K (range ξ)).val Subtype.val_injective, comp_aeval_apply]
    rfl
  · rw [lift_adjoin, lift_top]
    exact adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨_, ⟨i, l, rfl⟩, show ξ i / ξ l = ξ i by rw [h, div_one]⟩)
end w675311.C.w009958
