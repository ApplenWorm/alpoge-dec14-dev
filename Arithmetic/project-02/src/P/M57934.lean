import P.M83699

namespace w439130.w906888

open Module Submodule

private theorem w898246 {d : ℕ} {U : Matrix (Fin d) (Fin d) ℤ} (hU : w280743 U) :
    U.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular U fun i j hij => hU.2 i j (OrderDual.toDual_lt_toDual.mp hij)]
  simp [hU.1]

private theorem w598024 {E : Type} [AddCommGroup E] [Module ℝ E] {d : ℕ} (b : Fin d → E)
    {U : Matrix (Fin d) (Fin d) ℤ} (hU : w280743 U) :
    span ℤ (Set.range fun i => ∑ j, (U i j : ℝ) • b j) = span ℤ (Set.range b) := by
  have w908846 : ∀ i, ∑ j, (U i j : ℝ) • b j = ∑ j, U i j • b j := fun i => by
    simp only [Int.cast_smul_eq_zsmul]
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe]
    beta_reduce
    rw [w908846]
    exact sum_mem fun j _ => zsmul_mem (subset_span (Set.mem_range_self j)) _
  · rw [span_le]
    rintro _ ⟨k, rfl⟩
    have hV : U⁻¹ * U = 1 :=
      Matrix.nonsing_inv_mul U (by rw [w898246 hU]; exact isUnit_one)
    have hk : b k = ∑ i, U⁻¹ k i • ∑ j, (U i j : ℝ) • b j := by
      simp_rw [w908846, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, hV, Matrix.one_apply, ite_smul, one_smul, zero_smul]
      simp
    rw [hk]
    exact sum_mem fun i _ => zsmul_mem (subset_span (Set.mem_range_self i)) _

theorem w898935 {M E ι : Type} [AddCommGroup M] [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (ψ : M →+ E) (hψ : Function.Injective ψ) (v : Module.Basis ι ℤ M) (b : Fin d → E) (hb : LinearIndependent ℝ b)
    (w477261 : Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range (ψ ∘ v)))
    (U : Matrix (Fin d) (Fin d) ℤ) (hU : w280743 U) :
    ∃ ω : Module.Basis (Fin d) ℤ M, ∀ i, ψ (ω i) = ∑ j, (U i j : ℝ) • b j := by
  set r : Fin d → E := fun i => ∑ j, (U i j : ℝ) • b j
  have hsr : span ℤ (Set.range r) = span ℤ (Set.range b) := w598024 b hU
  have hrR : LinearIndependent ℝ r := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    have h1 : span ℝ (Set.range r) = span ℝ (Set.range b) := by
      rw [← span_span_of_tower ℤ ℝ (Set.range r), hsr, span_span_of_tower]
    rw [Set.finrank, h1]
    exact (finrank_span_eq_card hb).symm
  have w449104 : LinearIndependent ℤ r := hrR.restrict_scalars' ℤ
  let f : M →ₗ[ℤ] E := ψ.toIntLinearMap
  have hrange : LinearMap.range f = span ℤ (Set.range r) := by
    rw [hsr, w477261, LinearMap.range_eq_map, ← v.span_eq, Submodule.map_span, ← Set.range_comp]
    rfl
  let e : M ≃ₗ[ℤ] span ℤ (Set.range r) :=
    (LinearEquiv.ofInjective f hψ).trans (LinearEquiv.ofEq _ _ hrange)
  refine ⟨(Basis.span w449104).map e.symm, fun i => ?_⟩
  have key : ∀ y, ((e y : span ℤ (Set.range r)) : E) = ψ y := fun y => rfl
  rw [Basis.map_apply, ← key, e.apply_symm_apply, Basis.coe_span_apply]

end w439130.w906888
