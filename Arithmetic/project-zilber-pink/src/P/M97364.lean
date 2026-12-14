import P.M20876
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w581521.v783488
open w810138.w468798 w228282.w468798

private def w187904 (g : w207321) (τ : w541248 g) : v460876 g ℂ →ₗ[ℂ] v460876 g ℂ where
  toFun := ev τ
  map_add' a b := by simp only [ev, Matrix.mul_add, Matrix.add_mul]
  map_smul' c a := by simp only [ev, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem w626994 : w525363 := by
  classical
  intro g d1 d2 _ _ τ ω t hr hsum ⟨i0, w802658⟩
  set L := w187904 g τ
  set E : Submodule ℂ (v460876 g ℂ) :=
    Submodule.span ℂ (Set.range fun i : {i : d1 // i ≠ i0} => ev τ (ω (.inl i.1)))
  refine ⟨E, ?_, ?_⟩
  · have h1 : Module.finrank ℂ E ≤ Fintype.card {i : d1 // i ≠ i0} := finrank_range_le_card _
    have h2 : Fintype.card {i : d1 // i ≠ i0} = Fintype.card d1 - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have h3 : 0 < Fintype.card d1 := Fintype.card_pos_iff.mpr ⟨i0⟩
    omega
  · have hmem : ∀ i : d1, i ≠ i0 → ev τ (ω (.inl i)) ∈ E := fun i hi =>
      Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    have hrel : ∑ i, t (.inl i) • ev τ (ω (.inl i)) = 0 := by
      have h := congrArg L hsum
      rw [map_sum, map_zero, Fintype.sum_sum_type] at h
      simp only [map_smul] at h
      change ∑ i, t (.inl i) • ev τ (ω (.inl i)) + ∑ i, t (.inr i) • ev τ (ω (.inr i)) = 0 at h
      simpa only [hr, smul_zero, Finset.sum_const_zero, add_zero] using h
    have w375471 : ev τ (ω (.inl i0)) ∈ E := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hrel
      have w220781 : ∑ i ∈ Finset.univ.erase i0, t (.inl i) • ev τ (ω (.inl i)) ∈ E :=
        Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (hmem i (Finset.ne_of_mem_erase hi))
      have heq : ev τ (ω (.inl i0)) =
          -(t (.inl i0))⁻¹ • ∑ i ∈ Finset.univ.erase i0, t (.inl i) • ev τ (ω (.inl i)) := by
        have h' := eq_neg_of_add_eq_zero_left hrel
        calc ev τ (ω (.inl i0)) = (t (.inl i0))⁻¹ • (t (.inl i0) • ev τ (ω (.inl i0))) := by
              rw [smul_smul, inv_mul_cancel₀ w802658, one_smul]
          _ = _ := by rw [h', smul_neg, neg_smul]
      rw [heq]
      exact Submodule.smul_mem _ _ w220781
    have hsub : Set.range ω ⊆ E.comap L := by
      rintro _ ⟨j, rfl⟩
      show ev τ (ω j) ∈ E
      rcases j with i | i
      · by_cases h : i = i0
        · subst h; exact w375471
        · exact hmem i h
      · rw [hr i]; exact E.zero_mem
    intro b hb
    exact Submodule.span_le.mpr hsub hb

end w581521.v783488
