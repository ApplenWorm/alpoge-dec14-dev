import Mathlib
import P.M16618
set_option autoImplicit false

namespace w230523

open Polynomial

private theorem w039781 (K : IntermediateField ℚ ℂ) (σ : K ≃ₐ[ℚ] K) :
    ∃ σ' : ℂ ≃+* ℂ, ∀ x : K, σ' x = σ x := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K ℂ
  let A := Algebra.adjoin K (Set.range ((↑) : t → ℂ))
  have : IsAlgClosure A ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let e : A ≃+* A := ht.1.aevalEquiv.symm.toRingEquiv.trans
    ((MvPolynomial.mapEquiv t σ.toRingEquiv).trans ht.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun x => ?_⟩
  have he : e (algebraMap K A x) = algebraMap K A (σ x) := by
    simp only [e, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv,
      AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply,
      MvPolynomial.map_C]
    exact ht.1.aevalEquiv.commutes (σ x)
  have hx : ∀ y : K, (y : ℂ) = algebraMap A ℂ (algebraMap K A y) := fun y =>
    (IsScalarTower.algebraMap_apply K A ℂ y)
  rw [hx x, hx (σ x), IsAlgClosure.equivOfEquiv_algebraMap, he]

theorem w468026 : v739701 := by
  intro k _ s hs hint
  let b := Module.finBasis ℚ k
  let t : Finset ℂ := Finset.univ.image (fun i => (b i : ℂ)) ∪ hs.toFinset
  have w214345 : ∀ x ∈ t, IsIntegral ℚ x := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact (IsIntegral.of_finite ℚ (b i)).map k.val
    · exact hint x (hs.mem_toFinset.1 h)
  let p : ℚ[X] := ∏ x ∈ t, minpoly ℚ x
  have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun x hx => minpoly.ne_zero (w214345 x hx)
  have w432456 : ∀ x ∈ t, x ∈ p.rootSet ℂ := by
    intro x hx
    rw [Polynomial.mem_rootSet]
    refine ⟨hp0, ?_⟩
    rw [map_prod]
    exact Finset.prod_eq_zero hx (minpoly.aeval ℚ x)
  let K := IntermediateField.adjoin ℚ (p.rootSet ℂ)
  have hsplit : IsSplittingField ℚ K p :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ K := IsSplittingField.finiteDimensional K p
  have : Normal ℚ K := Normal.of_isSplittingField p
  have hsub : ∀ x ∈ t, x ∈ K := fun x hx => IntermediateField.subset_adjoin _ _ (w432456 x hx)
  refine ⟨K, inferInstance, isGalois_iff.2 ⟨inferInstance, inferInstance⟩, ?_,
    fun x hx => hsub x (Finset.mem_union_right _ (hs.mem_toFinset.2 hx)),
    w039781 K⟩
  intro x hx
  let y : k := ⟨x, hx⟩
  change (y : ℂ) ∈ K
  rw [← b.sum_repr y]
  simp only [IntermediateField.coe_sum, IntermediateField.coe_smul]
  exact K.sum_mem fun i _ => K.smul_mem
    (hsub _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

end w230523
