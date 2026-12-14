module
public import P.M43957

@[expose] public section

noncomputable section

namespace w439130.w611278

universe u

open Cardinal

private theorem w081133 {R K₁ K₂ : Type u} [Field R] [Field K₁] [Field K₂]
    [IsAlgClosed K₁] [IsAlgClosed K₂] (f : R →+* K₁) (g : R →+* K₂) (hR : #R ≤ ℵ₀)
    (hK : ℵ₀ < #K₁) (hcard : #K₁ = #K₂) : ∃ ψ : K₁ ≃+* K₂, ∀ r, ψ (f r) = g r := by
  let : Algebra R K₁ := f.toAlgebra
  let : Algebra R K₂ := g.toAlgebra
  have : FaithfulSMul R K₁ := (faithfulSMul_iff_algebraMap_injective R K₁).mpr f.injective
  have : FaithfulSMul R K₂ := (faithfulSMul_iff_algebraMap_injective R K₂).mpr g.injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K₁
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R K₂
  have hs' := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hR hK
  have ht' := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hR
    (hcard ▸ hK)
  obtain ⟨e⟩ := Cardinal.eq.1 (hs'.symm.trans (hcard.trans ht'))
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let e' : Algebra.adjoin R (Set.range ((↑) : s → K₁)) ≃ₐ[R]
      Algebra.adjoin R (Set.range ((↑) : t → K₂)) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv K₁ K₂ e'.toRingEquiv, fun r => ?_⟩
  have h1 : f r = algebraMap (Algebra.adjoin R (Set.range ((↑) : s → K₁))) K₁
      (algebraMap R _ r) := rfl
  have h2 : g r = algebraMap (Algebra.adjoin R (Set.range ((↑) : t → K₂))) K₂
      (algebraMap R _ r) := rfl
  rw [h1, h2, IsAlgClosure.equivOfEquiv_algebraMap]
  simp

private theorem w023540 (L : Type) [Field L] [NumberField L] : #L ≤ ℵ₀ := by
  have : Countable L := (Module.finBasis ℚ L).equivFun.injective.countable
  exact Cardinal.mk_le_aleph0

theorem w379301 : w006846 := by
  intro L _ _ i s
  have hC : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  exact w081133 i s (w023540 L) hC rfl

end w439130.w611278
