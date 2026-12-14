module
public import P.M48802

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497.w112133
open w439130.w611278.w681870 w439130.w611278.Dual w439130.w611278.w561494

theorem w411634 {E K A : Type} [CommRing E] [CommRing K] [CommRing A] [Algebra E A]
    [Algebra K A] (g : E →+* K) (hg : Function.Injective g) (hc : (algebraMap K A).comp g = algebraMap E A)
    {ι : Type} {t : ι → A} (h : AlgebraicIndependent K t) : AlgebraicIndependent E t := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  have hm : MvPolynomial.map g p = 0 := h _ (by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hc, ← MvPolynomial.aeval_def]
    exact hp)
  exact MvPolynomial.map_injective g hg (by rw [hm, map_zero])

variable [Algebra w687479 ℂ]

theorem w093316 {E : Type} [Field E] (f : E →+* ℂ) (B : IntermediateField w687479 ℂ)
    (hf : ∀ e, f e ∈ B) {ι : Type} {t : ι → ℂ} (h : AlgebraicIndependent B t) :
    letI := f.toAlgebra; AlgebraicIndependent E t := by
  let := f.toAlgebra
  exact w411634 (f.codRestrict B hf) (f.codRestrict B hf).injective (by ext; rfl) h

theorem w520807 {ι : Type} {t : ι → ℂ} (h : AlgebraicIndependent w687479 t) :
    AlgebraicIndependent (⊥ : IntermediateField w687479 ℂ) t := by
  refine w411634 (IntermediateField.botEquiv w687479 ℂ).toRingEquiv.toRingHom
    (IntermediateField.botEquiv w687479 ℂ).injective ?_ h
  ext x
  obtain ⟨c, rfl⟩ := (IntermediateField.botEquiv w687479 ℂ).symm.surjective x
  simp [IntermediateField.botEquiv_symm, ← IsScalarTower.algebraMap_apply]

omit [Algebra w687479 ℂ] in
theorem w652438 {F Φ Ω : Type} [Field F] [Field Φ] [Field Ω] [Algebra w687479 F] [Algebra w687479 Φ]
    [Algebra w687479 Ω] (i₁ i₂ : F →ₐ[w687479] Φ) (l : Φ →ₐ[w687479] Ω)
    (h : IntermediateField.adjoin w687479 (Set.range i₁ ∪ Set.range i₂) = ⊤) (y : Φ) :
    l y ∈ IntermediateField.adjoin w687479 (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂)) := by
  have hle : IntermediateField.adjoin w687479 (Set.range i₁ ∪ Set.range i₂) ≤
      (IntermediateField.adjoin w687479 (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂))).comap l := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨x, rfl⟩)
  exact hle (h ▸ IntermediateField.mem_top : y ∈ IntermediateField.adjoin w687479 (Set.range i₁ ∪ Set.range i₂))

theorem w058976 (h₀ : w603703) {F : Type} [Field F] [Algebra w687479 F] {g : ℕ}
    {T : Fin g → F} (hT : v359387 w687479 T) (b b' : F →ₐ[w687479] ℂ)
    (h : letI := (b' : F →+* ℂ).toAlgebra; AlgebraicIndependent F (b ∘ T)) : v873174 b b' := by
  let := (b' : F →+* ℂ).toAlgebra
  have : IsScalarTower w687479 F ℂ := IsScalarTower.of_algebraMap_eq fun c => (b'.commutes c).symm
  have : FiniteDimensional (IntermediateField.adjoin w687479 (Set.range T)) F := hT.2
  exact h₀ w687479 F F ℂ b g T inferInstance h

end w439130.w611278.v274497.w112133
