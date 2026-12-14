import Mathlib
import P.M07519
set_option autoImplicit false

private theorem w180595 {K : Subfield ℂ} [Countable K] {s : Set ℂ}
    (hs : IsTranscendenceBasis K ((↑) : s → ℂ)) : Cardinal.mk s = Cardinal.mk ℂ :=
  (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    Cardinal.mk_le_aleph0 (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm

private theorem w538953 (K : Subfield ℂ) [Countable K] (ι : K →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ y : K, σ y = ι y := by
  let e₀ : K ≃+* ι.fieldRange := ι.rangeRestrictFieldEquiv
  have : Countable ι.fieldRange := e₀.surjective.countable
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  obtain ⟨s', hs'⟩ := exists_isTranscendenceBasis ι.fieldRange ℂ
  obtain ⟨f⟩ := Cardinal.eq.1 ((w180595 hs).trans
    (w180595 hs').symm)
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs'
  let e : Algebra.adjoin K (Set.range ((↑) : s → ℂ)) ≃+*
      Algebra.adjoin ι.fieldRange (Set.range ((↑) : s' → ℂ)) :=
    hs.1.aevalEquiv.symm.toRingEquiv.trans <| (MvPolynomial.renameEquiv K f).toRingEquiv.trans <|
      (MvPolynomial.mapEquiv s' e₀).trans hs'.1.aevalEquiv.toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun y => ?_⟩
  have he : e (algebraMap K _ y) = algebraMap ι.fieldRange _ (e₀ y) := by
    simp only [e, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes,
      MvPolynomial.mapEquiv_apply, MvPolynomial.algebraMap_eq, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_C, MvPolynomial.map_C]
    exact hs'.1.aevalEquiv.commutes (e₀ y)
  have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e (algebraMap K _ y)
  rw [he] at h
  exact h

private theorem w629734 (K : Subfield ℂ) [Countable K] (r : ℕ) :
    ∃ t : Fin r → ℂ, AlgebraicIndependent K t := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  have hs' : Cardinal.mk s = Cardinal.continuum :=
    (w180595 hs).trans Cardinal.mk_complex
  have : Infinite s := Cardinal.infinite_iff.2 (hs' ▸ le_of_lt Cardinal.aleph0_lt_continuum)
  obtain ⟨g⟩ : Nonempty (Fin r ↪ s) := ⟨Fin.valEmbedding.trans (Infinite.natEmbedding s)⟩
  exact ⟨_, hs.1.comp _ g.injective⟩

theorem w810138.F.w094303 : w810138.F.w781405 := by
  intro L hL
  exact ⟨w538953 L, w629734 L⟩
