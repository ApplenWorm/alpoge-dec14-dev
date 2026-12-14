import P.M55803

noncomputable section

namespace w439130.w824234.w213464

open MvPolynomial

theorem w539134 {K : Subfield ℂ} [Countable K] {s : Set ℂ}
    (hs : IsTranscendenceBasis K ((↑) : s → ℂ)) : Cardinal.mk s = Cardinal.mk ℂ :=
  (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    Cardinal.mk_le_aleph0 (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm

theorem w538953 (K : Subfield ℂ) [Countable K] (ι : K →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ y : K, σ y = ι y := by
  let e₀ : K ≃+* ι.fieldRange := ι.rangeRestrictFieldEquiv
  have : Countable ι.fieldRange := e₀.surjective.countable
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  obtain ⟨s', hs'⟩ := exists_isTranscendenceBasis ι.fieldRange ℂ
  obtain ⟨f⟩ := Cardinal.eq.1 ((w539134 hs).trans
    (w539134 hs').symm)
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

theorem w965653 {K : Type} [Field K] [Countable K] (k₁ k₂ : K →+* ℂ) :
    ∃ σ : ℂ →+* ℂ, ∀ y, σ (k₁ y) = k₂ y := by
  let e := k₁.rangeRestrictFieldEquiv
  have : Countable k₁.fieldRange := e.surjective.countable
  obtain ⟨σ, hσ⟩ := w538953 k₁.fieldRange (k₂.comp e.symm.toRingHom)
  refine ⟨σ.toRingHom, fun y => ?_⟩
  have h := hσ (e y)
  simp only [RingHom.rangeRestrictFieldEquiv_apply_coe, RingHom.coe_comp, Function.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, e] at h
  exact h

theorem w611405 (K : Type) [Field K] [CharZero K] [Countable K] :
    Nonempty (K →+* ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  obtain ⟨s', hs'⟩ := exists_isTranscendenceBasis ℚ ℂ
  have h' : Cardinal.mk s' = Cardinal.mk ℂ :=
    (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs'
      Cardinal.mk_le_aleph0 (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm
  have hle : Cardinal.mk s ≤ Cardinal.mk s' := by
    rw [h', Cardinal.mk_complex]
    exact Cardinal.mk_le_aleph0.trans Cardinal.aleph0_lt_continuum.le
  obtain ⟨g⟩ := (Cardinal.le_def _ _).1 hle
  let e : MvPolynomial s ℚ ≃ₐ[ℚ] Algebra.adjoin ℚ (Set.range ((↑) : s → K)) := hs.1.aevalEquiv
  let ψ : Algebra.adjoin ℚ (Set.range ((↑) : s → K)) →+* ℂ :=
    (MvPolynomial.aeval fun i => ((g i : s') : ℂ)).toRingHom.comp e.symm.toRingEquiv.toRingHom
  have h₁ : Function.Injective
      (MvPolynomial.aeval fun i => ((g i : s') : ℂ) : MvPolynomial s ℚ →ₐ[ℚ] ℂ) :=
    hs'.1.comp _ g.injective
  have hψ : Function.Injective ψ := h₁.comp e.symm.injective
  let _ : Algebra (Algebra.adjoin ℚ (Set.range ((↑) : s → K))) ℂ := ψ.toAlgebra
  have : Module.IsTorsionFree (Algebra.adjoin ℚ (Set.range ((↑) : s → K))) ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hψ
  have := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : K →ₐ[Algebra.adjoin ℚ (Set.range ((↑) : s → K))] ℂ).toRingHom⟩

theorem w814046 {ι : Type} [Countable ι] (P : Ideal (MvPolynomial ι ℚ)) [P.IsPrime] :
    ∃ z : ι → ℂ, ∀ f, aeval z f = 0 ↔ f ∈ P := by
  have : Countable (MvPolynomial ι ℚ) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  have : Countable (MvPolynomial ι ℚ ⧸ P) := Ideal.Quotient.mk_surjective.countable
  have : Countable (FractionRing (MvPolynomial ι ℚ ⧸ P)) :=
    (IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial ι ℚ ⧸ P))).countable
  have : CharZero (MvPolynomial ι ℚ ⧸ P) :=
    charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  have : CharZero (FractionRing (MvPolynomial ι ℚ ⧸ P)) :=
    charZero_of_injective_algebraMap
      (IsFractionRing.injective (MvPolynomial ι ℚ ⧸ P) (FractionRing (MvPolynomial ι ℚ ⧸ P)))
  obtain ⟨e⟩ := w611405 (FractionRing (MvPolynomial ι ℚ ⧸ P))
  let j : MvPolynomial ι ℚ →+* ℂ :=
    (e.comp (algebraMap _ (FractionRing (MvPolynomial ι ℚ ⧸ P)))).comp (Ideal.Quotient.mk P)
  have hj : (aeval fun i => j (X i)).toRingHom = j :=
    MvPolynomial.ringHom_ext (fun r => DFunLike.congr_fun
      (RingHom.ext_rat ((aeval fun i => j (X i)).toRingHom.comp C) (j.comp C)) r) fun i => by simp
  refine ⟨fun i => j (X i), fun f => ?_⟩
  change (aeval fun i => j (X i)).toRingHom f = 0 ↔ _
  rw [hj]
  simp [j, map_eq_zero_iff _ e.injective, Ideal.Quotient.eq_zero_iff_mem]

theorem w667823 {A : Type} [CommRing A] [Countable A] (f g : A →+* ℂ)
    (h : RingHom.ker f = RingHom.ker g) : ∃ σ : ℂ →+* ℂ, ∀ a, σ (f a) = g a := by
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have : Countable (A ⧸ RingHom.ker f) :=
    (Ideal.Quotient.mk_surjective (I := RingHom.ker f)).countable
  have : Countable (FractionRing (A ⧸ RingHom.ker f)) :=
    (IsLocalization.mk'_surjective (nonZeroDivisors (A ⧸ RingHom.ker f))).countable
  let j₂ : A ⧸ RingHom.ker f →+* ℂ := (RingHom.kerLift g).comp (Ideal.quotEquivOfEq (R := A) h).toRingHom
  have hj₂ : Function.Injective j₂ :=
    (RingHom.kerLift_injective g).comp (Ideal.quotEquivOfEq (R := A) h).injective
  obtain ⟨σ, hσ⟩ := w965653
    (IsFractionRing.lift (K := FractionRing (A ⧸ RingHom.ker f)) (RingHom.kerLift_injective f))
    (IsFractionRing.lift (K := FractionRing (A ⧸ RingHom.ker f)) hj₂)
  refine ⟨σ, fun a => ?_⟩
  have h := hσ (algebraMap _ (FractionRing (A ⧸ RingHom.ker f)) (Ideal.Quotient.mk (RingHom.ker f) a))
  simpa [IsFractionRing.lift_algebraMap, j₂] using h

end w439130.w824234.w213464
