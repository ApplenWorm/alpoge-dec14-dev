module
public import P.M34407

@[expose] public section

noncomputable section
namespace w387988.w430892.w642734
open w439130.V.w618655 MvPolynomial

private def w013380 {Ω ι : Type} [Field Ω] (u v : ι → Ω) (huv : w440010 u v) (hvu : w440010 v u) :
    (aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).range ≃ₐ[ℤ] (aeval v : MvPolynomial ι ℤ →ₐ[ℤ] Ω).range :=
  have w441061 : RingHom.ker (aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).rangeRestrict =
      RingHom.ker (aeval v : MvPolynomial ι ℤ →ₐ[ℤ] Ω).rangeRestrict := by
    ext p
    simp only [RingHom.mem_ker, Subtype.ext_iff, AlgHom.rangeRestrict, AlgHom.coe_codRestrict, ZeroMemClass.coe_zero]
    exact ⟨huv p, hvu p⟩
  (Ideal.quotientKerAlgEquivOfSurjective (AlgHom.rangeRestrict_surjective _)).symm.trans
    ((Ideal.quotientEquivAlgOfEq ℤ w441061).trans
      (Ideal.quotientKerAlgEquivOfSurjective (AlgHom.rangeRestrict_surjective _)))

private theorem w567106 {Ω ι : Type} [Field Ω] (u v : ι → Ω) (huv : w440010 u v)
    (hvu : w440010 v u) (p : MvPolynomial ι ℤ) :
    w013380 u v huv hvu ((aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).rangeRestrict p) =
      (aeval v : MvPolynomial ι ℤ →ₐ[ℤ] Ω).rangeRestrict p := by
  have h : (Ideal.quotientKerAlgEquivOfSurjective (AlgHom.rangeRestrict_surjective
      (aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω))).symm ((aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).rangeRestrict p) =
      Ideal.Quotient.mk _ p :=
    (AlgEquiv.symm_apply_eq _).2 (Ideal.quotientKerAlgEquivOfSurjective_mk _ p).symm
  simp only [w013380, AlgEquiv.trans_apply, h, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

private theorem w917600 {Ω ι : Type} [Field Ω] [CharZero Ω] [Finite ι] (u : ι → Ω) :
    Algebra.trdeg ℤ (aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).range +
      Algebra.trdeg (aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).range Ω = Algebra.trdeg ℤ Ω ∧
    Algebra.trdeg ℤ (aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).range < Cardinal.aleph0 := by
  have : FaithfulSMul (aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).range Ω :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  have : FaithfulSMul ℤ (aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).range :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun m n h =>
      Int.cast_injective (α := Ω) (by simpa using congrArg Subtype.val h)
  have : Algebra.FiniteType ℤ (aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).range :=
    .of_surjective _ (AlgHom.rangeRestrict_surjective _)
  exact ⟨trdeg_add_eq _ _, trdeg_lt_aleph0_of_finiteType⟩

theorem w007338 {Ω ι : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Finite ι]
    (u v : ι → Ω) (huv : w440010 u v) (hvu : w440010 v u) : ∃ s : Ω ≃+* Ω, ∀ i, s (u i) = v i := by
  classical
  set R₁ := (aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).range
  set R₂ := (aeval v : MvPolynomial ι ℤ →ₐ[ℤ] Ω).range
  have : FaithfulSMul R₁ Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  have : FaithfulSMul R₂ Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis R₁ Ω
  obtain ⟨c, hc⟩ := exists_isTranscendenceBasis R₂ Ω
  have hcard : Cardinal.mk b = Cardinal.mk c := by
    obtain ⟨h₁, hfin⟩ := w917600 u
    obtain ⟨h₂, -⟩ := w917600 v
    rw [hb.cardinalMk_eq_trdeg, hc.cardinalMk_eq_trdeg]
    rw [← h₂, ← (w013380 u v huv hvu).trdeg_eq, add_comm, add_comm (Algebra.trdeg ℤ R₁)] at h₁
    exact (Cardinal.add_right_inj_of_lt_aleph0 hfin).1 h₁
  obtain ⟨e⟩ := Cardinal.eq.1 hcard
  let hSR := hb.1.aevalEquiv.symm.toRingEquiv.trans ((renameEquiv R₁ e).toRingEquiv.trans
    ((MvPolynomial.mapEquiv c (w013380 u v huv hvu).toRingEquiv).trans hc.1.aevalEquiv.toRingEquiv))
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hb
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hc
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω hSR, fun i => ?_⟩
  have hu : u i = algebraMap _ Ω (algebraMap R₁ (Algebra.adjoin R₁ (Set.range ((↑) : b → Ω)))
      ((aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).rangeRestrict (X i))) := by simp
  rw [hu, IsAlgClosure.equivOfEquiv_algebraMap]
  simp [hSR, ← MvPolynomial.algebraMap_eq, w567106]

private def w717851 {Ω ι : Type} [Field Ω] [CharZero Ω] (z : ι → Ω) : MvPolynomial ι ℤ →+* gen z :=
  (aeval fun i => (⟨z i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : gen z)).toRingHom

private theorem w599472 {Ω ι : Type} [Field Ω] [CharZero Ω] (z : ι → Ω) (t : Ω)
    (f : MvPolynomial (Option ι) ℤ) :
    aeval (fun o => o.elim t z) f = Polynomial.aeval t ((optionEquivLeft ℤ ι f).map (w717851 z)) := by
  have h : (aeval (fun o : Option ι => o.elim t z) : MvPolynomial (Option ι) ℤ →ₐ[ℤ] Ω).toRingHom =
      (Polynomial.aeval t : Polynomial (gen z) →ₐ[gen z] Ω).toRingHom.comp
        ((Polynomial.mapRingHom (w717851 z)).comp (optionEquivLeft ℤ ι).toRingEquiv.toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun o => ?_
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some, w717851]
  exact DFunLike.congr_fun h f

theorem w468352 {Ω ι : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Finite ι] (z : ι → Ω) (y : Ω)
    (h : ∀ s : Ω ≃+* Ω, (∀ i, s (z i) = z i) → s y = y) : IsAlgebraic (gen z) y := by
  by_contra hy
  have key : ∀ t t' : Ω, ¬ IsAlgebraic (gen z) t →
      w440010 (fun o : Option ι => o.elim t z) (fun o => o.elim t' z) := by
    intro t t' ht f hf
    rw [w599472] at hf ⊢
    have h0 : (optionEquivLeft ℤ ι f).map (w717851 z) = 0 := by
      by_contra w713276
      exact ht ⟨_, w713276, hf⟩
    rw [h0, map_zero]
  have hy1 : ¬ IsAlgebraic (gen z) (y + 1) := fun h1 =>
    hy (by simpa using (h1.isIntegral.sub (isIntegral_one (R := gen z))).isAlgebraic)
  obtain ⟨s, hs⟩ := w007338 (fun o : Option ι => o.elim y z)
    (fun o => o.elim (y + 1) z) (key _ _ hy) (key _ _ hy1)
  have hsy := hs none
  rw [show (none : Option ι).elim y z = y from rfl, h s fun i => hs (some i)] at hsy
  simp at hsy

theorem w520211 {E Ω : Type} [Field E] [CharZero E] [IsAlgClosed E] [Algebra.IsAlgebraic ℚ E] [Field Ω]
    [Algebra E Ω] (s : Ω ≃+* Ω) : ∃ τ : E ≃+* E, ∀ a, s (algebraMap E Ω a) = algebraMap E Ω (τ a) := by
  have hmem : ∀ (t : Ω ≃+* Ω) (a : E), ∃ b, algebraMap E Ω b = t (algebraMap E Ω a) := by
    intro t a
    obtain ⟨p, hp0, hpa⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a
    have w190203 : p.map (algebraMap ℚ E) ≠ 0 := Polynomial.map_ne_zero hp0
    have hx : Polynomial.aeval (t (algebraMap E Ω a)) (p.map (algebraMap ℚ E)) = 0 := by
      have h0 : Polynomial.aeval (algebraMap E Ω a) (p.map (algebraMap ℚ E)) = 0 := by
        rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_map_algebraMap, hpa, map_zero]
      rw [Polynomial.aeval_def] at h0 ⊢
      have h1 := congrArg (t : Ω →+* Ω) h0
      rw [Polynomial.hom_eval₂, map_zero, Polynomial.eval₂_map] at h1
      rw [Polynomial.eval₂_map]
      convert h1 using 2
      · exact Subsingleton.elim _ _
      · rfl
    have hint : IsIntegral E (t (algebraMap E Ω a)) := (show IsAlgebraic E _ from ⟨_, w190203, hx⟩).isIntegral
    exact minpoly.mem_range_of_degree_eq_one E _
      (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint))
  choose g hg using hmem s
  choose g' hg' using hmem s.symm
  have inj := (algebraMap E Ω).injective
  refine ⟨{ toFun := g, invFun := g'
            left_inv := fun a => inj (by rw [hg', hg, RingEquiv.symm_apply_apply])
            right_inv := fun a => inj (by rw [hg, hg', RingEquiv.apply_symm_apply])
            map_mul' := fun a b => inj (by simp only [map_mul, hg])
            map_add' := fun a b => inj (by simp only [map_add, hg]) }, fun a => (hg a).symm⟩

end w387988.w430892.w642734
