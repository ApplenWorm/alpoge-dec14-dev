import P.M35447
import P.M95074
import P.M89695

noncomputable section

namespace w439130.w902588.w647378

open MvPolynomial w453216

theorem w504682 : w849706 := by
  intro ι κ _ _ f p hp
  let R := MvPolynomial ι ℂ
  let m : Ideal R := RingHom.ker (MvPolynomial.eval p)
  have hm : m.IsPrime := RingHom.ker_isPrime _
  have hsub : Set.range f ⊆ m := by
    rintro _ ⟨l, rfl⟩
    exact hp l
  let I : Ideal R := Ideal.span (Set.range f)
  have hIm : I ≤ m := Ideal.span_le.2 hsub
  have h1 := w895314 p
  have h2 := Ideal.height_le_height_add_encard_of_subset (Set.range f) hsub
  have h3 : (Set.range f).encard ≤ Fintype.card κ := by
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast Finset.card_image_le
  have hmb : (m.map (Ideal.Quotient.mk I)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hIm
  have h4 : ((Fintype.card ι - Fintype.card κ : ℕ) : ℕ∞) ≤
      Order.height (⟨m.map (Ideal.Quotient.mk I), hmb⟩ : PrimeSpectrum (R ⧸ I)) := by
    rw [← PrimeSpectrum.height_eq_orderHeight, ENat.natCast_sub, tsub_le_iff_right]
    exact h1.trans (h2.trans (add_le_add le_rfl h3))
  obtain ⟨q, w410665, w470464⟩ := Order.exists_series_of_le_height _ h4
  have hP : q.head.asIdeal.IsPrime := q.head.isPrime
  let A := (R ⧸ I) ⧸ q.head.asIdeal
  let K := FractionRing A
  let Ω := AlgebraicClosure K
  let x : ι → Ω := fun i => algebraMap A Ω (Ideal.Quotient.mk _ (Ideal.Quotient.mk I (X i)))
  let ψ : R →ₐ[ℂ] Ω := (IsScalarTower.toAlgHom ℂ A Ω).comp
    ((Ideal.Quotient.mkₐ ℂ q.head.asIdeal).comp (Ideal.Quotient.mkₐ ℂ I))
  have hψ : MvPolynomial.aeval x = ψ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [x, ψ]
  have hinj : Function.Injective (algebraMap A Ω) := by
    rw [IsScalarTower.algebraMap_eq A K Ω]
    exact (algebraMap K Ω).injective.comp (IsFractionRing.injective A K)
  have w062960 : ∀ h : R, algebraMap A Ω (Ideal.Quotient.mk _ (Ideal.Quotient.mk I h)) =
      MvPolynomial.aeval x h := by
    intro h
    rw [hψ]
    simp [ψ]
  let L := IntermediateField.adjoin ℂ (Set.range x)
  have hmem : ∀ a : A, algebraMap A Ω a ∈ L := by
    intro a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [w062960]
    apply IntermediateField.algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨h, rfl⟩
  let ρ : A →+* L := (algebraMap A Ω).codRestrict L hmem
  have hρ : Function.Injective ρ := fun a b hab => hinj (congrArg Subtype.val hab)
  let σ : K →+* L := IsFractionRing.lift hρ
  let _ : Algebra K L := σ.toAlgebra
  have : IsScalarTower K L Ω := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    refine IsLocalization.ringHom_ext (nonZeroDivisors A) ?_
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
    change _ = ((σ (algebraMap A K a) : L) : Ω)
    rw [IsFractionRing.lift_algebraMap]
    rfl
  have halg : Algebra.IsAlgebraic L Ω :=
    ⟨fun ω => (Algebra.IsAlgebraic.isAlgebraic (R := K) ω).tower_top L⟩
  have w067769 : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) Ω :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp halg
  have hlt : Algebra.trdeg ℂ Ω < Cardinal.aleph0 :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Set.range x)).trans_lt
      (Cardinal.lt_aleph0_of_finite _)
  have w592256 : Algebra.trdeg ℂ Ω = ((Algebra.trdeg ℂ Ω).toNat : Cardinal) :=
    (Cardinal.cast_toNat_of_lt_aleph0 hlt).symm
  have : Algebra.FiniteType ℂ (R ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ I) (Ideal.Quotient.mkₐ_surjective ℂ I)
  have hlen := w944806 (k := ℂ) q (IsScalarTower.toAlgHom ℂ A Ω) hinj
  rw [w592256, w470464] at hlen
  have hlen' : Fintype.card ι - Fintype.card κ ≤ (Algebra.trdeg ℂ Ω).toNat := by
    exact_mod_cast hlen
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, x, (Algebra.trdeg ℂ Ω).toNat,
    fun l => ?_, fun h hh => ?_, halg, w592256, by omega⟩
  · have h0 : Ideal.Quotient.mk I (f l) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨l, rfl⟩)
    rw [← w062960, h0, map_zero, map_zero]
  · rw [← w062960, ← (algebraMap A Ω).map_zero] at hh
    have h0 := Ideal.Quotient.eq_zero_iff_mem.1 (hinj hh)
    have hle := (PrimeSpectrum.asIdeal_le_asIdeal _ _).2 q.head_le_last
    rw [w410665] at hle
    have h5 := (Ideal.mem_quotient_iff_mem hIm).1 (hle h0)
    exact RingHom.mem_ker.1 h5

end w439130.w902588.w647378
