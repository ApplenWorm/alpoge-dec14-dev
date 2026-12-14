module
public import P.M99097

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev w457230 (i : Fin 2) : Type :=
  Away w765699 (X i : MvPolynomial (Fin 2) ℚ)

private abbrev w909000 (i : Fin 2) : Type :=
  Localization (Submonoid.powers (X i : MvPolynomial (Fin 2) ℚ))

private noncomputable abbrev w233699 (i : Fin 2) : ℚ →+* w457230 i :=
  (algebraMap (w765699 0) (w457230 i)).comp (algebraMap ℚ (w765699 0))

private noncomputable def w741714 (i j : Fin 2) : w457230 i :=
  Away.mk w765699 (w274989 i) 1 (X j) (by simpa using w274989 j)

private noncomputable def w617463 (i j : Fin 2) : MvPolynomial (Fin 1) ℚ →+* w457230 i :=
  eval₂Hom (w233699 i) fun _ ↦ w741714 i j

private noncomputable def w708965 (i : Fin 2) :
    MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 1) ℚ :=
  eval₂Hom C fun k ↦ if k = i then 1 else X 0

private noncomputable def w927245 (i : Fin 2) :
    w909000 i →+* MvPolynomial (Fin 1) ℚ :=
  IsLocalization.Away.lift (X i) (g := w708965 i) (by simp [w708965])

private lemma w493119 (i : Fin 2) (a : MvPolynomial (Fin 2) ℚ) :
    w927245 i (algebraMap _ (w909000 i) a) = w708965 i a :=
  IsLocalization.Away.lift_eq _ _ _

private lemma w033716 (i : Fin 2) (c : ℚ) :
    (w233699 i c).val = algebraMap (MvPolynomial (Fin 2) ℚ) (w909000 i) (C c) := by
  rfl

private lemma w685313 (i j : Fin 2) :
    (w741714 i j).val * algebraMap (MvPolynomial (Fin 2) ℚ) (w909000 i) (X i) =
      algebraMap (MvPolynomial (Fin 2) ℚ) (w909000 i) (X j) := by
  rw [w741714, Away.val_mk, Localization.mk_eq_mk']
  convert IsLocalization.mk'_spec (w909000 i) (X j : MvPolynomial (Fin 2) ℚ) _
    using 3
  simp

private lemma w923646 {i j : Fin 2} (hij : j ≠ i) (m : Fin 2 →₀ ℕ) (c : ℚ) :
    monomial m c = C c * X i ^ m i * X j ^ m j := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp; ring)

private lemma w516809 {i j : Fin 2} (hij : j ≠ i) {n : ℕ} {m : Fin 2 →₀ ℕ}
    (h : m 0 + m 1 = n) : m i + m j = n := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp at h ⊢; omega)

private lemma w999796 {i j : Fin 2} (hij : j ≠ i) :
    ((w927245 i).comp (algebraMap (w457230 i) (w909000 i))).comp (w617463 i j) =
      RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact RingHom.congr_fun (Subsingleton.elim (α := ℚ →+* MvPolynomial (Fin 1) ℚ)
      ((((w927245 i).comp (algebraMap _ _)).comp (w617463 i j)).comp C)
      ((RingHom.id _).comp C)) c
  · intro k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have h := congr(w927245 i $(w685313 i j))
    rw [map_mul, w493119, w493119] at h
    simpa [w617463, w708965, hij] using h

private lemma w443705 {i j : Fin 2} (hij : j ≠ i) :
    Function.Surjective (w617463 i j) := by
  intro x
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective w765699 (w274989 i) x
  refine ⟨∑ m ∈ a.support, C (a.coeff m) * X 0 ^ m j, val_injective _ ?_⟩
  have hunit : IsUnit (algebraMap (MvPolynomial (Fin 2) ℚ) (w909000 i) (X i ^ n)) :=
    IsLocalization.map_units (w909000 i) (⟨X i ^ n, n, rfl⟩ : Submonoid.powers _)
  rw [← hunit.mul_left_inj]
  have w062960 : (Away.mk w765699 (w274989 i) n a ha).val *
      algebraMap (MvPolynomial (Fin 2) ℚ) (w909000 i) (X i ^ n) =
        algebraMap _ _ a := by
    rw [Away.val_mk, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  rw [w062960, ← HomogeneousLocalization.algebraMap_apply]
  conv_rhs => rw [← a.support_sum_monomial_coeff]
  rw [map_sum, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have w795580 : m i + m j = n := by
    refine w516809 hij ?_
    have := ha (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  rw [w923646 hij, ← w795580, pow_add]
  simp only [map_mul, map_pow, w617463, eval₂Hom_C, eval₂Hom_X',
    HomogeneousLocalization.algebraMap_apply, w033716]
  rw [← w685313 i j]
  ring

private lemma w676152 (i : Fin 2) :
    (w233699 i).IsStandardSmoothOfRelativeDimension 1 := by
  let := (w233699 i).toAlgebra
  have hij : i.rev ≠ i := by fin_cases i <;> decide
  have hinj : Function.Injective (w617463 i i.rev) := by
    intro a b h
    have ha := RingHom.congr_fun (w999796 hij) a
    have hb := RingHom.congr_fun (w999796 hij) b
    simp only [RingHom.comp_apply, RingHom.id_apply] at ha hb
    rw [← ha, ← hb, h]
  let e : MvPolynomial (Fin 1) ℚ ≃ₐ[ℚ] w457230 i :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective (w617463 i i.rev)
      ⟨hinj, w443705 hij⟩) fun c ↦ by
        change w617463 i i.rev (C c) = w233699 i c
        rw [w617463, eval₂Hom_C]
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1) e

private lemma w639193 : ⨆ i, w702092 i = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  intro x hx
  have h0 : x.coeff 0 = 0 := by
    have h : homogeneousComponent 0 x = 0 := by
      have h' := (HomogeneousIdeal.mem_irrelevant_iff w765699 x).mp hx
      rw [GradedRing.proj_apply] at h'
      rw [← decomposition.decompose'_apply]
      exact h'
    rwa [homogeneousComponent_zero, C_eq_zero] at h
  rw [← Set.image_univ, mem_ideal_span_X_image]
  intro m hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp hm) h0
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hm0
  exact ⟨k, Set.mem_univ _, hk⟩

theorem w933977 : w340266 := by
  unfold w340266 w746685
  have hloc : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{0} 1) := hloc.1
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension.{0} 1) _
    w639193]
  intro i
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension.{0} 1)
    (Proj.basicOpenIsoSpec w765699 (X i) (w274989 i) one_pos).inv,
    ← Category.assoc, ← Category.assoc, Proj.basicOpenIsoSpec_inv_ι, Proj.awayι_toSpecZero,
    ← Spec.map_comp, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{0} 1)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (w676152 i)

end w439130.V.w052580
