module
public import P.M26425

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

attribute [-instance] w596018.v398430
attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable abbrev w819850 : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0)

private lemma w874259 : w819850 ∈ w765699 (3 • 1) := by
  have h0 := w274989 0
  have h1 := w274989 1
  have := SetLike.mul_mem_graded (SetLike.mul_mem_graded h0 h1) (Submodule.sub_mem _ h1 h0)
  simpa using this

private lemma w993875 {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

private lemma w361509 {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) :
    Nontrivial (Away w765699 f) := by
  have := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h' := congrArg HomogeneousLocalization.val h
  rw [val_zero, val_one] at h'
  exact zero_ne_one h'

private lemma w533688 {f : MvPolynomial (Fin 2) ℚ} {m : ℕ} (hf : f ∈ w765699 m)
    (hm : 0 < m) (w029106 : f ≠ 0) : Nonempty (Proj.basicOpen w765699 f) := by
  have := w361509 w029106
  have hU := Proj.isAffineOpen_basicOpen w765699 f hf hm
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Away w765699 f)) := inferInstance
  exact ⟨⟨_, w993875 hU
    (PrimeSpectrum.comap (Proj.basicOpenIsoAway w765699 f hf hm).inv.hom q)⟩⟩

private noncomputable def w757807 (i : Fin 2) :
    Away w765699 (MvPolynomial.X i) →+* w256029.functionField :=
  haveI : Nonempty (w702092 i) := w819591 i
  (w256029.germToFunctionField (w702092 i)).hom.comp
    (Proj.awayToSection w765699 (MvPolynomial.X i)).hom

private noncomputable def w741714 (i j : Fin 2) : Away w765699 (MvPolynomial.X i) :=
  Away.mk w765699 (w274989 i) 1 (MvPolynomial.X j)
    (by simpa using w274989 j)

private noncomputable def w207131 (i : Fin 2) : Away w765699 (MvPolynomial.X i) :=
  Away.mk w765699 (w274989 i) 3 w819850 w874259

private lemma w759404 : w097255 = w757807 0 (w741714 0 1) := rfl

private lemma w353829 (i : Fin 2) : w741714 i i = 1 := by
  apply val_injective
  rw [w741714, Away.val_mk, val_one, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp⟩

private lemma w499227 (i : Fin 2) :
    w207131 i + w741714 i 0 * w741714 i 1 * w741714 i 0 =
      w741714 i 0 * w741714 i 1 * w741714 i 1 := by
  apply val_injective
  simp only [val_add, val_mul, w207131, w741714, Away.val_mk, Localization.mk_mul,
    Localization.add_mk]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma w324411 :
    Nonempty (Proj.basicOpen w765699 (MvPolynomial.X 0 * MvPolynomial.X 1)) :=
  w533688 (SetLike.mul_mem_graded (w274989 0) (w274989 1))
    (by norm_num) (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))

private lemma w678270 (i : Fin 2) {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ w765699 1)
    (hx : MvPolynomial.X 0 * MvPolynomial.X 1 = MvPolynomial.X i * g)
    (a : Away w765699 (MvPolynomial.X i)) :
    haveI := w324411
    w757807 i a = w256029.germToFunctionField
      (Proj.basicOpen w765699 (MvPolynomial.X 0 * MvPolynomial.X 1))
      (Proj.awayToSection w765699 (MvPolynomial.X 0 * MvPolynomial.X 1)
        (awayMap w765699 hg hx a)) := by
  have h := congrArg (fun φ ↦ φ.hom a) (Proj.awayMap_awayToSection w765699 hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h
  simp only [w757807, RingHom.coe_comp, Function.comp_apply]
  rw [h]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

private lemma w050507 :
    awayMap w765699 (w274989 1) (x := MvPolynomial.X 0 * MvPolynomial.X 1) rfl
        (w741714 0 1) *
      awayMap w765699 (w274989 0) (x := MvPolynomial.X 0 * MvPolynomial.X 1)
        (mul_comm _ _) (w741714 1 0) = 1 := by
  apply val_injective
  rw [val_mul, w741714, w741714, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma w699495 :
    w757807 0 (w741714 0 1) * w757807 1 (w741714 1 0) = 1 := by
  have := w324411
  rw [w678270 0 (w274989 1) rfl,
    w678270 1 (w274989 0) (mul_comm _ _), ← map_mul, ← map_mul,
    w050507, map_one, map_one]

private lemma w779259 : w097255⁻¹ = w757807 1 (w741714 1 0) := by
  rw [w759404]
  exact (eq_inv_of_mul_eq_one_right w699495).symm

private lemma w595885 (f : Fin 2 → w256029.functionField) :
    @MvPolynomial.aeval ℚ w256029.functionField (Fin 2) _ _ w278752 f
        (w356589.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  let _ : Algebra ℚ w256029.functionField := w278752
  simp [w356589]

private lemma w144300 :
    @Eq w256029.functionField (w673851 0) (w097255 * (w097255 - 1)) := by
  refine (w595885
    (fun i ↦ w793116 i / w793116 0)).trans ?_
  simp [w793116]

private lemma w246526 :
    @Eq w256029.functionField (w673851 1) (w097255⁻¹ * (1 - w097255⁻¹)) := by
  have ht : (w097255 : w256029.functionField) ≠ 0 := w370215
  refine (w595885
    (fun i ↦ w793116 i / w793116 1)).trans ?_
  simp [w793116, div_self ht]

private lemma w622084 :
    w757807 0 (w207131 0) = w673851 0 := by
  refine Eq.trans ?_ w144300.symm
  have h := congrArg (w757807 0) (w499227 0)
  simp only [map_add, map_mul, w353829, map_one, ← w759404] at h
  rw [eq_sub_of_add_eq h]
  ring

private lemma w212241 :
    w757807 1 (w207131 1) = w673851 1 := by
  refine Eq.trans ?_ w246526.symm
  have h := congrArg (w757807 1) (w499227 1)
  simp only [map_add, map_mul, w353829, map_one, ← w779259] at h
  rw [eq_sub_of_add_eq h]
  ring

private lemma w196590 (b : Fin 2) :
    w757807 b (w207131 b) = w673851 b := by
  fin_cases b
  exacts [w622084, w212241]

private lemma w674829 (i : Fin 2) (x : w256029)
    (hx : x ∈ w702092 i) (a : Away w765699 (MvPolynomial.X i)) :
    algebraMap (w256029.presheaf.stalk x) w256029.functionField
      (w256029.presheaf.germ (w702092 i) x hx
        (Proj.awayToSection w765699 (MvPolynomial.X i) a)) = w757807 i a := by
  have : Nonempty (w702092 i) := w819591 i
  exact Scheme.algebraMap_germ_eq_germToFunctionField (X := w256029) hx _

private def w402457 (x : w256029) : ProjectiveSpectrum w765699 := x

private instance w556521 (x : ProjectiveSpectrum w765699) :
    x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

private lemma w500966 (i : Fin 2) (x : w256029) (hx : x ∈ w702092 i) {n : ℕ}
    {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ w765699 (n • 1)) :
    IsUnit (w256029.presheaf.germ (w702092 i) x hx
      (Proj.awayToSection w765699 (MvPolynomial.X i)
        (Away.mk w765699 (w274989 i) n g hg))) ↔
      g ∉ (w402457 x).asHomogeneousIdeal := by
  have hxi : MvPolynomial.X i ∈ (w402457 x).asHomogeneousIdeal.toIdeal.primeCompl := hx
  have hs : Proj.stalkIso' w765699 (w402457 x)
      (w256029.presheaf.germ (w702092 i) x hx
        (Proj.awayToSection w765699 (MvPolynomial.X i)
          (Away.mk w765699 (w274989 i) n g hg))) =
      mapId w765699 (Submonoid.powers_le.mpr hxi)
        (Away.mk w765699 (w274989 i) n g hg) :=
    Proj.stalkIso'_germ w765699 _ (w402457 x) hx _
  have h2 : (mapId w765699 (Submonoid.powers_le.mpr hxi)
        (Away.mk w765699 (w274989 i) n g hg)).val =
      IsLocalization.mk' (Localization.AtPrime (w402457 x).asHomogeneousIdeal.toIdeal) g
        (⟨MvPolynomial.X i ^ n, Submonoid.pow_mem _ hxi n⟩ :
          (w402457 x).asHomogeneousIdeal.toIdeal.primeCompl) := by
    rw [← Localization.mk_eq_mk']
    rfl
  have w573381 : IsUnit (mapId w765699 (Submonoid.powers_le.mpr hxi)
        (Away.mk w765699 (w274989 i) n g hg)) ↔
      g ∉ (w402457 x).asHomogeneousIdeal := by
    rw [← isUnit_iff_isUnit_val, h2, IsLocalization.AtPrime.isUnit_mk'_iff]
    exact Iff.rfl
  refine (MulEquiv.isUnit_map (Proj.stalkIso' w765699 (w402457 x))).symm.trans ?_
  convert w573381 using 2

private lemma w885105 (x : w256029) :
    x ∈ (w992668 : Set w256029) ↔ w819850 ∈ (w402457 x).asHomogeneousIdeal :=
  (ProjectiveSpectrum.mem_zeroLocus w765699 (w402457 x) {w819850}).trans
    Set.singleton_subset_iff

private lemma w783151 (b : Fin 2) (h : Γ(w256029, w702092 b))
    (w062432 : (Ideal.span {h}).IsRadical)
    (w107972 : ∀ (x : w256029) (hx : x ∈ w702092 b),
      algebraMap _ w256029.functionField
          (w256029.presheaf.germ (w702092 b) x hx h) =
        w673851 b) :
    (w337898 b).2.fromSpec ⁻¹' (w992668 : Set w256029) =
        PrimeSpectrum.zeroLocus {h} ∧
      (Ideal.span {h}).IsRadical ∧
      ∀ (x : w256029) (hx : x ∈ w702092 b),
        algebraMap _ w256029.functionField
            (w256029.presheaf.germ (w702092 b) x hx h) =
          w673851 b := by
  refine ⟨?_, w062432, w107972⟩
  ext q
  have hU : IsAffineOpen (w702092 b) := (w337898 b).2
  have hx : hU.fromSpec q ∈ w702092 b := w993875 hU q
  have w732136 : w256029.presheaf.germ (w702092 b) _ hx h =
      w256029.presheaf.germ (w702092 b) _ hx
        (Proj.awayToSection w765699 (MvPolynomial.X b) (w207131 b)) := by
    apply IsFractionRing.injective (w256029.presheaf.stalk _) w256029.functionField
    rw [w107972, w674829]
    exact (w196590 b).symm
  have hb : hU.fromSpec q ∈ w256029.basicOpen h ↔ h ∉ q.asIdeal := by
    have e := congrArg (fun V : (Spec Γ(w256029, w702092 b)).Opens ↦ q ∈ V)
      (hU.fromSpec_preimage_basicOpen h)
    exact (iff_of_eq e).trans (PrimeSpectrum.mem_basicOpen _ _)
  have hA := (w500966 b _ hx w874259).not_left.symm
  have hG := (iff_of_eq (congrArg (fun z ↦ ¬ IsUnit z) w732136)).symm
  have hT : hU.fromSpec q ∈ (w992668 : Set w256029) ↔ h ∈ q.asIdeal :=
    (w885105 _).trans (hA.trans (hG.trans
      ((Scheme.mem_basicOpen _ _ _ hx).not.symm.trans (hb.not.trans not_not))))
  exact hT.trans ((PrimeSpectrum.mem_zeroLocus _ _).trans Set.singleton_subset_iff).symm

private lemma w893643 :
    (Ideal.span {(Polynomial.X * (Polynomial.X - 1) : Polynomial ℚ)}).IsRadical := by
  refine isRadical_iff_span_singleton.mp (Polynomial.Separable.squarefree ?_).isRadical
  refine Polynomial.separable_X.mul (by simpa using Polynomial.separable_X_sub_C (x := (1 : ℚ)))
    ?_
  simpa using Polynomial.isCoprime_X_sub_C_of_isUnit_sub (R := ℚ) (a := 0) (b := 1)
    (isUnit_iff_ne_zero.mpr (by norm_num))

private lemma w919702 {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {p : S}
    (hp : (Ideal.span {p}).IsRadical) : (Ideal.span {e.symm p}).IsRadical := by
  have h1 := Ideal.IsRadical.comap (f := e) hp
  rwa [← Ideal.map_symm, Ideal.map_span, Set.image_singleton] at h1

theorem w492454 : w913746 := by
  intro w724196
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := w724196 0
    refine ⟨e.symm (Polynomial.X * (Polynomial.X - 1)), w783151 0 _
      (w919702 e w893643) fun x hx ↦ ?_⟩
    refine Eq.trans ?_ w144300.symm
    have hX := he x hx
    simp only [map_mul, map_sub, map_one, hX]
    simp [w793116]
  · obtain ⟨e, he⟩ := w724196 1
    refine ⟨e.symm (Polynomial.X * (1 - Polynomial.X)), w783151 1 _
      (w919702 e ?_) fun x hx ↦ ?_⟩
    · rw [show (Polynomial.X * (1 - Polynomial.X) : Polynomial ℚ) =
          -(Polynomial.X * (Polynomial.X - 1)) by ring, Ideal.span_singleton_neg]
      exact w893643
    refine Eq.trans ?_ w246526.symm
    have hX := he x hx
    simp only [map_mul, map_sub, map_one, hX]
    simp [w793116]

end w439130.V.w052580
