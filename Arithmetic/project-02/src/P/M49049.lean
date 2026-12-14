module
public import P.M26425

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

section

attribute [-instance] w596018.v398430

private noncomputable def w741714 (i j : Fin 2) : Away w765699 (X i) :=
  Away.mk w765699 (w274989 i) 1 (X j) (by simpa using w274989 j)

private noncomputable def w772165 (i : Fin 2) : ℚ →+* Away w765699 (X i) :=
  (algebraMap (w765699 0) (Away w765699 (X i))).comp (algebraMap ℚ (w765699 0))

private noncomputable def w475952 (i : Fin 2) : Polynomial ℚ →+* Away w765699 (X i) :=
  Polynomial.eval₂RingHom (w772165 i) (w741714 i (i + 1))

private noncomputable def w295700 (i : Fin 2) : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
  eval₂Hom Polynomial.C fun k ↦ if k = i then 1 else Polynomial.X

private noncomputable def w710073 (i : Fin 2) :
    Localization.Away (X i : MvPolynomial (Fin 2) ℚ) →+* Polynomial ℚ :=
  IsLocalization.Away.lift (X i) (g := w295700 i) (by simp [w295700])

private lemma w863819 (i : Fin 2) (p : Polynomial ℚ) :
    w710073 i (algebraMap _ _ (w475952 i p)) = p := by
  have key : (w710073 i).comp ((algebraMap (Away w765699 (X i))
      (Localization.Away (X i : MvPolynomial (Fin 2) ℚ))).comp (w475952 i)) =
      RingHom.id _ := by
    refine Polynomial.ringHom_ext' (RingHom.ext_rat _ _) ?_
    have h := IsLocalization.mk'_spec (Localization.Away (X i : MvPolynomial (Fin 2) ℚ))
      (X (i + 1)) (⟨X i ^ 1, 1, rfl⟩ : Submonoid.powers (X i : MvPolynomial (Fin 2) ℚ))
    have h2 := congrArg (w710073 i) h
    simp only [map_mul, w710073, IsLocalization.Away.lift_eq] at h2
    simp only [RingHom.coe_comp, Function.comp_apply, w475952, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, HomogeneousLocalization.algebraMap_apply, w741714, Away.val_mk,
      Localization.mk_eq_mk', RingHom.id_apply, w710073]
    fin_cases i <;> simpa [w295700] using h2
  exact RingHom.congr_fun key p

private lemma w198050 (i : Fin 2) : Function.Injective (w475952 i) :=
  Function.LeftInverse.injective (g := fun y ↦ w710073 i (algebraMap _ _ y))
    (w863819 i)

private lemma w401846 (r : w765699 0) :
    r = algebraMap ℚ (w765699 0) ((r : MvPolynomial (Fin 2) ℚ).coeff 0) := by
  apply Subtype.ext
  have h : (r : MvPolynomial (Fin 2) ℚ).totalDegree = 0 :=
    (totalDegree_zero_iff_isHomogeneous _).2 r.2
  rw [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]
  exact totalDegree_eq_zero_iff_eq_C.1 h

private lemma w914885 :
    Algebra.adjoin (w765699 0) (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℚ)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun p ↦ ?_
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : (C c : MvPolynomial (Fin 2) ℚ) ∈ w765699 0 := isHomogeneous_C _ c
    exact Subalgebra.algebraMap_mem _ (⟨C c, hc⟩ : w765699 0)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p n hp => exact mul_mem hp (Algebra.subset_adjoin ⟨n, rfl⟩)

private lemma w622561 (i j : Fin 2) (hij : i ≠ j) (a : ℕ) (w465623 : Fin 2 → ℕ)
    (hai : ∑ k, w465623 k • 1 = a • 1) (hmem : (∏ k, X k ^ w465623 k : MvPolynomial (Fin 2) ℚ) ∈
      w765699 (a • 1)) :
    Away.mk w765699 (w274989 i) a (∏ k, X k ^ w465623 k) hmem =
      w741714 i j ^ w465623 j := by
  apply val_injective
  simp only [Fin.sum_univ_two, smul_eq_mul, mul_one] at hai
  rw [val_pow, w741714, Away.val_mk, Away.val_mk, Localization.mk_pow,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Fin.prod_univ_two, OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, pow_one]
  subst hai
  fin_cases i <;> fin_cases j <;> simp_all <;> ring

private lemma w869386 (i : Fin 2) : Function.Surjective (w475952 i) := by
  intro x
  have hij : i ≠ i + 1 := by fin_cases i <;> decide
  have htop := Away.adjoin_mk_prod_pow_eq_top (w274989 i) (Fin 2) X
    w914885 (fun _ ↦ 1) w274989
  have hx : x ∈ Algebra.adjoin (w765699 0) _ := htop ▸ Algebra.mem_top
  change x ∈ (w475952 i).range
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, w465623, hai, _, rfl⟩ := hy
    rw [w622561 i (i + 1) hij a w465623 hai]
    exact ⟨Polynomial.X ^ w465623 (i + 1), by simp [w475952]⟩
  | algebraMap r =>
    rw [w401846 r]
    exact ⟨Polynomial.C ((r : MvPolynomial (Fin 2) ℚ).coeff 0), by simp [w475952, w772165]⟩
  | add y z _ _ hy hz => exact add_mem hy hz
  | mul y z _ _ hy hz => exact mul_mem hy hz

private noncomputable def w023698 (i : Fin 2) : Polynomial ℚ ≃+* Away w765699 (X i) :=
  RingEquiv.ofBijective (w475952 i) ⟨w198050 i, w869386 i⟩

private noncomputable def w757807 (i : Fin 2) :
    Away w765699 (X i) →+* w256029.functionField :=
  haveI := w819591 i
  (w256029.germToFunctionField (w702092 i)).hom.comp
    (Proj.awayToSection w765699 (X i)).hom

private lemma w759404 : w097255 = w757807 0 (w741714 0 1) := rfl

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

private lemma w324411 : Nonempty (Proj.basicOpen w765699 (X 0 * X 1)) := by
  have hf := SetLike.mul_mem_graded (w274989 0) (w274989 1)
  have := w361509 (mul_ne_zero (X_ne_zero (R := ℚ) (0 : Fin 2)) (X_ne_zero 1))
  have hU := Proj.isAffineOpen_basicOpen w765699 _ hf (by norm_num)
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Away w765699 (X 0 * X 1))) := inferInstance
  exact ⟨⟨_, w993875 hU
    (PrimeSpectrum.comap (Proj.basicOpenIsoAway w765699 _ hf (by norm_num)).inv.hom q)⟩⟩

private lemma w678270 (i : Fin 2)
    {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ w765699 1) (hx : X 0 * X 1 = X i * g)
    (a : Away w765699 (X i)) :
    haveI := w324411
    w757807 i a = w256029.germToFunctionField (Proj.basicOpen w765699 (X 0 * X 1))
      (Proj.awayToSection w765699 (X 0 * X 1) (awayMap w765699 hg hx a)) := by
  have h := congrArg (fun φ ↦ φ.hom a) (Proj.awayMap_awayToSection w765699 hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h
  simp only [w757807, RingHom.coe_comp, Function.comp_apply]
  rw [h]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

private lemma w050507 :
    awayMap w765699 (w274989 1) (x := X 0 * X 1) rfl (w741714 0 1) *
      awayMap w765699 (w274989 0) (x := X 0 * X 1) (mul_comm _ _)
        (w741714 1 0) = 1 := by
  apply val_injective
  rw [val_mul, w741714, w741714, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma w779259 : w097255⁻¹ = w757807 1 (w741714 1 0) := by
  have := w324411
  rw [w759404]
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [w678270 0 (w274989 1) rfl,
    w678270 1 (w274989 0) (mul_comm _ _), ← map_mul, ← map_mul,
    w050507, map_one, map_one]

private lemma w824327 (b : Fin 2) :
    w757807 b (w741714 b (b + 1)) = w793116 (b + 1) / w793116 b := by
  fin_cases b
  · change w757807 0 (w741714 0 1) = w793116 1 / w793116 0
    simp [w793116, w759404]
  · change w757807 1 (w741714 1 0) = w793116 0 / w793116 1
    simp [w793116, ← w779259]

theorem w283390 : w552871 := by
  intro b
  have := w819591 b
  let iso := Proj.basicOpenIsoAway w765699 (X b) (w274989 b) one_pos
  refine ⟨iso.commRingCatIsoToRingEquiv.symm.trans (w023698 b).symm, fun x hx ↦ ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := w256029) hx, ← w824327]
  simp only [RingEquiv.symm_trans_apply, RingEquiv.symm_symm, w023698,
    RingEquiv.ofBijective_apply, w475952, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  rfl

end

end w439130.V.w052580
