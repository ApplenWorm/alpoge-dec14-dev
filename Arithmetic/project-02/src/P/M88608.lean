module
public import P.M99097

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma w993875 {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

private lemma w716761 {X : Scheme.{0}} [IsIntegral X] {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U] (p : PrimeSpectrum Γ(X, U)) (y : X.functionField) :
    w078076 (hU.fromSpec p) y ↔
      ∃ s ∉ p.asIdeal, X.germToFunctionField U s * y ∈ Set.range (X.germToFunctionField U) := by
  have hx : hU.fromSpec p ∈ U := w993875 hU p
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hx⟩
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hx
  have hcomp : ∀ f : Γ(X, U), algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField
      (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) f) = X.germToFunctionField U f :=
    fun f ↦ Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl z
    refine ⟨s, s.2, a, ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s)
    rw [map_mul, hcomp, hcomp] at h
    rw [mul_comm, h]
  · rintro ⟨s, hs, a, ha⟩
    let s' : p.asIdeal.primeCompl := ⟨s, hs⟩
    refine ⟨IsLocalization.mk' (X.presheaf.stalk (hU.fromSpec p)) a s', ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s')
    rw [map_mul, hcomp, hcomp] at h
    have hs0 : X.germToFunctionField U s ≠ 0 := by
      intro h0
      apply hs
      rw [(Scheme.germToFunctionField_injective X U).eq_iff' (map_zero _)] at h0
      rw [h0]
      exact p.asIdeal.zero_mem
    apply mul_right_cancel₀ hs0
    rw [h, ha, mul_comm]

private lemma w877636 {X : Scheme.{0}} [IsIntegral X] {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U] (y : X.functionField) :
    y ∈ Set.range (X.germToFunctionField U) ↔ ∀ x ∈ U, w078076 x y := by
  constructor
  · rintro ⟨f, rfl⟩ x hx
    exact ⟨X.presheaf.germ U x hx f, Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f⟩
  · intro hy
    let I : Ideal Γ(X, U) :=
      { carrier := {a | X.germToFunctionField U a * y ∈ Set.range (X.germToFunctionField U)}
        add_mem' := by
          rintro a c ⟨a', ha⟩ ⟨c', hc⟩
          exact ⟨a' + c', by simp only [map_add, ha, hc, add_mul]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c a ⟨a', ha⟩
          exact ⟨c * a', by simp only [smul_eq_mul, map_mul, ha, mul_assoc]⟩ }
    have hI : I = ⊤ := by
      by_contra w713276
      obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I w713276
      obtain ⟨s, hs, hsy⟩ := (w716761 hU ⟨m, hm.isPrime⟩ y).1
        (hy _ (w993875 hU _))
      exact hs (hIm hsy)
    obtain ⟨c, hc⟩ : (1 : Γ(X, U)) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨c, by simpa using hc⟩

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

private lemma w379152 (i : Fin 2) : Nonempty (w702092 i) :=
  w533688 (w274989 i) one_pos (X_ne_zero i)

private noncomputable def w757807 [IsIntegral w256029] (i : Fin 2) :
    Away w765699 (X i) →+* w256029.functionField :=
  haveI := w379152 i
  (w256029.germToFunctionField (w702092 i)).hom.comp
    (Proj.awayToSection w765699 (X i)).hom

private noncomputable def w741714 (i j : Fin 2) : Away w765699 (X i) :=
  Away.mk w765699 (w274989 i) 1 (X j) (by simpa using w274989 j)

private lemma w700638 [IsIntegral w256029] (i : Fin 2) :
    haveI := w379152 i
    Set.range (w256029.germToFunctionField (w702092 i)) = Set.range (w757807 i) := by
  have := w379152 i
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨(Proj.basicOpenIsoAway w765699 (X i) (w274989 i) one_pos).inv s, ?_⟩
    simp only [w757807, RingHom.coe_comp, Function.comp_apply]
    congr 1
    exact (Proj.basicOpenIsoAway w765699 (X i) (w274989 i) one_pos).inv_hom_id_apply s
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩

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

private lemma w021320 [IsIntegral w256029] (i j : Fin 2) (hij : i ≠ j)
    (x : Away w765699 (X i)) :
    w757807 i x ∈ @Algebra.adjoin ℚ _ _ _ w278752 {w757807 i (w741714 i j)} := by
  let := w278752
  have htop := Away.adjoin_mk_prod_pow_eq_top (w274989 i) (Fin 2) X
    w914885 (fun _ ↦ 1) w274989
  have hx : x ∈ Algebra.adjoin (w765699 0) _ := htop ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, w465623, hai, _, rfl⟩ := hy
    rw [w622561 i j hij a w465623 hai, map_pow]
    exact pow_mem (Algebra.self_mem_adjoin_singleton ℚ _) _
  | algebraMap r =>
    rw [w401846 r]
    have h := eq_ratCast ((w757807 i).comp ((algebraMap (w765699 0)
      (Away w765699 (X i))).comp (algebraMap ℚ (w765699 0))))
      ((r : MvPolynomial (Fin 2) ℚ).coeff 0)
    simp only [RingHom.coe_comp, Function.comp_apply] at h
    rw [h, ← eq_ratCast (algebraMap ℚ w256029.functionField)]
    exact Subalgebra.algebraMap_mem _ _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz

private lemma w960826 [IsIntegral w256029] (i j : Fin 2) (hij : i ≠ j)
    (y : w256029.functionField) :
    (∀ x ∈ w702092 i, w078076 x y) ↔
      y ∈ @Algebra.adjoin ℚ _ _ _ w278752 {w757807 i (w741714 i j)} := by
  let := w278752
  have := w379152 i
  rw [← w877636
    (Proj.isAffineOpen_basicOpen w765699 (X i) (w274989 i) one_pos),
    w700638]
  constructor
  · rintro ⟨x, rfl⟩
    exact w021320 i j hij x
  · intro hy
    let T : Subalgebra ℚ w256029.functionField :=
      { (w757807 i).range with
        algebraMap_mem' := fun q ↦ by
          refine ⟨algebraMap (w765699 0) (Away w765699 (X i))
            (algebraMap ℚ (w765699 0) q), ?_⟩
          have h := eq_ratCast ((w757807 i).comp ((algebraMap (w765699 0)
            (Away w765699 (X i))).comp (algebraMap ℚ (w765699 0)))) q
          simp only [RingHom.coe_comp, Function.comp_apply] at h
          rw [h, eq_ratCast] }
    have hle : Algebra.adjoin ℚ {w757807 i (w741714 i j)} ≤ T :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨w741714 i j, rfl⟩)
    exact hle hy

private lemma w759404 [IsIntegral w256029] [Nonempty (w702092 0)] :
    w097255 = w757807 0 (w741714 0 1) := rfl

private lemma w324411 : Nonempty (Proj.basicOpen w765699 (X 0 * X 1)) :=
  w533688 (SetLike.mul_mem_graded (w274989 0) (w274989 1))
    (by norm_num) (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))

private lemma w678270 [IsIntegral w256029] (i : Fin 2)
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

private lemma w779259 [IsIntegral w256029] [Nonempty (w702092 0)] :
    w097255⁻¹ = w757807 1 (w741714 1 0) := by
  have := w324411
  rw [w759404]
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [w678270 0 (w274989 1) rfl,
    w678270 1 (w274989 0) (mul_comm _ _), ← map_mul, ← map_mul,
    w050507, map_one, map_one]

theorem w098483 : w833264 := by
  intro _ _ y
  rw [w779259, w759404]
  exact ⟨w960826 0 1 (by decide) y, w960826 1 0 (by decide) y⟩

end w439130.V.w052580
