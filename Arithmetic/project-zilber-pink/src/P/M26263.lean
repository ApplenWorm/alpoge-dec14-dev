module
public import P.M58426
public import P.M35995

@[expose] public section

namespace w729997

theorem w327404 {P C ι : Type*} [CommRing P] [CommRing C] [Algebra P C]
    [Algebra.FinitePresentation P C] [Finite ι] (x : ι → C) (M : Submonoid P)
    (P' C' : Type*) [CommRing P'] [CommRing C'] [Algebra P P'] [Algebra C C'] [Algebra P C']
    [Algebra P' C'] [IsScalarTower P C C'] [IsScalarTower P P' C'] [IsLocalization M P']
    [IsLocalization (Algebra.algebraMapSubmonoid C M) C']
    (h : (MvPolynomial.aeval (fun i ↦ algebraMap C C' (x i)) :
      MvPolynomial ι P' →ₐ[P'] C').toRingHom.Etale) :
    ∃ a ∈ M, (MvPolynomial.aeval
      (fun i ↦ algebraMap C (Localization.Away (algebraMap P C a)) (x i)) :
        MvPolynomial ι P →ₐ[P] Localization.Away (algebraMap P C a)).toRingHom.Etale := by
  classical
  let R := MvPolynomial ι P
  let R' := MvPolynomial ι P'
  let : Algebra R C := (MvPolynomial.aeval x).toRingHom.toAlgebra
  have w911481 : ∀ p, algebraMap R C p = MvPolynomial.aeval x p := fun _ ↦ rfl
  have : IsScalarTower P R C := .of_algebraMap_eq fun r ↦ by
    rw [w911481, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  have : Algebra.FinitePresentation R C := .of_restrict_scalars_finitePresentation P R C
  let : Algebra R C' := ((algebraMap C C').comp (algebraMap R C)).toAlgebra
  have : IsScalarTower R C C' := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra R R' := MvPolynomial.algebraMvPolynomial
  have : IsLocalization (M.map (MvPolynomial.C (σ := ι))) R' := MvPolynomial.isLocalization M P'
  have : Algebra.FormallyEtale R R' := .of_isLocalization (M.map MvPolynomial.C)
  let : Algebra R' C' := (MvPolynomial.aeval (fun i ↦ algebraMap C C' (x i))).toRingHom.toAlgebra
  have : Algebra.Etale R' C' := h
  have : IsScalarTower R R' C' := .of_algebraMap_eq' <| MvPolynomial.ringHom_ext (fun r ↦ by
      change algebraMap C C' (MvPolynomial.aeval x (MvPolynomial.C r)) =
        MvPolynomial.aeval (fun i ↦ algebraMap C C' (x i))
          (MvPolynomial.map (algebraMap P P') (MvPolynomial.C r))
      simp [← IsScalarTower.algebraMap_apply])
    (fun i ↦ by
      change algebraMap C C' (MvPolynomial.aeval x (MvPolynomial.X i)) =
        MvPolynomial.aeval (fun i ↦ algebraMap C C' (x i))
          (MvPolynomial.map (algebraMap P P') (MvPolynomial.X i))
      simp)
  have : Algebra.FormallyEtale R C' := .comp R R' C'
  obtain ⟨_, ⟨a, haM, rfl⟩, het⟩ :=
    w303955 (P := R) (Algebra.algebraMapSubmonoid C M) C'
  refine ⟨a, haM, ?_⟩
  have w428092 : (MvPolynomial.aeval (fun i ↦ algebraMap C (Localization.Away (algebraMap P C a)) (x i)) :
      R →ₐ[P] Localization.Away (algebraMap P C a)).toRingHom =
      algebraMap R (Localization.Away (algebraMap P C a)) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_) <;>
      simp [IsScalarTower.algebraMap_apply R C (Localization.Away (algebraMap P C a)), w911481,
        ← IsScalarTower.algebraMap_apply]
  rw [w428092, RingHom.etale_algebraMap]
  exact het

private theorem w967109 {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} (hf : f.Etale) (e : S ≃+* T) : (e.toRingHom.comp f).Etale := by
  algebraize [f, e.toRingHom.comp f]
  exact Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl)

theorem w315564 {A K C H ι : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K] [CommRing C]
    [Algebra A C] [CommRing H] [IsDomain H] [Algebra K H] [Algebra A H] [IsScalarTower A K H]
    [Fintype ι] [DecidableEq ι] (φ : C →ₐ[A] H) (hφ : Function.Injective φ)
    (s : Set C) (hfin : s.Finite) (hgen : Algebra.adjoin A s = ⊤) (t : C) (t' : H)
    (ht : φ t * t' = 1) (x : ι → C) (d : ι → Derivation K H H) (w : H)
    (hw : w ∈ Algebra.adjoin K (insert t' (φ '' s)))
    (w557112 : w * (Matrix.of fun a j ↦ d a (φ (x j))).det = 1)
    (hs : ∀ y ∈ s, ∀ i, ((Matrix.of fun a j ↦ d a (φ (x j))).updateCol i fun a ↦ d a (φ y)).det ∈
      Algebra.adjoin K (insert t' (φ '' s)))
    (w592256 : Algebra.trdeg A C ≤ Fintype.card ι) :
    ∃ a : A, a ≠ 0 ∧ (MvPolynomial.aeval
      (fun i ↦ algebraMap C (Localization.Away (algebraMap A C a * t)) (x i)) :
        MvPolynomial ι A →ₐ[A] Localization.Away (algebraMap A C a * t)).toRingHom.Etale := by
  classical
  set S : Set H := insert t' (φ '' s)
  set D : Subalgebra K H := Algebra.adjoin K S
  have hC : ∀ c : C, c ∈ Algebra.adjoin A s := fun c ↦ hgen ▸ Algebra.mem_top
  have hφA : ∀ r : A, φ (algebraMap A C r) = algebraMap K H (algebraMap A K r) := fun r ↦ by
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A K H]
  have w208071 : ∀ c : C, φ c ∈ D := fun c ↦ by
    have hc := hC c
    induction hc using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨y, hy, rfl⟩)
    | algebraMap r => rw [hφA]; exact D.algebraMap_mem _
    | add a b _ _ ha hb => rw [map_add]; exact D.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact D.mul_mem ha hb
  have w607218 : t' ∈ D := Algebra.subset_adjoin (Set.mem_insert _ _)
  let x' : ι → D := fun j ↦ ⟨φ (x j), w208071 (x j)⟩
  set w892880 : Matrix ι ι H := Matrix.of fun a j ↦ d a (x' j)
  let Δ : ι → Derivation K H H := fun i ↦ ∑ a, w892880.adjugate i a • d a
  have hΔ : ∀ i y, Δ i y = (w892880.updateCol i fun a ↦ d a y).det := fun i y ↦ by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    simp [Δ, Matrix.mulVec, dotProduct, Derivation.smul_apply]
  have w516347 : ∀ i, ∀ c : C, Δ i (φ c) ∈ D := fun i c ↦ by
    have hc := hC c
    induction hc using Algebra.adjoin_induction with
    | mem y hy => rw [hΔ]; exact hs y hy i
    | algebraMap r => rw [hφA, Derivation.map_algebraMap]; exact D.zero_mem
    | add a b _ _ ha hb => rw [map_add, map_add]; exact D.add_mem ha hb
    | mul a b _ _ ha hb =>
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact D.add_mem (D.mul_mem (w208071 a) hb) (D.mul_mem (w208071 b) ha)
  have w370863 : ∀ i, Δ i t' = -(t' * t') * Δ i (φ t) := fun i ↦ by
    have h0 : Δ i (φ t * t') = 0 := by rw [ht, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h0
    linear_combination t' * h0 - Δ i t' * ht
  have hs' : ∀ y ∈ S, ∀ i, ((Matrix.of fun a j ↦ d a (x' j : H)).updateCol i fun a ↦ d a y).det ∈
      D := by
    intro y hy i
    rcases hy with hy | ⟨c, hc, rfl⟩
    · obtain rfl : t' = y := hy.symm
      rw [← hΔ, w370863]
      exact D.mul_mem (D.neg_mem (D.mul_mem w607218 w607218)) (w516347 i t)
    · exact hs c hc i
  obtain ⟨E, hE⟩ := w094074 S x' d w hw w557112 hs'
  have : Algebra.FiniteType K D := Algebra.FiniteType.adjoin_of_finite ((hfin.image φ).insert t')
  have hx' : AlgebraicIndependent K x' := w572333 x' E hE
  have : IsDomain C := Function.Injective.isDomain φ.toRingHom hφ
  have hxA : AlgebraicIndependent A x := by
    have h1 : AlgebraicIndependent K (D.val ∘ x') := hx'.map' (f := D.val) Subtype.val_injective
    have h2 : AlgebraicIndependent A (φ ∘ x) := h1.restrictScalars (IsFractionRing.injective A K)
    exact h2.of_comp φ
  have hxb : IsTranscendenceBasis A x :=
    hxA.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by rw [Cardinal.mk_fintype]; simpa using w592256)
  have w680506 : Algebra.IsAlgebraic (Algebra.adjoin A (Set.range x)) C := hxb.isAlgebraic
  let φ' : C →+* D := RingHom.codRestrict φ.toRingHom D w208071
  have hR : ∀ r ∈ Algebra.adjoin A (Set.range x), φ' r ∈ Algebra.adjoin K (Set.range x') :=
    fun r hr ↦ by
    induction hr using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact Algebra.subset_adjoin ⟨j, rfl⟩
    | algebraMap r =>
      have : φ' (algebraMap A C r) = algebraMap K D (algebraMap A K r) := Subtype.ext (hφA r)
      rw [this]; exact Subalgebra.algebraMap_mem _ _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  let f : Algebra.adjoin A (Set.range x) →+* Algebra.adjoin K (Set.range x') :=
    RingHom.codRestrict (φ'.comp (Algebra.adjoin A (Set.range x)).val.toRingHom) _
      (fun r ↦ hR r r.2)
  have hf : Function.Injective f := fun a b hab ↦
    Subtype.ext (hφ (congrArg (fun z : Algebra.adjoin K (Set.range x') ↦ ((z : D) : H)) hab))
  have w663329 : ∀ c : C, IsAlgebraic (Algebra.adjoin K (Set.range x')) (φ' c) := fun c ↦
    (w680506.isAlgebraic c).ringHom_of_comp_eq f φ' hf (RingHom.ext fun _ ↦ rfl)
  have w521231 : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x')) D := by
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨z, hz⟩ := z
    induction hz using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | ⟨c, hc, rfl⟩
      · obtain rfl : t' = y := hy.symm
        let : Invertible (φ' t) :=
          ⟨⟨t', w607218⟩, Subtype.ext (show t' * φ t = 1 by rw [mul_comm, ht]), Subtype.ext ht⟩
        exact (w663329 t).invOf
      · exact w663329 c
    | algebraMap r => exact isAlgebraic_algebraMap (algebraMap K (Algebra.adjoin K (Set.range x')) r)
    | add a b ha hb iha ihb => exact iha.add ihb
    | mul a b ha hb iha ihb => exact iha.mul ihb
  have het : (MvPolynomial.aeval x' : MvPolynomial ι K →ₐ[K] D).toRingHom.Etale :=
    w283324 x' E hE w521231
  have w846707 : t ≠ 0 := by rintro rfl; simp at ht
  have hu : IsUnit (φ' t) :=
    ⟨⟨φ' t, ⟨t', w607218⟩, Subtype.ext ht, Subtype.ext (show t' * φ t = 1 by rw [mul_comm, ht])⟩, rfl⟩
  let C1 := Localization.Away t
  let ψ : C1 →+* D := IsLocalization.Away.lift t hu
  let : Algebra C1 D := ψ.toAlgebra
  have hψ : ∀ c : C, algebraMap C1 D (algebraMap C C1 c) = φ' c := IsLocalization.Away.lift_eq t hu
  have : IsScalarTower A C1 D := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply A C C1, hψ]
    exact Subtype.ext (φ.commutes r).symm
  have : Algebra.FiniteType A C := ⟨⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset, hgen]⟩⟩
  have : Algebra.FinitePresentation A C := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale C C1 := .of_isLocalizationAway t
  have : Algebra.FinitePresentation A C1 := .trans A C C1
  have w680781 : Function.Injective ψ := by
    have w061053 : Function.Injective (algebraMap C C1) :=
      IsLocalization.injective C1 (powers_le_nonZeroDivisors_of_noZeroDivisors w846707)
    refine IsLocalization.lift_injective_iff _ |>.mpr fun a b ↦ ?_
    exact w061053.eq_iff.trans ⟨fun h ↦ h ▸ rfl, fun h ↦ hφ (congrArg Subtype.val h)⟩
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid C1 (nonZeroDivisors A)) D := by
    rw [isLocalization_iff]
    refine ⟨?_, fun z ↦ ?_, fun h ↦ ⟨1, by rw [w680781 h]⟩⟩
    · rintro ⟨_, a, ha, rfl⟩
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A K D]
      exact (IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ha)).map _
    · suffices hz : ∀ y ∈ D, ∃ p : C1 × Algebra.algebraMapSubmonoid C1 (nonZeroDivisors A),
          y * (algebraMap C1 D p.2 : H) = algebraMap C1 D p.1 by
        obtain ⟨p, hp⟩ := hz z z.2
        exact ⟨p, Subtype.ext hp⟩
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with hy | ⟨c, hc, rfl⟩
        · obtain rfl : t' = y := hy.symm
          refine ⟨(IsLocalization.Away.invSelf t, 1), ?_⟩
          have h1 : φ' t * ψ (IsLocalization.Away.invSelf t) = 1 := by
            rw [← hψ]
            change ψ (algebraMap C C1 t) * ψ _ = 1
            rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
          replace h1 : φ t * (ψ (IsLocalization.Away.invSelf t) : H) = 1 := congrArg Subtype.val h1
          change t' * ((ψ 1 : D) : H) = ψ (IsLocalization.Away.invSelf t)
          rw [map_one, OneMemClass.coe_one, mul_one]
          linear_combination (ψ (IsLocalization.Away.invSelf t) : H) * ht - t' * h1
        · refine ⟨(algebraMap C C1 c, 1), ?_⟩
          change φ c * ((ψ 1 : D) : H) = ((algebraMap C1 D (algebraMap C C1 c) : D) : H)
          rw [map_one, hψ, OneMemClass.coe_one, mul_one]
          rfl
      | algebraMap r =>
        obtain ⟨⟨b, a⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) r
        refine ⟨(algebraMap A C1 b, ⟨algebraMap A C1 a, a, a.2, rfl⟩), ?_⟩
        change algebraMap K H r * ((algebraMap C1 D (algebraMap A C1 a) : D) : H) =
          ((algebraMap C1 D (algebraMap A C1 b) : D) : H)
        rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
          IsScalarTower.algebraMap_apply A K D, IsScalarTower.algebraMap_apply A K D]
        change algebraMap K H r * algebraMap K H (algebraMap A K a) = algebraMap K H _
        rw [← map_mul, hab]
      | add a b _ _ ha hb =>
        obtain ⟨⟨w223984, m1⟩, e1⟩ := ha
        obtain ⟨⟨y2, w066881⟩, e2⟩ := hb
        refine ⟨⟨w223984 * w066881 + y2 * m1, m1 * w066881⟩, ?_⟩
        simp only [Submonoid.coe_mul, map_add, map_mul, Subalgebra.coe_add,
          Subalgebra.coe_mul] at e1 e2 ⊢
        linear_combination ((algebraMap C1 D w066881 : D) : H) * e1 + ((algebraMap C1 D m1 : D) : H) * e2
      | mul a b _ _ ha hb =>
        obtain ⟨⟨w223984, m1⟩, e1⟩ := ha
        obtain ⟨⟨y2, w066881⟩, e2⟩ := hb
        refine ⟨⟨w223984 * y2, m1 * w066881⟩, ?_⟩
        simp only [Submonoid.coe_mul, map_mul, Subalgebra.coe_mul] at e1 e2 ⊢
        linear_combination (b * ((algebraMap C1 D w066881 : D) : H)) * e1 +
          ((algebraMap C1 D w223984 : D) : H) * e2
  let x1 : ι → C1 := fun i ↦ algebraMap C C1 (x i)
  have h1 : (MvPolynomial.aeval (fun i ↦ algebraMap C1 D (x1 i)) :
      MvPolynomial ι K →ₐ[K] D).toRingHom.Etale := by
    have : (fun i ↦ algebraMap C1 D (x1 i)) = x' := funext fun i ↦ hψ (x i)
    rw [this]
    exact het
  obtain ⟨a, ha, w858069⟩ := w327404 x1 (nonZeroDivisors A) K D h1
  refine ⟨a, nonZeroDivisors.ne_zero ha, ?_⟩
  let T1 := Localization.Away (algebraMap A C1 a)
  have : IsLocalization.Away (algebraMap C C1 (algebraMap A C a)) T1 := by
    rw [← IsScalarTower.algebraMap_apply]
    infer_instance
  have : IsLocalization.Away (algebraMap A C a * t) T1 := IsLocalization.Away.mul (S := C1) T1 t _
  let e : T1 ≃ₐ[C] Localization.Away (algebraMap A C a * t) :=
    IsLocalization.algEquiv (Submonoid.powers (algebraMap A C a * t)) T1 _
  have hcomp : (MvPolynomial.aeval (fun i ↦ algebraMap C (Localization.Away (algebraMap A C a * t))
      (x i)) : MvPolynomial ι A →ₐ[A] Localization.Away (algebraMap A C a * t)).toRingHom =
      e.toRingEquiv.toRingHom.comp (MvPolynomial.aeval (fun i ↦ algebraMap C1 T1 (x1 i)) :
        MvPolynomial ι A →ₐ[A] T1).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
        RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
        AlgEquiv.coe_ringEquiv]
      rw [IsScalarTower.algebraMap_apply A C T1 r, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
        RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
        AlgEquiv.coe_ringEquiv, x1]
      rw [← IsScalarTower.algebraMap_apply C C1 T1, AlgEquiv.commutes]
  rw [hcomp]
  exact w967109 w858069 e.toRingEquiv

end w729997
