import P.M32687

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610.w970999
open MvPolynomial IntermediateField E291425
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

abbrev w510753 (k : Type) [Field k] [Algebra k Ω] (t : ι → Ω) : Subalgebra k Ω := Algebra.adjoin k (Set.range t)
abbrev v460242 (k : Type) [Field k] [Algebra k Ω] (t : ι → Ω) : IntermediateField k Ω := adjoin k (Set.range t)

theorem w042375 {K : Type} [Field K] (f : K →+* Ω) (O : ValuationSubring Ω) (a b : K) :
    (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨⟨f c, ValuationSubring.mem_comap.1 c.2⟩, by rw [← hc, map_mul]⟩
  · rintro ⟨d, hd⟩
    by_cases hb : b = 0
    · subst hb
      have ha : a = 0 := by
        rw [map_zero, mul_zero] at hd
        exact (map_eq_zero f).1 hd.symm
      exact ⟨0, by rw [ha, mul_zero]⟩
    · refine ⟨⟨a / b, ValuationSubring.mem_comap.2 ?_⟩, div_mul_cancel₀ a hb⟩
      have hfb : f b ≠ 0 := (map_ne_zero f).2 hb
      rw [map_div₀, ← hd, mul_div_cancel_right₀ _ hfb]
      exact d.2
theorem w717867 {K : Type} [Field K] (f : K →+* Ω) (O : ValuationSubring Ω) (a : K) :
    (O.comap f).valuation a < 1 ↔ O.valuation (f a) < 1 := by
  have h := w042375 f O 1 a
  simp only [map_one] at h
  rw [← not_le, ← not_le, h]
theorem w141057 {K : Type} [Field K] (f : K →+* Ω) (O : ValuationSubring K) :
    ∃ O' : ValuationSubring Ω, O'.comap f = O := by
  obtain ⟨B, hle, hloc⟩ := (O.toLocalSubring.map f).exists_le_valuationSubring
  refine ⟨B, le_antisymm (fun x hx => ?_) (fun x hx => hle ⟨x, hx, rfl⟩)⟩
  rw [ValuationSubring.mem_comap] at hx
  by_contra w538510
  have hx0 : x ≠ 0 := by rintro rfl; exact w538510 O.zero_mem
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left w538510
  let a : (O.toLocalSubring.map f).toSubring := ⟨f x⁻¹, x⁻¹, hinv, rfl⟩
  have hu : IsUnit (Subring.inclusion hle a) :=
    isUnit_iff_exists_inv.mpr ⟨⟨f x, hx⟩, Subtype.ext
      (show f x⁻¹ * f x = 1 by rw [← map_mul, inv_mul_cancel₀ hx0, map_one])⟩
  obtain ⟨⟨b, y, hy, rfl⟩, hb⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit a hu)
  have hyx : y = x := by
    have h1 : f x⁻¹ * f y = 1 := congrArg Subtype.val hb
    rw [← map_mul, ← map_one f] at h1
    exact ((inv_mul_eq_one₀ hx0).mp (f.injective h1)).symm
  exact w538510 (hyx ▸ hy)
theorem w304230 {t : ι → Ω} {τ : Ω ≃ₐ[k] Ω} (h : ∀ i, τ (t i) = t i) {a : Ω} (ha : a ∈ v460242 k t) : τ a = a := by
  induction ha using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact h i
  | algebraMap x => exact τ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]
theorem v259204 (τ : Ω ≃ₐ[k] Ω) (y : ι → Ω) (P : MvPolynomial ι k) : τ (aeval y P) = aeval (τ ∘ y) P :=
  comp_aeval_apply y (τ : Ω →ₐ[k] Ω) P
theorem v830809 {O : ValuationSubring Ω} {t : ι → Ω} (hO : Over k O) (ht : ∀ i, t i ∈ O) {b : Ω}
    (hb : IsIntegral (w510753 k t) b) : b ∈ O := by
  have hle : w510753 k t ≤ { O.toSubring with algebraMap_mem' := hO } :=
    Algebra.adjoin_le (Set.range_subset_iff.2 ht)
  have : IsIntegrallyClosedIn O.toSubring Ω :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := O) Ω).mp inferInstance
  exact (Subring.integralClosure_subring_le_iff (S := w510753 k t)).2 (fun x hx => hle hx) hb
theorem w821641 {ι' : Type} {t : ι → Ω} {y : ι' → Ω} (h : ∀ j, IsIntegral (w510753 k t) (y j)) {b : Ω}
    (hb : IsIntegral (w510753 k y) b) : IsIntegral (w510753 k t) b := by
  have hle : w510753 k y ≤ (integralClosure (w510753 k t) Ω).restrictScalars k := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨j, rfl⟩
    exact (mem_integralClosure_iff _ _).2 (h j)
  let φ : w510753 k y →+* integralClosure (w510753 k t) Ω :=
    { toFun := fun z => ⟨z, hle z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨p, hp, hpb⟩ := hb
  have hS : IsIntegral (integralClosure (w510753 k t) Ω) b := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpb
  exact isIntegral_trans b hS
theorem w463202 (y : ι → Ω) (P : MvPolynomial ι k) : IsIntegral (w510753 k y) (aeval y P) := by
  have hP : aeval y P ∈ w510753 k y := by
    rw [w510753, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  exact isIntegral_algebraMap (x := (⟨aeval y P, hP⟩ : w510753 k y))
theorem w457140 {ι' : Type} {t : ι → Ω} {y : ι' → Ω} (h : ∀ j, IsIntegral (w510753 k t) (y j))
    (hy : Algebra.IsAlgebraic (v460242 k y) Ω) : Algebra.IsAlgebraic (v460242 k t) Ω := by
  have w500833 : ∀ j, IsAlgebraic (v460242 k t) (y j) := fun j =>
    (h j).isAlgebraic.tower_top_of_subalgebra_le (algebra_adjoin_le_adjoin k (Set.range t))
  have hle : (v460242 k y).toSubalgebra ≤
      ((algebraicClosure (v460242 k t) Ω).restrictScalars k).toSubalgebra := by
    rw [toSubalgebra_le_toSubalgebra, adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact mem_algebraicClosure_iff.mpr (w500833 j)
  have : Algebra.IsAlgebraic (algebraicClosure (v460242 k t) Ω) Ω :=
    ⟨fun x => (hy.isAlgebraic x).tower_top_of_subalgebra_le hle⟩
  exact Algebra.IsAlgebraic.trans (v460242 k t) (algebraicClosure (v460242 k t) Ω) Ω
theorem w773666 {t : ι → Ω} (h : AlgebraicIndependent k t) : IsIntegrallyClosed (w510753 k t) :=
  haveI : UniqueFactorizationMonoid (w510753 k t) :=
    h.aevalEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  UniqueFactorizationMonoid.instIsIntegrallyClosed
theorem w894121 {O : ValuationSubring Ω} {y : ι → Ω} (hO : Over k O) (hy : ∀ i, y i ∈ O)
    (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hO c
  | add P Q hP hQ => simpa using O.add_mem _ _ hP hQ
  | mul_X P i hP => simpa using O.mul_mem _ _ hP (hy i)
theorem w394854 {O : ValuationSubring Ω} {y : ι → Ω} {D : Ideal (MvPolynomial ι k)} (h : w082618 O y D) :
    D.IsPrime ∧ w001567 k y ≤ D := by
  obtain ⟨hO, hy, hD⟩ := h
  refine ⟨Ideal.isPrime_iff.mpr ⟨(Ideal.ne_top_iff_one D).mpr ?_, ?_⟩, ?_⟩
  · rw [hD]
    simp
  · intro P Q hPQ
    rw [hD, map_mul, map_mul] at hPQ
    rw [hD, hD]
    by_contra w713276
    rw [not_or, not_lt, not_lt] at w713276
    have hP := le_antisymm (O.valuation_le_one ⟨_, w894121 hO hy P⟩) w713276.1
    have hQ := le_antisymm (O.valuation_le_one ⟨_, w894121 hO hy Q⟩) w713276.2
    rw [hP, hQ, one_mul] at hPQ
    exact lt_irrefl _ hPQ
  · intro P hP
    rw [hD]
    have : aeval y P = 0 := RingHom.mem_ker.mp hP
    simp [this]
theorem w202060 {D : Ideal (MvPolynomial ι k)} (hD : D.IsPrime) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (φ : MvPolynomial ι k →+* K), RingHom.ker φ = D := by
  let A := MvPolynomial ι k ⧸ D
  refine ⟨AlgebraicClosure (FractionRing A), inferInstance, inferInstance,
    ((algebraMap (FractionRing A) (AlgebraicClosure (FractionRing A))).comp
      (algebraMap A (FractionRing A))).comp (Ideal.Quotient.mk D), ?_⟩
  rw [RingHom.ker_comp_of_injective, Ideal.mk_ker]
  exact (algebraMap (FractionRing A) (AlgebraicClosure (FractionRing A))).injective.comp
    (IsFractionRing.injective A (FractionRing A))

theorem w426968 (y : ι → Ω) {D : Ideal (MvPolynomial ι k)} (hD : D.IsPrime) (h : w001567 k y ≤ D) :
    ∃ O : ValuationSubring Ω, w082618 O y D := by
  obtain ⟨K, _, _, φ, hφ⟩ := w202060 hD
  have hmem : ∀ P : MvPolynomial ι k, aeval y P ∈ w510753 k y := fun P => by
    change aeval y P ∈ Algebra.adjoin k (Set.range y)
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  let f : MvPolynomial ι k →ₐ[k] w510753 k y := (aeval y).codRestrict (w510753 k y) hmem
  have hf : Function.Surjective f := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin k (Set.range y) := ha
    rw [Algebra.adjoin_range_eq_range_aeval] at ha'
    obtain ⟨P, rfl⟩ := ha'
    exact ⟨P, rfl⟩
  have w441061 : ∀ P ∈ RingHom.ker f, φ P = 0 := fun P hP => by
    rw [← RingHom.mem_ker, hφ]
    refine h ?_
    change P ∈ RingHom.ker (aeval y : MvPolynomial ι k →ₐ[k] Ω)
    rw [RingHom.mem_ker] at hP ⊢
    exact congrArg Subtype.val hP
  let ξ : (w510753 k y).toSubring →+* K :=
    (Ideal.Quotient.lift (RingHom.ker f) φ w441061).comp
      ((Ideal.quotientKerAlgEquivOfSurjective hf).symm : w510753 k y →+* MvPolynomial ι k ⧸ RingHom.ker f)
  have hξ : ∀ P : MvPolynomial ι k, ξ ⟨aeval y P, hmem P⟩ = φ P := fun P => by
    change Ideal.Quotient.lift (RingHom.ker f) φ w441061
      ((Ideal.quotientKerAlgEquivOfSurjective hf).symm (f P)) = φ P
    rw [Ideal.quotientKerAlgEquivOfSurjective_symm_apply, Ideal.Quotient.lift_mk]
  obtain ⟨O, hR, w005195, w474137, hO⟩ := w955610.w593874 (w510753 k y).toSubring ξ
  refine ⟨O, fun c => hR (Subalgebra.algebraMap_mem (w510753 k y) c),
    fun i => hR (Algebra.subset_adjoin ⟨i, rfl⟩), fun P => ?_⟩
  rw [← hφ, RingHom.mem_ker, ← hξ P, ← w474137 ⟨aeval y P, hmem P⟩]
  exact hO ⟨aeval y P, hR (hmem P)⟩
theorem w501819 {D : Ideal (MvPolynomial ι k)} [D.IsPrime] (L : Type) [Field L]
    [Algebra k L] [Algebra (MvPolynomial ι k ⧸ D) L] [IsScalarTower k (MvPolynomial ι k ⧸ D) L]
    (hinj : Function.Injective (algebraMap (MvPolynomial ι k ⧸ D) L)) :
    w001567 k (fun i => algebraMap (MvPolynomial ι k ⧸ D) L (Ideal.Quotient.mk D (X i))) = D := by
  have key : (aeval (fun i => algebraMap (MvPolynomial ι k ⧸ D) L (Ideal.Quotient.mk D (X i))) :
      MvPolynomial ι k →ₐ[k] L) = (IsScalarTower.toAlgHom k (MvPolynomial ι k ⧸ D) L).comp
        (Ideal.Quotient.mkₐ k D) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  ext P
  simp only [w001567, RingHom.mem_ker, key, AlgHom.coe_comp, Function.comp_apply,
    IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk]
  rw [← map_zero (algebraMap (MvPolynomial ι k ⧸ D) L), hinj.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem v950857 {D : Ideal (MvPolynomial ι k)} (hD : D.IsPrime) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
    (_ : IsAlgClosed K) (z : ι → K), w001567 k z = D := by
  let A := MvPolynomial ι k ⧸ D
  let K := AlgebraicClosure (FractionRing A)
  refine ⟨K, inferInstance, inferInstance, inferInstance, _, w501819 K ?_⟩
  rw [IsScalarTower.algebraMap_eq A (FractionRing A) K]
  exact (algebraMap (FractionRing A) K).injective.comp (IsFractionRing.injective A (FractionRing A))

section closed
variable [IsAlgClosed Ω]
omit [IsAlgClosed Ω] in
theorem w044042 {y y' : ι → Ω} (h : w001567 k y = w001567 k y') :
    ∃ σ : w510753 k y ≃ₐ[k] w510753 k y', ∀ i, (σ ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Ω) = y' i := by
  have key : ∀ z : ι → Ω, ∃ e : (MvPolynomial ι k ⧸ w001567 k z) ≃ₐ[k] w510753 k z,
      ∀ P, (e (Ideal.Quotient.mk _ P) : Ω) = aeval z P := fun z => by
    let f : MvPolynomial ι k →ₐ[k] w510753 k z := aeval fun i => ⟨z i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    have hf : ∀ P, (f P : Ω) = aeval z P := fun P => by
      rw [← Subalgebra.coe_val, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      rfl
    have hsurj : Function.Surjective f := by
      rintro ⟨x, hx⟩
      have hx' : x ∈ (aeval (R := k) z).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact hx
      obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hx'
      exact ⟨P, Subtype.ext (hf P)⟩
    have w441061 : w001567 k z = RingHom.ker f := by
      ext P
      rw [w001567, RingHom.mem_ker, RingHom.mem_ker, ← hf, ZeroMemClass.coe_eq_zero]
    refine ⟨(Ideal.quotientEquivAlgOfEq k w441061).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj),
      fun P => ?_⟩
    rw [AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientKerAlgEquivOfSurjective_mk, hf]
  obtain ⟨e, he⟩ := key y
  obtain ⟨e', w681963⟩ := key y'
  refine ⟨e.symm.trans ((Ideal.quotientEquivAlgOfEq k h).trans e'), fun i => ?_⟩
  have hi : (⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : w510753 k y) = e (Ideal.Quotient.mk _ (X i)) :=
    Subtype.ext (by rw [he, aeval_X])
  rw [hi, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, w681963, aeval_X]

omit [IsAlgClosed Ω] in
theorem w365937 {y : ι → Ω} (hy : Algebra.IsAlgebraic (v460242 k y) Ω) :
    Algebra.IsAlgebraic (w510753 k y) Ω := by
  open IntermediateField.algebraAdjoinAdjoin in
  exact Algebra.IsAlgebraic.trans (w510753 k y) (v460242 k y) Ω

theorem w240783 {y y' : ι → Ω} (h : w001567 k y = w001567 k y') (hy : Algebra.IsAlgebraic (v460242 k y) Ω)
    (hy' : Algebra.IsAlgebraic (v460242 k y') Ω) : ∃ τ : Ω ≃ₐ[k] Ω, τ ∘ y = y' := by
  obtain ⟨σ, hσ⟩ := w044042 h
  have : IsAlgClosure (w510753 k y) Ω := ⟨inferInstance, w365937 hy⟩
  have : IsAlgClosure (w510753 k y') Ω := ⟨inferInstance, w365937 hy'⟩
  let τ₀ := IsAlgClosure.equivOfEquiv Ω Ω σ.toRingEquiv
  have w242663 : ∀ s : w510753 k y, τ₀ s = σ s := fun s =>
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω σ.toRingEquiv s
  refine ⟨AlgEquiv.ofRingEquiv (f := τ₀) fun c => ?_, funext fun i => ?_⟩
  · have := w242663 (algebraMap k (w510753 k y) c)
    rw [σ.commutes] at this
    exact this
  · exact (w242663 _).trans (hσ i)
theorem w551053 (E : IntermediateField k Ω) (hE : Algebra.IsAlgebraic E Ω) {a b : Ω}
    (h : Polynomial.aeval b (minpoly E a) = 0) : ∃ τ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, τ x = x) ∧ τ a = b := by
  have : IsAlgClosure E Ω := ⟨inferInstance, hE⟩
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (hE.isAlgebraic a) h
  exact ⟨σ.restrictScalars k, fun x hx => σ.commutes ⟨x, hx⟩, hσ⟩
omit [IsAlgClosed Ω] in
theorem w392564 {A B : Subalgebra k Ω} (hle : A ≤ B) {x : Ω} (h : IsIntegral A x) :
    IsIntegral B x := by
  let : Algebra A B := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower A B Ω := .of_algebraMap_eq fun _ ↦ rfl
  exact h.tower_top

omit [IsAlgClosed Ω] in
theorem w731796 {t : ι → Ω} {R : Subalgebra k Ω} (h₁ : ∀ i, t i ∈ R)
    (h₂ : ∀ b ∈ R, IsIntegral (w510753 k t) b) {x : Ω} : IsIntegral R x ↔ IsIntegral (w510753 k t) x := by
  have hle : w510753 k t ≤ R := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact h₁ i)
  have hR : w510753 k ((↑) : R → Ω) = R := by
    simp only [w510753, Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq, Algebra.adjoin_eq]
  refine ⟨fun hx ↦ w821641 (y := ((↑) : R → Ω)) (fun j ↦ h₂ j j.2) ?_,
    w392564 hle⟩
  rw [hR]
  exact hx

omit [IsAlgClosed Ω] in
theorem w604677 (O : ValuationSubring Ω) (x y : O) :
    IsLocalRing.residue O x = IsLocalRing.residue O y ↔ O.valuation ((x : Ω) - y) < 1 := by
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem x y).trans (ValuationSubring.valuation_lt_one_iff O _)

theorem w127284 {t : ι → Ω} (ht : Algebra.IsAlgebraic (v460242 k t) Ω) {O : ValuationSubring Ω} (hO : Over k O)
    (w686547 : ∀ i, t i ∈ O) (R : Subalgebra k Ω) (hR : IsIntegrallyClosed R) (h₁ : ∀ i, t i ∈ R)
    (h₂ : ∀ b ∈ R, IsIntegral (w510753 k t) b) (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ i, τ (t i) = t i)
    (h : ∀ b ∈ R, O.valuation (τ b - b) < 1) : ∃ τ' ∈ w967193 k O t, ∀ b ∈ R, τ' b = τ b := by
  let R' : Subring Ω := R.toSubring
  have : IsIntegrallyClosed R' := hR
  have hle : w510753 k t ≤ R := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact h₁ i)
  have : Algebra.IsAlgebraic R' Ω := ⟨fun x ↦
    (IntermediateField.isAlgebraic_adjoin_iff.mp (ht.isAlgebraic x)).tower_top_of_subalgebra_le hle⟩
  have hint : ∀ b : Ω, IsIntegral R' b ↔ IsIntegral (w510753 k t) b := fun b ↦ w731796 h₁ h₂
  have hmem : ∀ a : integralClosure R' Ω, (a : Ω) ∈ O := fun a ↦ v830809 hO w686547 ((hint a).1 a.2)
  have w455385 : ∀ a : integralClosure R' Ω, τ (a : Ω) ∈ O :=
    fun a ↦ v830809 hO w686547 (v553281 hτ ((hint a).1 a.2))
  let ξ : integralClosure R' Ω →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp
    { toFun := fun a ↦ ⟨a, hmem a⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl }
  let w005195 : integralClosure R' Ω →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp
    { toFun := fun a ↦ ⟨τ (a : Ω), w455385 a⟩, map_one' := Subtype.ext (map_one τ),
      map_mul' := fun a b ↦ Subtype.ext (map_mul τ (a : Ω) b), map_zero' := Subtype.ext (map_zero τ),
      map_add' := fun a b ↦ Subtype.ext (map_add τ (a : Ω) b) }
  obtain ⟨σ, hσ⟩ := w955610.conj R' ξ w005195 fun a ↦ by
    refine (w604677 O ⟨(a : Ω), hmem (algebraMap R' _ a)⟩ ⟨τ a, w455385 (algebraMap R' _ a)⟩).2 ?_
    rw [Valuation.map_sub_swap]
    exact h a a.2
  have hfix : ∀ b ∈ R, σ.symm b = b := fun b hb ↦ σ.symm.commutes (⟨b, hb⟩ : R')
  let w673535 : Ω ≃ₐ[k] Ω := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv)
    fun c ↦ σ.commutes (⟨algebraMap k Ω c, R.algebraMap_mem c⟩ : R')
  refine ⟨w673535.symm.trans τ, w932650.2 ⟨fun i ↦ ?_, fun b hb ↦ ?_⟩, fun b hb ↦ ?_⟩
  · show τ (σ.symm (t i)) = t i
    rw [hfix _ (h₁ i), hτ i]
  · have hb' : IsIntegral R' b := (hint b).2 hb
    have ha : IsIntegral R' (σ.symm b) := hb'.map (σ.symm : Ω →ₐ[R'] Ω)
    have := hσ ⟨σ.symm b, ha⟩ ⟨b, hb'⟩ (σ.apply_symm_apply b).symm
    exact (w604677 O ⟨τ (σ.symm b), w455385 ⟨σ.symm b, ha⟩⟩ ⟨b, hmem ⟨b, hb'⟩⟩).1 this
  · show τ (σ.symm b) = τ b
    rw [hfix b hb]
theorem w518651 {t : ι → Ω} (ht : Algebra.IsAlgebraic (v460242 k t) Ω) (hn : IsIntegrallyClosed (w510753 k t))
    {O O' : ValuationSubring Ω} {D : Ideal (MvPolynomial ι k)} (h : w082618 O t D) (h' : w082618 O' t D) :
    ∃ τ : Ω ≃ₐ[k] Ω, (∀ i, τ (t i) = t i) ∧
      ∀ b, IsIntegral (w510753 k t) b → (O'.valuation b < 1 ↔ O.valuation (τ b) < 1) := by
  classical
  let F : IntermediateField (v460242 k t) Ω := perfectClosure (v460242 k t) Ω
  have := ht
  have : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.tower_top (K := v460242 k t) _
  have : IsAlgClosure F Ω := ⟨inferInstance, inferInstance⟩
  have : Normal F Ω := IsAlgClosure.normal F Ω
  have : IsGalois F Ω := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let res : (Ω ≃ₐ[F] Ω) → (Ω ≃ₐ[k] Ω) := fun g => (g.restrictScalars (v460242 k t)).restrictScalars k
  have hfix : ∀ (g : Ω ≃ₐ[F] Ω) i, res g (t i) = t i := fun g i =>
    (g.restrictScalars (v460242 k t)).commutes ⟨t i, subset_adjoin k _ ⟨i, rfl⟩⟩
  let B := integralClosure (w510753 k t) Ω
  have hstab : ∀ (g : Ω ≃ₐ[F] Ω) (b : Ω), b ∈ B → g b ∈ B := fun g b hb =>
    w955610.v553281 (hfix g) hb
  let act : MulSemiringAction (Ω ≃ₐ[F] Ω) B :=
    { smul := fun g b => ⟨g b, hstab g b b.2⟩
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun g => Subtype.ext (map_zero g)
      smul_add := fun g _ _ => Subtype.ext (map_add g _ _)
      smul_one := fun g => Subtype.ext (map_one g)
      smul_mul := fun g _ _ => Subtype.ext (map_mul g _ _) }
  let := act
  let : MulAction (Ω ≃ₐ[F] Ω) B := act.toDistribMulAction.toMulAction
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul (Ω ≃ₐ[F] Ω) B := continuousSMul_iff_stabilizer_isOpen.mpr fun b => by
    convert stabilizer_isOpen_of_isIntegral (K := F) (b : Ω) using 2
    ext g
    simp only [MulAction.mem_stabilizer_iff]
    exact Subtype.ext_iff
  let A := FixedPoints.subring B (Ω ≃ₐ[F] Ω)
  have : Algebra.IsInvariant A B (Ω ≃ₐ[F] Ω) := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have key : ∀ O : ValuationSubring Ω, w082618 O t D →
      ∃ P : Ideal B, P.IsPrime ∧ ∀ b : B, b ∈ P ↔ O.valuation (b : Ω) < 1 := by
    intro O hc
    let φ : B →+* O :=
      { toFun := fun b => ⟨b, v830809 hc.1 hc.2.1 b.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact ⟨(IsLocalRing.maximalIdeal O).comap φ, Ideal.comap_isPrime _ _,
      fun b => O.valuation_lt_one_iff (φ b)⟩
  obtain ⟨P, hP, w022361⟩ := key O h
  obtain ⟨Q, hQ, w544475⟩ := key O' h'
  have hR : ∀ x ∈ w510753 k t, (O.valuation x < 1 ↔ O'.valuation x < 1) := by
    intro x hx
    have hx' : x ∈ (aeval t : MvPolynomial ι k →ₐ[k] Ω).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact hx
    obtain ⟨p, rfl⟩ := hx'
    exact (h.2.2 p).symm.trans (h'.2.2 p)
  have w462571 : ∀ b : B, (∀ g : Ω ≃ₐ[F] Ω, g • b = b) → ∃ m, 0 < m ∧ (b : Ω) ^ m ∈ w510753 k t := by
    intro b hb
    have hbot : (b : Ω) ∈ (⊥ : IntermediateField F Ω) := by
      rw [← InfiniteGalois.fixedField_bot]
      rintro ⟨g, -⟩
      exact congrArg Subtype.val (hb g)
    obtain ⟨f, hf⟩ := IntermediateField.mem_bot.mp hbot
    have hF : (b : Ω) ∈ F := hf ▸ f.2
    obtain ⟨n, c, hc⟩ := (mem_perfectClosure_iff).mp hF
    refine ⟨ringExpChar (v460242 k t) ^ n, pow_pos (expChar_pos (v460242 k t) _) n, ?_⟩
    have hint : IsIntegral (w510753 k t) ((b : Ω) ^ ringExpChar (v460242 k t) ^ n) := b.2.pow _
    rw [← hc] at hint ⊢
    open IntermediateField.algebraAdjoinAdjoin in
    have hc' : IsIntegral (w510753 k t) c :=
      isIntegral_algebraMap_iff.mp hint
    open IntermediateField.algebraAdjoinAdjoin in
    obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hc'
    exact r.2
  have hPQ : Q.under A = P.under A := by
    ext a
    obtain ⟨m, hm, w367314⟩ := w462571 a.1 a.2
    change (a : B) ∈ Q ↔ (a : B) ∈ P
    rw [← hQ.pow_mem_iff_mem m hm, ← hP.pow_mem_iff_mem m hm, w544475, w022361]
    exact (hR _ w367314).symm
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A) (G := Ω ≃ₐ[F] Ω) Q P hPQ
  refine ⟨res g, hfix g, fun b hb => ?_⟩
  have w224255 : b ∈ B := hb
  rw [show O'.valuation b < 1 ↔ (⟨b, w224255⟩ : B) ∈ Q from (w544475 ⟨b, w224255⟩).symm,
    ← Ideal.smul_mem_pointwise_smul_iff (a := g), ← hg, w022361]
  rfl
end closed

section sys
variable [IsAlgClosed k] {S : w593071 k} {y : S.ι → Ω}
theorem w474246 (h : S.v893965 y) : S.w662836 y := le_of_eq h.symm
theorem w164572 (h : S.w662836 y) (τ : Ω ≃ₐ[k] Ω) : S.w662836 (τ ∘ y) := by
  intro P hP
  have h0 : aeval y P = 0 := RingHom.mem_ker.mp (h hP)
  show aeval (τ ∘ y) P = 0
  rw [← v259204, h0, map_zero]
theorem w876310 (τ : Ω ≃ₐ[k] Ω) (y : S.ι → Ω) (l : ℕ) : S.v987712^[l] (τ ∘ y) = τ ∘ S.v987712^[l] y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    have h : S.v987712 (τ ∘ y) = τ ∘ S.v987712 y := funext fun i => (v259204 τ y (S.F i)).symm
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h, ih]
theorem w850583 (h : S.w662836 y) : S.w662836 (S.v987712 y) := by
  intro P hP
  have h1 : aeval y (bind₁ S.F P) = 0 := h (S.maps P hP)
  change aeval (S.v987712 y) P = 0
  rw [← h1, aeval_bind₁]
  rfl
theorem w764205 (h : S.w662836 y) (l : ℕ) : S.w662836 (S.v987712^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact w850583 ih
omit [IsAlgClosed k] in
theorem w920097 (h : S.w662836 y) : S.v893965 y ↔ AlgebraicIndependent k (S.v749107 y) := by
  have w167635 : ∀ P : MvPolynomial (Fin S.n) k, aeval y (rename Sum.inl P) = aeval (S.v749107 y) P := fun P => by
    rw [aeval_rename]; rfl
  rw [algebraicIndependent_iff]
  constructor
  · intro hg P hP
    refine S.indep P ?_
    rw [← hg]
    exact RingHom.mem_ker.2 ((w167635 P).trans hP)
  · intro hi
    have := S.prime
    let φ : S.R ⧸ S.I →+* Ω :=
      Ideal.Quotient.lift S.I (aeval y : S.R →ₐ[k] Ω).toRingHom fun a ha => RingHom.mem_ker.1 (h ha)
    let g : MvPolynomial (Fin S.n) k →+* S.R ⧸ S.I :=
      (Ideal.Quotient.mk S.I).comp (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
    let _ : Algebra (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := g.toAlgebra
    have hX : ∀ j, IsIntegral (MvPolynomial (Fin S.n) k) (Ideal.Quotient.mk S.I (X j)) := by
      rintro (i | j)
      · refine ⟨Polynomial.X - Polynomial.C (X i), Polynomial.monic_X_sub_C _, ?_⟩
        simp [RingHom.algebraMap_toAlgebra, g]
      · obtain ⟨χ, w295639, hχ⟩ := S.integral j
        refine ⟨χ, w295639, ?_⟩
        have e := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
          (Ideal.Quotient.mk S.I) (X (.inr j))
        rw [Ideal.Quotient.eq_zero_iff_mem.2 hχ] at e
        exact e.symm
    have : Algebra.IsIntegral (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := by
      constructor
      intro b
      obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective b
      induction Q using MvPolynomial.induction_on with
      | C c =>
        have : Ideal.Quotient.mk S.I (C c) = algebraMap (MvPolynomial (Fin S.n) k) _ (C c) := by
          simp [RingHom.algebraMap_toAlgebra, g]
        rw [this]
        exact isIntegral_algebraMap
      | add p q hp hq => rw [map_add]; exact hp.add hq
      | mul_X p j hp => rw [map_mul]; exact hp.mul (hX j)
    have w441061 : Ideal.under (MvPolynomial (Fin S.n) k) (RingHom.ker φ) = ⊥ := by
      refine eq_bot_iff.2 fun P hP => (Ideal.mem_bot).2 (hi P ?_)
      rw [← w167635]
      exact hP
    have hbot := Ideal.eq_bot_of_under_eq_bot w441061
    refine le_antisymm (fun Q hQ => ?_) h
    have hQ' : Ideal.Quotient.mk S.I Q ∈ RingHom.ker φ := RingHom.mem_ker.2 (RingHom.mem_ker.1 hQ)
    rwa [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hQ'
omit [IsAlgClosed k] in
theorem w379828 (h : S.w662836 y) (j : S.ι) : IsIntegral (w510753 k (S.v749107 y)) (y j) := by
  rcases j with i | j
  · exact isIntegral_algebraMap (x := (⟨y (.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩ : w510753 k (S.v749107 y)))
  · obtain ⟨χ, w295639, hχ⟩ := S.integral j
    let φ : MvPolynomial (Fin S.n) k →+* w510753 k (S.v749107 y) :=
      ((aeval (S.v749107 y)).codRestrict (w510753 k (S.v749107 y)) fun p => by
        change _ ∈ Algebra.adjoin k (Set.range (S.v749107 y))
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩).toRingHom
    refine ⟨χ.map φ, w295639.map φ, ?_⟩
    have hφ : (algebraMap (w510753 k (S.v749107 y)) Ω).comp φ = (aeval y : S.R →ₐ[k] Ω).toRingHom.comp
        (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom :=
      RingHom.ext fun p => by
        change aeval (S.v749107 y) p = aeval y (rename Sum.inl p)
        rw [aeval_rename]; rfl
    have e := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
      (aeval y : S.R →ₐ[k] Ω).toRingHom (X (.inr j))
    have e0 : (aeval y : S.R →ₐ[k] Ω).toRingHom
        (χ.eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom (X (.inr j))) = 0 :=
      RingHom.mem_ker.1 (h hχ)
    rw [e0] at e
    rw [Polynomial.eval₂_map, hφ]
    simpa using e.symm
omit [IsAlgClosed k] in
theorem w204347 (h : S.w662836 y) (i : Fin S.n) :
    IsIntegral (w510753 k (S.v749107 (S.v987712 y))) (y (.inl i)) := by
  by_contra hb
  obtain ⟨V, hV, w632953⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure (w510753 k (S.v749107 (S.v987712 y))) Ω).toSubring) (x := y (.inl i)) hb
  have hmem : ∀ a ∈ w510753 k (S.v749107 (S.v987712 y)), a ∈ V := fun a ha =>
    hV (isIntegral_algebraMap (x := (⟨a, ha⟩ : w510753 k (S.v749107 (S.v987712 y)))))
  have hp := S.pole Ω y V (fun c => hmem _ (Subalgebra.algebraMap_mem _ c)) h
  have hl : w874281 V (fun j => aeval y (S.F (.inl j))) ≤ 1 :=
    Finset.sup_le fun j _ => (V.valuation_le_one_iff _).2 (hmem _ (Algebra.subset_adjoin ⟨j, rfl⟩))
  have hr : 1 < w874281 V (fun j => y (.inl j)) :=
    lt_of_lt_of_le (lt_of_not_ge fun h' => w632953 ((V.valuation_le_one_iff _).1 h'))
      (Finset.le_sup (f := fun j => V.valuation (y (.inl j))) (Finset.mem_univ i))
  rw [max_eq_left hl, max_eq_right hr.le] at hp
  exact (one_lt_pow₀ hr (by have := S.two_le; omega)).ne hp
omit [IsAlgClosed k] in
theorem w988274 {n : ℕ} {x u : Fin n → Ω} (hu : ∀ i, IsAlgebraic (w510753 k x) (u i))
    (hx : ∀ i, IsAlgebraic (w510753 k u) (x i)) : AlgebraicIndependent k x ↔ AlgebraicIndependent k u := by
  have key : ∀ {a b : Fin n → Ω}, (∀ i, IsAlgebraic (w510753 k a) (b i)) → (∀ i, IsAlgebraic (w510753 k b) (a i)) →
      AlgebraicIndependent k a → AlgebraicIndependent k b := by
    intro a b hb ha hai
    let M := AlgebraicIndependent.matroid k Ω
    have w005232 : ∀ {c e : Fin n → Ω}, (∀ i, IsAlgebraic (w510753 k c) (e i)) → Set.range e ⊆ M.closure (Set.range c) := by
      rintro c e hce _ ⟨i, rfl⟩
      rw [AlgebraicIndependent.matroid_closure_eq]
      exact (Subalgebra.mem_algebraicClosure _ _).2 (hce i)
    have hrk : M.eRk (Set.range a) = M.eRk (Set.range b) := by
      rw [← M.eRk_closure_eq (Set.range a), ← M.eRk_closure_eq (Set.range b),
        (M.closure_subset_closure_of_subset_closure (w005232 ha)).antisymm
          (M.closure_subset_closure_of_subset_closure (w005232 hb))]
    have hia : M.Indep (Set.range a) := AlgebraicIndependent.matroid_indep_iff.2
      ((algebraicIndependent_subtype_range hai.injective).2 hai)
    have w284325 : M.eRk (Set.range a) = n := by
      rw [hia.eRk_eq_encard, hai.injective.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    have hfin : (Set.range b).Finite := Set.finite_range b
    have hle : (Set.range b).encard ≤ n := by
      rw [← hfin.cast_ncard_eq, Nat.cast_le, ← Nat.card_coe_set_eq]
      simpa using Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := b))
    have w758808 : M.eRk (Set.range b) = (Set.range b).encard :=
      le_antisymm (M.eRk_le_encard _) (hle.trans (hrk ▸ w284325).ge)
    have hinj : Function.Injective b := by
      have hcard : Nat.card (Fin n) ≤ Nat.card (Set.range b) := by
        rw [Nat.card_coe_set_eq, ← Nat.cast_le (α := ℕ∞), hfin.cast_ncard_eq, ← w758808, ← hrk, w284325]
        simp
      have := (Set.rangeFactorization_surjective (f := b)).bijective_of_nat_card_le hcard
      intro i j hij
      exact this.1 (Subtype.ext hij)
    exact (algebraicIndependent_subtype_range hinj).1 (AlgebraicIndependent.matroid_indep_iff.1
      ((Matroid.indep_iff_eRk_eq_encard_of_finite hfin).2 w758808))
  exact ⟨key hu hx, key hx hu⟩
theorem w982593 (h : S.w662836 y) : S.v893965 (S.v987712 y) ↔ S.v893965 y := by
  have h1 : S.w662836 (S.v987712 y) := w764205 h 1
  rw [w920097 h1, w920097 h]
  refine (w988274 (fun i => ?_) (fun i => ?_)).symm
  · exact (w821641 (w379828 h) (w463202 y (S.F (.inl i)))).isAlgebraic
  · exact (w204347 h i).isAlgebraic
theorem w346111 (h : S.w662836 y) (l : ℕ) : S.v893965 (S.v987712^[l] y) ↔ S.v893965 y := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply', w982593 (w764205 h l), ih]
theorem w355695 (y : S.ι → Ω) : w001567 k (S.v987712 y) = S.push (w001567 k y) := by
  ext P
  simp only [w001567, w593071.push, Ideal.mem_comap, RingHom.mem_ker, aeval_bind₁]
  exact Iff.rfl

theorem w632849 (y : S.ι → Ω) (l : ℕ) : w001567 k (S.v987712^[l] y) = S.push^[l] (w001567 k y) := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, w355695]
theorem w029557 (y : S.ι → Ω) (l : ℕ) (i) : S.v987712^[l] y i ∈ w510753 k y := by
  induction l generalizing i with
  | zero => exact Algebra.subset_adjoin ⟨i, rfl⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    have hle : w510753 k (S.v987712^[l] y) ≤ w510753 k y := Algebra.adjoin_le (Set.range_subset_iff.2 ih)
    refine hle ?_
    show S.v987712 (S.v987712^[l] y) i ∈ Algebra.adjoin k (Set.range (S.v987712^[l] y))
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨S.F i, rfl⟩
omit [IsAlgClosed k] in
theorem w316269 (A : Subalgebra k Ω) {x : Ω}
    (hx : ∀ V : ValuationSubring Ω, (A : Set Ω) ⊆ V → x ∈ V) : IsIntegral A x := by
  have h1 : x ∈ (⨅ V : {V : ValuationSubring Ω // (A : Set Ω) ⊆ V.toSubring}, V.1.toSubring) :=
    Subring.mem_iInf.mpr fun V => hx V.1 V.2
  rw [iInf_valuationSubring_superset] at h1
  have h2 : Subring.closure (A : Set Ω) = A.toSubring := Subring.closure_eq A.toSubring
  rw [h2] at h1
  exact h1

omit [IsAlgClosed k] in
theorem w167910 (h : S.w662836 y) (i : S.ι) : IsIntegral (w510753 k (S.v987712 y)) (y i) := by
  apply w316269
  intro V hV
  have hO : Over k V := fun c => hV (Subalgebra.algebraMap_mem _ c)
  have happ : ∀ j, S.v987712 y j ∈ V := fun j => hV (Algebra.subset_adjoin ⟨j, rfl⟩)
  have w937357 := S.pole Ω y V hO h
  have hl : max 1 (w874281 V fun j => aeval y (S.F (.inl j))) = 1 := by
    refine max_eq_left (Finset.sup_le fun j _ => ?_)
    exact (V.valuation_le_one_iff _).mpr (happ (.inl j))
  rw [hl] at w937357
  have hm : max 1 (w874281 V fun j => y (.inl j)) ≤ 1 := by
    by_contra hc
    have h1 : 1 < max 1 (w874281 V fun j => y (.inl j)) := lt_of_not_ge hc
    have := one_lt_pow' h1 (by have := S.two_le; omega : S.d ≠ 0)
    rw [← w937357] at this
    exact lt_irrefl _ this
  have hinl : ∀ j, y (.inl j) ∈ V := fun j =>
    (V.valuation_le_one_iff _).mp ((Finset.le_sup (f := fun j => V.valuation (y (.inl j)))
      (Finset.mem_univ j)).trans ((le_max_right _ _).trans hm))
  rcases i with j | j
  · exact hinl j
  · obtain ⟨χ, hχ, w277272⟩ := S.integral j
    refine v830809 (t := fun j => y (.inl j)) hO hinl ?_
    let φ : MvPolynomial (Fin S.n) k →+* w510753 k (fun j => y (.inl j)) :=
      (aeval fun m => (⟨y (.inl m), Algebra.subset_adjoin ⟨m, rfl⟩⟩ : w510753 k (fun j => y (.inl j)))).toRingHom
    refine ⟨χ.map φ, hχ.map φ, ?_⟩
    have h0 : aeval y (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 := h w277272
    rw [show ∀ P, aeval y P = (aeval y).toRingHom P from fun _ => rfl, Polynomial.hom_eval₂] at h0
    rw [Polynomial.eval₂_map]
    convert h0 using 2
    · refine MvPolynomial.ringHom_ext (fun c => ?_) (fun m => ?_) <;> simp [φ]
    · simp

theorem w045944 (h : S.w662836 y) (l : ℕ) (i) : IsIntegral (w510753 k (S.v987712^[l] y)) (y i) := by
  induction l with
  | zero => exact isIntegral_algebraMap (R := w510753 k y) (x := ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
  | succ l ih =>
    refine w821641 (y := S.v987712^[l] y) (fun j => ?_) ih
    rw [Function.iterate_succ_apply']
    exact w167910 (w764205 h l) j
theorem w885006 {κ ι' Φ : Type} [Field κ] [Field Φ] [Algebra κ Φ] {O : ValuationSubring Φ}
    {t : ι' → Φ} {E : Ideal (MvPolynomial ι' κ)} (h : w082618 O t E) (F : ι' → MvPolynomial ι' κ) :
    w082618 O (fun i => aeval t (F i)) (E.comap (bind₁ F)) := by
  refine ⟨h.1, fun i => v830809 h.1 h.2.1 (w463202 t (F i)), fun P => ?_⟩
  rw [Ideal.mem_comap, h.2.2, aeval_bind₁]

theorem w640211 {κ A : Type} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A]
    (T : Subalgebra κ A) [Algebra.IsAlgebraic T A] : Algebra.trdeg κ T = Algebra.trdeg κ A := by
  rw [← trdeg_add_eq κ T (A := A), trdeg_eq_zero (R := T) (A := A), add_zero]

theorem w158663 {κ ι' Φ : Type} [Field κ] [Field Φ] [Algebra κ Φ] (t : ι' → Φ) :
    Algebra.trdeg κ (MvPolynomial ι' κ ⧸ w001567 κ t) = Algebra.trdeg κ (w510753 κ t) :=
  ((Ideal.quotientKerEquivRange (aeval t : MvPolynomial ι' κ →ₐ[κ] Φ)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval κ t).symm)).trdeg_eq

theorem w780005 {κ ι' Φ : Type} [Field κ] [Field Φ] [Algebra κ Φ] {t u : ι' → Φ}
    (hu : w510753 κ u ≤ w510753 κ t) (ht : ∀ i, IsIntegral (w510753 κ u) (t i)) :
    Algebra.trdeg κ (w510753 κ u) = Algebra.trdeg κ (w510753 κ t) := by
  set U := w510753 κ t
  set T : Subalgebra κ U := (w510753 κ u).comap U.val
  have hint : ∀ x ∈ U, IsIntegral (w510753 κ u) x := by
    have hle : U ≤ (integralClosure (w510753 κ u) Φ).restrictScalars κ :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact ht i)
    exact fun x hx => hle hx
  let f : T →ₐ[κ] w510753 κ u := (U.val.comp T.val).codRestrict (w510753 κ u) fun x => x.2
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab => ?_, fun x => ⟨⟨⟨x, hu x.2⟩, x.2⟩, rfl⟩⟩
    apply Subtype.ext; apply Subtype.ext
    have := congrArg Subtype.val hab
    exact this
  have : Algebra.IsAlgebraic T U := ⟨fun x =>
    (hint x x.2).isAlgebraic.of_ringHom_of_comp_eq (f : T →+* w510753 κ u) U.val hf.2 Subtype.val_injective
      (by ext; rfl)⟩
  rw [← (AlgEquiv.ofBijective f hf).trdeg_eq]
  exact w640211 T

theorem w554226 {O : ValuationSubring Ω} {D : Ideal S.R} (h : w082618 O y D) (hD : S.v445937 D) (l : ℕ) :
    w082618 O (S.v987712^[l] y) (S.push^[l] D) ∧ S.v445937 (S.push^[l] D) := by
  refine ⟨?_, ?_⟩
  · induction l with
    | zero => exact h
    | succ l ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact w885006 ih S.F
  · obtain ⟨K, _, _, _, z, hz⟩ := v950857 hD.1
    subst hz
    have hz : S.w662836 z := hD.2.1
    rw [← w632849]
    refine ⟨RingHom.ker_isPrime _, w764205 hz l, ?_⟩
    have e : Algebra.trdeg k (S.R ⧸ w001567 k (S.v987712^[l] z)) = _ := w158663 _
    have e' : Algebra.trdeg k (S.R ⧸ w001567 k z) = _ := w158663 _
    rw [e, ← hD.2.2, e', w780005 (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact w029557 z l i))
      (w045944 hz l)]
theorem w101760 (h : S.v893965 y) : IsIntegrallyClosed (w510753 k y) := by
  have w441061 : S.I = RingHom.ker (aeval y : S.R →ₐ[k] Ω).rangeRestrict := by
    rw [AlgHom.ker_rangeRestrict]; exact h.symm
  let e : (S.R ⧸ S.I) ≃+* (aeval y : S.R →ₐ[k] Ω).range :=
    (Ideal.quotEquivOfEq w441061).trans
      (Ideal.quotientKerAlgEquivOfSurjective (AlgHom.rangeRestrict_surjective (aeval y))).toRingEquiv
  have := S.normal
  have : IsIntegrallyClosed (aeval y : S.R →ₐ[k] Ω).range := IsIntegrallyClosed.of_equiv e
  show IsIntegrallyClosed (Algebra.adjoin k (Set.range y))
  rw [Algebra.adjoin_range_eq_range_aeval]
  infer_instance
theorem w365885 (h : S.v893965 y) : AlgebraicIndependent k (S.v749107 y) := by
  rw [algebraicIndependent_iff]
  intro P hP
  apply S.indep P
  rw [← h]
  change aeval y (rename Sum.inl P) = 0
  rw [aeval_rename]
  exact hP
theorem w282439 (h : S.w662836 y) (j) : IsIntegral (w510753 k (S.v749107 y)) (y j) := by
  rcases j with i | j
  · exact isIntegral_algebraMap (R := w510753 k (S.v749107 y)) (x := ⟨S.v749107 y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
  · obtain ⟨χ, hm, hχ⟩ := S.integral j
    let φ : MvPolynomial (Fin S.n) k →ₐ[k] w510753 k (S.v749107 y) :=
      aeval fun i => ⟨S.v749107 y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    refine ⟨χ.map φ.toRingHom, hm.map _, ?_⟩
    have h0 : aeval y (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 := h hχ
    rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h0
    rw [Polynomial.eval₂_map]
    convert h0 using 2
    · refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
      · simp [φ]
      · simp [φ, w593071.v749107]
    · simp
theorem w709735 (h : S.w662836 y) {O : ValuationSubring Ω} (hO : Over k O) (l : ℕ) :
    max 1 (w874281 O (S.v749107 (S.v987712^[l] y))) = max 1 (w874281 O (S.v749107 y)) ^ S.d ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← ih]
    exact S.pole Ω (S.v987712^[l] y) O hO (w764205 h l)
theorem w690157 (S : w593071 k) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (y : S.ι → Ω),
    S.v893965 y ∧ Algebra.IsAlgebraic (S.w397363 y) Ω := by
  have := S.prime
  let A := S.R ⧸ S.I
  let L := FractionRing A
  let f : A →ₐ[k] AlgebraicClosure L := IsScalarTower.toAlgHom k A (AlgebraicClosure L)
  have hf : Function.Injective f := by
    show Function.Injective (algebraMap A (AlgebraicClosure L))
    rw [IsScalarTower.algebraMap_eq A L (AlgebraicClosure L)]
    exact (algebraMap L (AlgebraicClosure L)).injective.comp (IsFractionRing.injective A L)
  let y : S.ι → AlgebraicClosure L := fun i => f (Ideal.Quotient.mk S.I (X i))
  have hy : aeval y = f.comp (Ideal.Quotient.mkₐ k S.I) := by
    ext i
    rw [aeval_X]
    rfl
  refine ⟨AlgebraicClosure L, inferInstance, inferInstance, inferInstance, y, ?_, ?_⟩
  · ext P
    simp only [w001567, RingHom.mem_ker]
    rw [hy, AlgHom.comp_apply, ← map_zero f, hf.eq_iff, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
  · have hA : ∀ x : A, algebraMap A (AlgebraicClosure L) x ∈ S.w397363 y := by
      intro x
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
      have : algebraMap A (AlgebraicClosure L) (Ideal.Quotient.mk S.I P) = aeval y P := by
        rw [hy]; rfl
      rw [this, w593071.w397363, IntermediateField.mem_adjoin_range_iff]
      exact ⟨P, 1, by simp⟩
    have hL : ∀ a : L, algebraMap L (AlgebraicClosure L) a ∈ S.w397363 y := by
      intro a
      obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) a
      change algebraMap L _ (IsLocalization.mk' L x s) ∈ _
      rw [IsFractionRing.mk'_eq_div, map_div₀, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
      exact div_mem (hA x) (hA s)
    let _ : Algebra L (S.w397363 y) := ((algebraMap L (AlgebraicClosure L)).codRestrict (S.w397363 y) hL).toAlgebra
    have : IsScalarTower L (S.w397363 y) (AlgebraicClosure L) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact Algebra.IsAlgebraic.extendScalars (R := L) (RingHom.injective _)
theorem w692884 {K : Type} [Field K] [Algebra k K] (S : w593071 k) {z : S.ι → K} (hz : S.w662836 z)
    (j : Fin S.M) {χ : Polynomial (MvPolynomial (Fin S.n) k)}
    (hχ : χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j)) ∈ S.I) :
    (χ.map (aeval (S.v749107 z)).toRingHom).IsRoot (z (.inr j)) := by
  have h0 := RingHom.mem_ker.mp (hz hχ)
  have hcomp : (aeval z : S.R →ₐ[k] K).toRingHom.comp (rename Sum.inl : _ →ₐ[k] S.R).toRingHom =
      (aeval (S.v749107 z)).toRingHom := RingHom.ext fun p => by
    simp [aeval_rename]; rfl
  have h1 := Polynomial.hom_eval₂ χ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom
    (aeval z : S.R →ₐ[k] K).toRingHom (X (Sum.inr j))
  have h2 : (aeval z : S.R →ₐ[k] K).toRingHom (X (Sum.inr j)) = z (.inr j) := aeval_X _ _
  rw [hcomp, h2] at h1
  rw [Polynomial.IsRoot, Polynomial.eval_map, ← h1]
  exact h0

theorem w009835 (S : w593071 k) : ∃ C : ℕ, ∀ (K : Type) [Field K] [Algebra k K] (w : Fin S.n → K),
    {z | S.w662836 z ∧ S.v749107 z = w}.Finite ∧ {z | S.w662836 z ∧ S.v749107 z = w}.ncard ≤ C := by
  classical
  choose χ w295639 hχ using S.integral
  refine ⟨∏ j, (χ j).natDegree, fun K _ _ w => ?_⟩
  let p : Fin S.M → Polynomial K := fun j => (χ j).map (aeval w).toRingHom
  let T : Finset (Fin S.M → K) := Fintype.piFinset fun j => (p j).roots.toFinset
  have hsub : {z | S.w662836 z ∧ S.v749107 z = w} ⊆ (fun g => Sum.elim w g) '' (T : Set (Fin S.M → K)) := by
    rintro z ⟨hz, rfl⟩
    refine ⟨fun j => z (.inr j), ?_, ?_⟩
    · simp only [T, Finset.mem_coe, Fintype.mem_piFinset, Multiset.mem_toFinset]
      intro j
      exact (Polynomial.mem_roots ((w295639 j).map _).ne_zero).2 (w692884 S hz j (hχ j))
    · funext i
      cases i <;> rfl
  have hfin : ((fun g => Sum.elim w g) '' (T : Set (Fin S.M → K))).Finite := (Finset.finite_toSet _).image _
  refine ⟨hfin.subset hsub, ?_⟩
  calc {z | S.w662836 z ∧ S.v749107 z = w}.ncard
      ≤ ((fun g => Sum.elim w g) '' (T : Set (Fin S.M → K))).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ (T : Set (Fin S.M → K)).ncard := Set.ncard_image_le (Finset.finite_toSet _)
    _ = ∏ j, (p j).roots.toFinset.card := by rw [Set.ncard_coe_finset, Fintype.card_piFinset]
    _ ≤ ∏ j, (χ j).natDegree := Finset.prod_le_prod fun j _ =>
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans (Polynomial.natDegree_map_le ..)
theorem w582995 (h : S.w662836 y) : ∃ a₀ : ℕ, ∀ b ∈ S.w397363 y, (minpoly (v460242 k (S.v749107 y)) b).natDegree ≤ a₀ := by
  let L : IntermediateField (v460242 k (S.v749107 y)) Ω := IntermediateField.adjoin (v460242 k (S.v749107 y)) (Set.range y)
  have hint : ∀ j, IsIntegral (v460242 k (S.v749107 y)) (y j) := fun j =>
    IsIntegral.map_of_comp_eq
      (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin k (Set.range (S.v749107 y)))).toRingHom
      (RingHom.id Ω) rfl (w282439 h j)
  have : FiniteDimensional (v460242 k (S.v749107 y)) L :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨j, rfl⟩; exact hint j)
  refine ⟨Module.finrank (v460242 k (S.v749107 y)) L, fun b hb => ?_⟩
  have hle : S.w397363 y ≤ L.restrictScalars k := by
    rw [w593071.w397363, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact IntermediateField.subset_adjoin (v460242 k (S.v749107 y)) _ ⟨j, rfl⟩
  have : Module.Free (v460242 k (S.v749107 y)) L := Module.Free.of_divisionRing _ _
  have w795580 := minpoly.natDegree_le (A := v460242 k (S.v749107 y)) (⟨b, hle hb⟩ : L)
  rwa [IntermediateField.minpoly_eq] at w795580
omit [IsAlgClosed k] in
theorem w268896 (y : ι → Ω) :
    adjoin k (Set.range fun i => (⟨y i, subset_adjoin k _ ⟨i, rfl⟩⟩ : v460242 k y)) = ⊤ := by
  apply IntermediateField.map_injective (v460242 k y).val
  rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  rfl

theorem w461308 (h : S.v893965 y) : Algebra.trdeg k (S.w397363 y) = S.n := by
  let t : S.ι → S.w397363 y := fun i => ⟨y i, subset_adjoin k _ ⟨i, rfl⟩⟩
  let x : Fin S.n → S.w397363 y := fun i => t (.inl i)
  have hind : AlgebraicIndependent k x := AlgebraicIndependent.of_comp (S.w397363 y).val (w365885 h)
  have hx : ∀ i, IsAlgebraic (adjoin k (Set.range x)) (t i) := by
    rintro (i | j)
    · exact isAlgebraic_algebraMap (⟨x i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range x))
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      have h0 : aeval y (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 := by
        rw [w593071.v893965] at h
        rw [← h] at hχ
        exact hχ
      let φ : MvPolynomial (Fin S.n) k →ₐ[k] adjoin k (Set.range x) :=
        aeval fun i => ⟨x i, subset_adjoin k _ ⟨i, rfl⟩⟩
      refine IsIntegral.isAlgebraic ⟨χ.map φ.toRingHom, hm.map _, ?_⟩
      apply (algebraMap (S.w397363 y) Ω).injective
      rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, map_zero, ← h0, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
      congr 1
      · apply MvPolynomial.ringHom_ext <;> intro <;> simp [φ, x, t]
      · simp [t]
  have halg : Algebra.IsAlgebraic (adjoin k (Set.range x)) (S.w397363 y) := by
    refine ⟨fun b => ?_⟩
    have hb : b ∈ adjoin k (Set.range t) := (w268896 (k := k) y).symm ▸ trivial
    have hle : adjoin k (Set.range t) ≤
        (algebraicClosure (adjoin k (Set.range x)) (S.w397363 y)).restrictScalars k := by
      rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact mem_algebraicClosure_iff.2 (hx i)
    exact mem_algebraicClosure_iff.1 (hle hb)
  rw [← Cardinal.mk_fin S.n]
  exact ((hind.isTranscendenceBasis_iff_isAlgebraic.2
    (IntermediateField.isAlgebraic_adjoin_iff_top.1 halg)).cardinalMk_eq_trdeg).symm

theorem w120239 (h : S.v893965 y) {O : ValuationSubring Ω} {D : Ideal S.R} (hD : S.v445937 D) (hc : w082618 O y D) :
    ∃ v : w877358 k (S.w397363 y), O.comap (algebraMap (S.w397363 y) Ω) = w770264 v := by
  let t : S.ι → S.w397363 y := fun i => ⟨y i, subset_adjoin k _ ⟨i, rfl⟩⟩
  have : FiniteDimensional (adjoin k (Set.range t)) (S.w397363 y) := by
    have key : adjoin k (Set.range t) = ⊤ := w268896 y
    generalize adjoin k (Set.range t) = F at key ⊢
    subst key
    have := Module.Free.of_divisionRing (⊤ : IntermediateField k (S.w397363 y)) (S.w397363 y)
    exact Module.finite_of_finrank_eq_succ IntermediateField.finrank_top
  obtain ⟨hO, w598112, hD'⟩ := hc
  have hc' : w082618 (O.comap (algebraMap (S.w397363 y) Ω)) t D := by
    refine ⟨fun c => hO c, fun i => w598112 i, fun P => ?_⟩
    rw [hD' P, w717867]
    have : algebraMap (S.w397363 y) Ω (aeval t P) = aeval y P := by
      change (S.w397363 y).val (aeval t P) = _
      rw [MvPolynomial.comp_aeval_apply]
      rfl
    rw [this]
  obtain ⟨v, w573381, -⟩ := w923763 t _ D hc' (by rw [w461308 h]; exact hD.2.2)
  exact ⟨v, w573381.symm⟩
theorem w552794 {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K]
    [Algebra F L] (f : K →ₐ[F] L) (s : Set K) {x : K} :
    IsAlgebraic (Algebra.adjoin F (f '' s)) (f x) ↔ IsAlgebraic (Algebra.adjoin F s) x := by
  let e : Algebra.adjoin F s ≃ₐ[F] Algebra.adjoin F (f '' s) :=
    (Subalgebra.equivMapOfInjective _ f f.toRingHom.injective).trans
      (Subalgebra.equivOfEq _ _ (AlgHom.map_adjoin f s))
  exact isAlgebraic_ringHom_iff_of_comp_eq e (f : K →+* L) f.toRingHom.injective (by ext; rfl)

theorem w474887 {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K]
    [Algebra F L] (f : K →ₐ[F] L) (s : Set K) {x : K} (hx : IsIntegral (Algebra.adjoin F s) x) :
    IsIntegral (Algebra.adjoin F (f '' s)) (f x) := by
  let e : Algebra.adjoin F s ≃ₐ[F] Algebra.adjoin F (f '' s) :=
    (Subalgebra.equivMapOfInjective _ f f.toRingHom.injective).trans
      (Subalgebra.equivOfEq _ _ (AlgHom.map_adjoin f s))
  exact IsIntegral.map_of_comp_eq (e : Algebra.adjoin F s →+* Algebra.adjoin F (f '' s)) (f : K →+* L)
    (by ext; rfl) hx

theorem w250520 (h : S.v893965 y) {O : ValuationSubring Ω} {D : Ideal S.R} (hD : S.v445937 D) (hc : w082618 O y D) {b : Ω}
    (hb : b ∈ O) (hb' : IsAlgebraic (S.w397363 y) b) :
    ∃ s, O.valuation s = 1 ∧ IsIntegral (w510753 k y) s ∧ IsIntegral (w510753 k y) (s * b) := by
  set K : IntermediateField k Ω := IntermediateField.adjoin k (insert b (Set.range y)) with hK
  have w275887 : ∀ i, y i ∈ K := fun i =>
    IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have w791419 : b ∈ K := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  let t : S.ι → K := fun i => ⟨y i, w275887 i⟩
  let b₀ : K := ⟨b, w791419⟩
  let f : K →ₐ[k] Ω := K.val
  have hft : f '' Set.range t = Set.range y := by
    rw [← Set.range_comp]; rfl
  have hb₀ : IsAlgebraic (Algebra.adjoin k (Set.range t)) b₀ := by
    rw [← w552794 f, hft]
    exact IntermediateField.isAlgebraic_adjoin_iff.1 hb'
  have htop : IntermediateField.adjoin k (insert b₀ (Set.range t)) = ⊤ := by
    apply IntermediateField.map_injective f
    rw [IntermediateField.adjoin_map, Set.image_insert_eq, hft, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  have hfin : FiniteDimensional (IntermediateField.adjoin k (Set.range t)) K := by
    have h1 := IntermediateField.adjoin.finiteDimensional
      (IntermediateField.isAlgebraic_adjoin_iff.2 hb₀).isIntegral
    have h2 : (IntermediateField.adjoin k (Set.range t))⟮b₀⟯ = ⊤ := by
      apply IntermediateField.restrictScalars_injective k
      rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, Set.union_singleton, htop]
    rw [h2] at h1
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have w592256 : Algebra.trdeg k K = S.n := by
    let p : Fin S.n → K := fun i => t (.inl i)
    have hp : AlgebraicIndependent k p := AlgebraicIndependent.of_comp f (w365885 h)
    have hfp : f '' Set.range p = Set.range (S.v749107 y) := by
      rw [← Set.range_comp]; rfl
    have w320137 : ∀ j, IsAlgebraic (Algebra.adjoin k (Set.range p)) (t j) := fun j => by
      rw [← w552794 f, hfp]
      exact (w282439 (w474246 h) j).isAlgebraic
    have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range p)) K := ⟨fun a => by
      have ha : IsAlgebraic (Algebra.adjoin k (insert b₀ (Set.range t))) a := by
        rw [← IntermediateField.isAlgebraic_adjoin_iff]
        exact isAlgebraic_algebraMap
          (⟨a, by rw [htop]; trivial⟩ : IntermediateField.adjoin k (insert b₀ (Set.range t)))
      refine ha.adjoin_of_forall_isAlgebraic fun x hx => ?_
      rcases hx.1 with rfl | ⟨j, rfl⟩
      · exact hb₀.adjoin_of_forall_isAlgebraic fun x hx => by
          obtain ⟨j, rfl⟩ := hx.1
          exact w320137 j
      · exact w320137 j⟩
    rw [← (hp.isTranscendenceBasis_iff_isAlgebraic.2 halg).cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hc' : w082618 (O.comap (f : K →+* Ω)) t D := by
    refine ⟨fun c => ?_, fun i => hc.2.1 i, fun P => ?_⟩
    · rw [ValuationSubring.mem_comap]
      exact (f.commutes c).symm ▸ hc.1 c
    · rw [hc.2.2 P, w717867]
      have : f (aeval t P) = aeval y P := by
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
      exact Iff.of_eq (congrArg (fun a => O.valuation a < 1) this.symm)
  obtain ⟨v, w573381, hon⟩ := w923763 t _ D hc' (by rw [hD.2.2, w592256])
  have hg : v.w961495 b₀ 0 := by
    rw [v.w000389, ← Valuation.mem_valuationSubring_iff]
    change b₀ ∈ w770264 v
    rw [w573381]
    exact hb
  obtain ⟨s, hs1, w344415, w874173⟩ := w160464 t hon hg
  refine ⟨f s, ?_, ?_, ?_⟩
  · have heq : v.val.IsEquiv (O.comap (f : K →+* Ω)).valuation := by
      rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation]
      exact w573381
    have h1 : (O.comap (f : K →+* Ω)).valuation s = 1 := by
      rw [← map_one (O.comap (f : K →+* Ω)).valuation, ← heq.eq_iff, hs1, map_one]
    have h2 := w042375 (f : K →+* Ω) O s 1
    have h3 := w042375 (f : K →+* Ω) O 1 s
    simp only [h1, map_one, le_refl, true_iff] at h2 h3
    exact le_antisymm h2 h3
  · have := w474887 f _ w344415
    rwa [hft] at this
  · have := w474887 f _ w874173
    rwa [hft, map_mul] at this
theorem w512738 {κ K L ι' : Type} [Field κ] [Field K] [Field L] [Algebra κ K] [Algebra κ L]
    (f : K →ₐ[κ] L) (u : ι' → K) (b : K) : IsIntegral (Algebra.adjoin κ (Set.range (f ∘ u))) (f b) ↔
      IsIntegral (Algebra.adjoin κ (Set.range u)) b := by
  have hA : ∀ a, a ∈ Algebra.adjoin κ (Set.range (f ∘ u)) ↔ ∃ a' ∈ Algebra.adjoin κ (Set.range u), f a' = a := by
    intro a
    rw [Set.range_comp, Algebra.adjoin_image]
    exact Subalgebra.mem_map
  rw [D.w466619, D.w466619]
  constructor
  · intro H O hO
    obtain ⟨O', w494166⟩ := w141057 (f : K →+* L) O
    have hb : b ∈ O'.comap (f : K →+* L) := H O' fun a ha => by
      obtain ⟨a', ha', rfl⟩ := (hA a).1 ha
      have : a' ∈ O'.comap (f : K →+* L) := w494166 ▸ hO a' ha'
      exact this
    rwa [w494166] at hb
  · intro H O hO
    exact H (O.comap (f : K →+* L)) fun a ha => hO _ ((hA _).2 ⟨a, ha, rfl⟩)

theorem w265112 {κ K : Type} [Field κ] [Field K] [Algebra κ K] (v : w877358 κ K) (a : K) :
    (w770264 v).valuation a < 1 ↔ v.val a < 1 :=
  (Valuation.isEquiv_valuation_valuationSubring v.val).lt_one_iff_lt_one.symm

theorem w021971 {κ K : Type} [Field κ] [Field K] [Algebra κ K] (v : w877358 κ K) {a : K}
    (ha : a ∈ w770264 v) : v040221 v a = 0 ↔ v.val a < 1 := by
  simp only [v040221, ha, dite_true]
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, ← w265112]

theorem w921603 {κ K ι' : Type} [Field κ] [Field K] [Algebra κ K] (v : w877358 κ K) (u : ι' → K)
    (hu : ∀ i, u i ∈ w770264 v) (P : MvPolynomial ι' κ) :
    aeval u P ∈ w770264 v ∧ aeval (fun i => v040221 v (u i)) P = v040221 v (aeval u P) := by
  have w418967 : ∀ a (h : a ∈ w770264 v), v040221 v a = IsLocalRing.residue (w770264 v) ⟨a, h⟩ := fun a h => by simp only [v040221, h, dite_true]
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨by simpa using w509576 v a, ?_⟩
    rw [aeval_C, aeval_C, w418967 _ (w509576 v a)]
    rfl
  | add p q hp hq =>
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨w094685, w423175⟩ := hq
    have hs : aeval u p + aeval u q ∈ w770264 v := add_mem hp1 w094685
    refine ⟨by simpa using hs, ?_⟩
    rw [map_add, map_add, hp2, w423175, w418967 _ hs, w418967 _ hp1, w418967 _ w094685, ← map_add]
    rfl
  | mul_X p i hp =>
    obtain ⟨hp1, hp2⟩ := hp
    have hs : aeval u p * u i ∈ w770264 v := mul_mem hp1 (hu i)
    refine ⟨by simpa using hs, ?_⟩
    rw [map_mul, map_mul, aeval_X, aeval_X, hp2, w418967 _ hs, w418967 _ hp1, w418967 _ (hu i), ← map_mul]
    rfl

theorem w876982 (h : S.v893965 y) {D : Ideal S.R} (hD : D.IsPrime) {c : Ω} (hc : IsAlgebraic (S.w397363 y) c)
    (H : ∀ (O : ValuationSubring Ω) (D' : Ideal S.R), S.v445937 D' → D' ≤ D → w082618 O y D' → c ∈ O) :
    ∃ s ∉ D, IsIntegral (w510753 k y) (aeval y s * c) := by
  classical
  rcases eq_or_ne c 0 with rfl | hc0
  · exact ⟨1, fun h1 => hD.ne_top ((Ideal.eq_top_iff_one D).2 h1), by rw [mul_zero]; exact isIntegral_zero⟩
  let E : IntermediateField k Ω := IntermediateField.adjoin k (insert c (Set.range y))
  have w716559 : ∀ i, y i ∈ E := fun i => IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have w613851 : c ∈ E := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  let t : S.ι → E := fun i => ⟨y i, w716559 i⟩
  let w067778 : E := ⟨c, w613851⟩
  have w982931 : w067778 ≠ 0 := fun h0 => hc0 (congrArg Subtype.val h0)
  let f : E →ₐ[k] Ω := E.val
  let F : IntermediateField k E := IntermediateField.adjoin k (Set.range t)
  have hcF : IsIntegral F w067778 := by
    have hc' : IsAlgebraic (Algebra.adjoin k (Set.range y)) c :=
      IntermediateField.isAlgebraic_adjoin_iff.1 hc
    obtain ⟨a, ha0, ha⟩ := hc'.exists_integral_multiple
    obtain ⟨a', ha', w741467⟩ : ∃ a' ∈ Algebra.adjoin k (Set.range t), f a' = a := by
      have : (a : Ω) ∈ Algebra.adjoin k (Set.range (f ∘ t)) := a.2
      rw [Set.range_comp, Algebra.adjoin_image] at this
      exact Subalgebra.mem_map.1 this
    have hint : IsIntegral (Algebra.adjoin k (Set.range t)) (a' * w067778) := by
      rw [← w512738 f, map_mul, w741467]
      exact ha
    have w916769 : a' ≠ 0 := fun h0 => ha0 (Subtype.ext (by rw [← w741467, h0, map_zero]; rfl))
    have halg : IsAlgebraic (Algebra.adjoin k (Set.range t)) w067778 :=
      IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero w916769)
        (isAlgebraic_algebraMap (⟨a', ha'⟩ : Algebra.adjoin k (Set.range t))) hint.isAlgebraic
    exact (IntermediateField.isAlgebraic_adjoin_iff.2 halg).isIntegral
  have w674138 : FiniteDimensional F E := by
    have h1 : FiniteDimensional F F⟮w067778⟯ := IntermediateField.adjoin.finiteDimensional hcF
    have htop : (F⟮w067778⟯ : IntermediateField F E) = ⊤ := by
      rw [eq_top_iff]
      rintro z -
      have hle : E ≤ ((F⟮w067778⟯ : IntermediateField F E).restrictScalars k).map f := by
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ (rfl | ⟨i, rfl⟩)
        · exact (IntermediateField.mem_map _).2 ⟨w067778, IntermediateField.mem_adjoin_simple_self F w067778, rfl⟩
        · exact (IntermediateField.mem_map _).2 ⟨t i, IntermediateField.algebraMap_mem _
            (⟨t i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : F), rfl⟩
      obtain ⟨z', hz', w808970⟩ := (IntermediateField.mem_map _).1 (hle z.2)
      rwa [show z' = z from Subtype.ext w808970] at hz'
    rw [htop] at h1
    exact Module.Finite.equiv (IntermediateField.topEquiv (F := F) (E := E)).toLinearEquiv
  have hn : Algebra.trdeg k E = S.n := by
    let x : Fin S.n → E := fun i => t (.inl i)
    have hind : AlgebraicIndependent k x := AlgebraicIndependent.of_comp f (w365885 h)
    have hint : ∀ j, IsIntegral (Algebra.adjoin k (Set.range x)) (t j) := fun j =>
      (w512738 f x (t j)).1 (w282439 (w474246 h) j)
    have w647383 : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) E := ⟨fun a => by
      have ha : IsAlgebraic (Algebra.adjoin k (Set.range t)) a :=
        IntermediateField.isAlgebraic_adjoin_iff.1 (w647383.isAlgebraic a)
      refine ha.adjoin_of_forall_isAlgebraic fun z hz => ?_
      obtain ⟨j, rfl⟩ := hz.1
      exact (hint j).isAlgebraic⟩
    have hb : IsTranscendenceBasis k x :=
      isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨hind, halg⟩
    rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hP : ∀ v : w877358 k E, ∃ P : S.R, P ∉ D ∧ (w764325 t v → v.v121985 w067778 < 0 → v.w961495 (aeval t P) 1) := by
    intro v
    by_cases w573381 : w764325 t v ∧ v.v121985 w067778 < 0
    swap
    · exact ⟨1, fun h1 => hD.ne_top ((Ideal.eq_top_iff_one D).2 h1), fun h1 h2 => (w573381 ⟨h1, h2⟩).elim⟩
    obtain ⟨w573381, hneg⟩ := w573381
    have htv : ∀ i, t i ∈ w770264 v := fun i => v.w000389.1 (w573381.1 i)
    obtain ⟨O, hO⟩ := w141057 (f : E →+* Ω) (w770264 v)
    have hmem : ∀ a : E, f a ∈ O ↔ a ∈ w770264 v := fun a => by rw [← hO]; rfl
    have hlt : ∀ a : E, O.valuation (f a) < 1 ↔ v.val a < 1 := fun a => by
      have := w717867 (f : E →+* Ω) O a
      rw [hO, w265112] at this
      exact this.symm
    have w829029 : w082618 O y (w001567 k fun i => v040221 v (t i)) := by
      refine ⟨fun c' => (hmem _).2 (w509576 v c'), fun i => (hmem (t i)).2 (htv i), fun P => ?_⟩
      obtain ⟨h1, h2⟩ := w921603 v t htv P
      have hfP : f (aeval t P) = aeval y P := MvPolynomial.comp_aeval_apply t f P
      rw [w001567, RingHom.mem_ker, h2, w021971 v h1, ← hlt, hfP]
    have w157548 : S.v445937 (w001567 k fun i => v040221 v (t i)) := by
      obtain ⟨hprime, hle⟩ := w394854 w829029
      refine ⟨hprime, h ▸ hle, ?_⟩
      rw [← w955610.D.w911380, w573381.2, hn]
    have hnot : ¬ (w001567 k fun i => v040221 v (t i)) ≤ D := fun hle => by
      have w144612 : w067778 ∈ w770264 v := (hmem w067778).1 (H O _ w157548 hle w829029)
      have := (v.v364476 w982931).1 (v.w000389.2 w144612)
      omega
    obtain ⟨P, hP1, hP2⟩ := Set.not_subset.1 hnot
    refine ⟨P, hP2, fun _ _ => ?_⟩
    obtain ⟨h1, h2⟩ := w921603 v t htv P
    rw [v.w263539, ← w021971 v h1, ← h2]
    exact hP1
  choose P w883164 w403388 using hP
  have hfin := w903357 (k := k) t w982931
  set T := hfin.toFinset
  let m : w877358 k E → ℕ := fun v => (-v.v121985 w067778).toNat
  refine ⟨∏ v ∈ T, P v ^ m v, fun hmem => ?_, ?_⟩
  · obtain ⟨v, -, w573381⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hD)).1 hmem
    exact w883164 v (hD.mem_of_pow_mem _ w573381)
  · have hf : aeval y (∏ v ∈ T, P v ^ m v) * c = f (aeval t (∏ v ∈ T, P v ^ m v) * w067778) := by
      rw [map_mul, MvPolynomial.comp_aeval_apply]
      rfl
    rw [hf]
    refine (w512738 f t _).2 (w084222 (k := k) t fun w hw => ?_)
    rw [map_prod]
    by_cases hw' : w.v121985 w067778 < 0
    · have w738511 : w ∈ T := hfin.mem_toFinset.2 ⟨hw, hw'.ne⟩
      have h1 : w.w961495 (∏ v ∈ T, aeval t (P v ^ m v)) (∑ v ∈ T, if v = w then (m w : ℤ) else 0) :=
        w877358.w961495.v227210 fun v _ => by
          split_ifs with hvw
          · subst hvw
            simpa [map_pow] using (w403388 v hw hw').pow (m v)
          · exact w877358.w961495.aeval hw.1 _
      simp only [Finset.sum_ite_eq', w738511, ite_true] at h1
      refine (h1.mul (w.w271392 w067778)).mono ?_
      simp only [m]
      omega
    · have h0 : w.w961495 w067778 0 := (w.v364476 w982931).2 (by omega)
      simpa using (w877358.w961495.v227210 (n := fun _ => (0 : ℤ)) fun v _ => w877358.w961495.aeval hw.1 (P v ^ m v)).mul h0
end sys

end
end w955610.w970999
