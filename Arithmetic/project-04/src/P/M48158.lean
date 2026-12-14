import P.M42693
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section
variable {S : w911996 w687479} {Ω : Type} [Field Ω] [Algebra w687479 Ω]

theorem w140908 {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] (w : ι → Ω)
    (P : MvPolynomial ι k) (n : ℕ) :
    (aeval (fun i => Polynomial.C (w i) * Polynomial.X) P).coeff n = aeval w (homogeneousComponent n P) := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [homogeneousComponent_apply, map_sum, map_sum, Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [aeval_monomial, aeval_monomial]
  have hp : (d.prod fun i e => (Polynomial.C (w i) * Polynomial.X) ^ e) =
      Polynomial.C (d.prod fun i e => w i ^ e) * Polynomial.X ^ d.degree := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← Polynomial.C_pow, map_prod,
      Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hp, Polynomial.algebraMap_apply, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
  by_cases h : d.degree = n
  · subst h; simp
  · simp [h, Ne.symm h]

theorem w010986 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (x : Ω)
    (hx : Transcendental K x) : Algebra.trdeg K K⟮x⟯ = 1 := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have h1 := trdeg_add_eq K (Algebra.adjoin K {x}) (A := K⟮x⟯)
  rw [(trdeg_eq_zero_iff (R := Algebra.adjoin K {x}) (A := K⟮x⟯)).mpr inferInstance, add_zero] at h1
  rw [← h1]
  have e : Polynomial K ≃ₐ[K] Algebra.adjoin K {x} :=
    (AlgEquiv.ofInjective (Polynomial.aeval x) (transcendental_iff_injective.mp hx)).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval K x).symm)
  rw [← e.trdeg_eq, Polynomial.trdeg_of_isDomain]


open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w750848 {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] (w : ι → Ω) (hw : Hom (w001567 k w))
    (j : ι) (hj : w j ≠ 0) : Transcendental (IntermediateField.adjoin k (v343061 w)) (w j) := by
  classical
  rw [IntermediateField.transcendental_adjoin_iff]
  have w207513 : ∀ P : MvPolynomial ι k, aeval w P ∈ Algebra.adjoin k (Set.range w) := by
    intro P; rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩
  let f : MvPolynomial ι k →ₐ[k] Algebra.adjoin k (Set.range w) := (aeval w).codRestrict _ w207513
  have w596599 : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨P, rfl⟩ := hx
    exact ⟨P, rfl⟩
  let ψ : MvPolynomial ι k →ₐ[k] Polynomial Ω := aeval (fun i => Polynomial.C (w i) * Polynomial.X)
  have hψ : ∀ P, ψ P = aeval (fun i => Polynomial.C (w i) * Polynomial.X) P := fun _ => rfl
  have w441061 : RingHom.ker f.toRingHom ≤ RingHom.ker ψ.toRingHom := by
    intro P hP
    rw [RingHom.mem_ker] at hP ⊢
    have h0 : aeval w P = 0 := congrArg Subtype.val hP
    show ψ P = 0
    ext n
    rw [hψ, w140908, Polynomial.coeff_zero]
    exact RingHom.mem_ker.mp (hw P (RingHom.mem_ker.mpr h0) n)
  let g : Algebra.adjoin k (Set.range w) →+* Polynomial Ω := (f.toRingHom.liftOfSurjective w596599) ⟨ψ.toRingHom, w441061⟩
  have hg : ∀ P, g (f P) = ψ P := fun P => f.toRingHom.liftOfSurjective_comp_apply w596599 ⟨ψ.toRingHom, w441061⟩ P
  have w000881 : ∀ P : MvPolynomial ι k, Polynomial.eval 1 (ψ P) = aeval w P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [ψ, Polynomial.algebraMap_apply]
    | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
    | mul_X p i hp => rw [map_mul, Polynomial.eval_mul, hp, map_mul]; simp [ψ]
  have hginj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨P, rfl⟩ := w596599 x
    rw [hg] at hx
    apply Subtype.ext
    show aeval w P = 0
    rw [← w000881, hx, Polynomial.eval_zero]
  let G : Algebra.adjoin k (Set.range w) →+* FractionRing (Polynomial Ω) :=
    (algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω))).comp g
  have w688041 : Function.Injective G := (IsFractionRing.injective (Polynomial Ω) _).comp hginj
  let σ : IntermediateField.adjoin k (Set.range w) →+* FractionRing (Polynomial Ω) :=
    IsFractionRing.lift (A := Algebra.adjoin k (Set.range w)) w688041
  have hσ : ∀ a, σ (algebraMap (Algebra.adjoin k (Set.range w)) (IntermediateField.adjoin k (Set.range w)) a) = G a :=
    fun a => IsFractionRing.lift_algebraMap w688041 a
  let w498724 : Ω →+* FractionRing (Polynomial Ω) := (algebraMap (Polynomial Ω) _).comp Polynomial.C
  have w936621 : ∀ P (h : aeval w P ∈ IntermediateField.adjoin k (Set.range w)),
      σ ⟨aeval w P, h⟩ = algebraMap (Polynomial Ω) _ (ψ P) := by
    intro P h
    have : (⟨aeval w P, h⟩ : IntermediateField.adjoin k (Set.range w)) =
        algebraMap (Algebra.adjoin k (Set.range w)) (IntermediateField.adjoin k (Set.range w)) (f P) := rfl
    rw [this, hσ]
    show algebraMap _ _ (g (f P)) = _
    rw [hg]
  have hL : ∀ x ∈ Algebra.adjoin k (v343061 w), x ∈ IntermediateField.adjoin k (Set.range w) := by
    intro x hx
    refine (Algebra.adjoin_le (S := (IntermediateField.adjoin k (Set.range w)).toSubalgebra) ?_) hx
    rintro _ ⟨a, b, rfl⟩
    show _ ∈ IntermediateField.adjoin k (Set.range w)
    exact div_mem (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin k _ ⟨b, rfl⟩)
  have w688636 : ∀ i (h : w i ∈ IntermediateField.adjoin k (Set.range w)),
      σ ⟨w i, h⟩ = algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω)) (Polynomial.C (w i) * Polynomial.X) := by
    intro i h
    have h' : aeval w (MvPolynomial.X i : MvPolynomial ι k) ∈ IntermediateField.adjoin k (Set.range w) := by rw [aeval_X]; exact h
    have := w936621 (MvPolynomial.X i : MvPolynomial ι k) h'
    simp only [aeval_X, hψ] at this
    exact this
  have hX : algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω)) Polynomial.X ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω)))]
    exact fun h => Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial Ω) _ h)
  have w036682 : ∀ r (hr : r ∈ Algebra.adjoin k (v343061 w)), σ ⟨r, hL r hr⟩ = w498724 r := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, b, rfl⟩ := hx
      have ha : w a ∈ IntermediateField.adjoin k (Set.range w) := IntermediateField.subset_adjoin k _ ⟨a, rfl⟩
      have hb : w b ∈ IntermediateField.adjoin k (Set.range w) := IntermediateField.subset_adjoin k _ ⟨b, rfl⟩
      have : (⟨w a / w b, hL _ (Algebra.subset_adjoin ⟨a, b, rfl⟩)⟩ : IntermediateField.adjoin k (Set.range w)) =
          ⟨w a, ha⟩ / ⟨w b, hb⟩ := rfl
      rw [this, map_div₀, w688636, w688636]
      by_cases h0 : w b = 0
      · simp [h0, w498724]
      · rw [map_mul, map_mul, mul_div_mul_right _ _ hX, map_div₀]
        rfl
    | algebraMap c =>
      have h' : aeval w (MvPolynomial.C c) ∈ IntermediateField.adjoin k (Set.range w) := by
        rw [aeval_C]; exact hL _ (Subalgebra.algebraMap_mem _ c)
      have := w936621 (MvPolynomial.C c) h'
      simp only [aeval_C, hψ, Polynomial.algebraMap_apply] at this
      exact this
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, hL _ (add_mem hx hy)⟩ : IntermediateField.adjoin k (Set.range w)) = ⟨x, hL x hx⟩ + ⟨y, hL y hy⟩ := rfl
      rw [this, map_add, ihx, ihy, map_add]
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, hL _ (mul_mem hx hy)⟩ : IntermediateField.adjoin k (Set.range w)) = ⟨x, hL x hx⟩ * ⟨y, hL y hy⟩ := rfl
      rw [this, map_mul, ihx, ihy, map_mul]
  rintro ⟨p, hp0, hp⟩
  let w842246 : Algebra.adjoin k (v343061 w) →+* IntermediateField.adjoin k (Set.range w) :=
    { toFun := fun r => ⟨r.1, hL r.1 r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have w760586 : w j ∈ IntermediateField.adjoin k (Set.range w) := IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
  have h1 : p.eval₂ w842246 ⟨w j, w760586⟩ = 0 := by
    apply Subtype.ext
    have e1 := Polynomial.hom_eval₂ p w842246 (algebraMap (IntermediateField.adjoin k (Set.range w)) Ω) ⟨w j, w760586⟩
    rw [Polynomial.aeval_def] at hp
    exact e1.trans hp
  have h2 : p.eval₂ (σ.comp w842246) (σ ⟨w j, w760586⟩) = 0 := by rw [← Polynomial.hom_eval₂, h1, map_zero]
  have h3 : σ.comp w842246 = w498724.comp (algebraMap (Algebra.adjoin k (v343061 w)) Ω) := RingHom.ext (fun r => w036682 r.1 r.2)
  rw [h3, w688636 j w760586] at h2
  have h4 : algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω))
      (p.eval₂ (Polynomial.C.comp (algebraMap (Algebra.adjoin k (v343061 w)) Ω)) (Polynomial.C (w j) * Polynomial.X)) = 0 := by
    rw [Polynomial.hom_eval₂]; exact h2
  have h5 : (p.map (algebraMap (Algebra.adjoin k (v343061 w)) Ω)).comp (Polynomial.C (w j) * Polynomial.X) = 0 := by
    have := IsFractionRing.injective (Polynomial Ω) (FractionRing (Polynomial Ω)) (h4.trans (map_zero _).symm)
    rw [Polynomial.comp, Polynomial.eval₂_map]; exact this
  have w911673 : p.map (algebraMap (Algebra.adjoin k (v343061 w)) Ω) = 0 := by
    have := congrArg (fun q => q.comp (Polynomial.C (w j)⁻¹ * Polynomial.X)) h5
    simp only [Polynomial.comp_assoc, Polynomial.zero_comp] at this
    have w512847 : (Polynomial.C (w j) * Polynomial.X).comp (Polynomial.C (w j)⁻¹ * Polynomial.X) = Polynomial.X := by
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul,
        mul_inv_cancel₀ hj, Polynomial.C_1, one_mul]
    rwa [w512847, Polynomial.comp_X] at this
  exact hp0 (Polynomial.map_injective _ Subtype.val_injective (w911673.trans (Polynomial.map_zero _).symm))

theorem w254093 {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] (w : ι → Ω) (hw : Hom (w001567 k w))
    (j : ι) (hj : w j ≠ 0) : Algebra.trdeg k (IntermediateField.adjoin k (Set.range w)) =
      Algebra.trdeg k (IntermediateField.adjoin k (v343061 w)) + 1 := by
  classical
  set K := IntermediateField.adjoin k (v343061 w) with hK
  set L := IntermediateField.adjoin k (Set.range w) with hL
  have hKL : K ≤ L := by
    rw [hK, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, b, rfl⟩
    exact div_mem (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin k _ ⟨b, rfl⟩)
  let L' : IntermediateField K Ω := IntermediateField.adjoin K {w j}
  have h1 : ∀ y, y ∈ L' → y ∈ L := by
    have : L' ≤ IntermediateField.extendScalars hKL := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe, IntermediateField.mem_extendScalars]
      exact IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
    intro y hy
    exact (IntermediateField.mem_extendScalars hKL).mp (this hy)
  have h2 : ∀ y, y ∈ L → y ∈ L' := by
    have : L ≤ L'.restrictScalars k := by
      rw [hL, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, ← div_mul_cancel₀ (w i) hj]
      have hr : w i / w j ∈ K := IntermediateField.subset_adjoin k _ ⟨i, j, rfl⟩
      exact mul_mem (IntermediateField.algebraMap_mem L' (⟨w i / w j, hr⟩ : K))
        (IntermediateField.mem_adjoin_simple_self K (w j))
    intro y hy
    exact (IntermediateField.mem_restrictScalars k).mp (this hy)
  let e : L' ≃ₐ[k] L :=
    { toFun := fun y => ⟨y.1, h1 _ y.2⟩
      invFun := fun y => ⟨y.1, h2 _ y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have : FaithfulSMul K L' := (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have : FaithfulSMul k K := (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  rw [← e.trdeg_eq, ← trdeg_add_eq k K (A := L'), w010986 (w j) (w750848 w hw j hj)]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w597396 {k Ω ι β : Type} [Field k] [Field Ω] [Algebra k Ω] (w : ι → Ω) (s : β → Ω)
    (hw : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range w)) Ω)
    (hc : ∀ i, IsIntegral (Algebra.adjoin k (Set.range s)) (w i)) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range s)) Ω ∧
      Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range s)) Ω := by
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range w)) Ω :=
    Algebra.IsAlgebraic.trans _ (IntermediateField.adjoin k (Set.range w)) _
  have h2 : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range s)) Ω := by
    refine ⟨fun x => IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range w) ?_ (h1.isAlgebraic x)⟩
    rintro y ⟨⟨i, rfl⟩, -⟩
    exact (hc i).isAlgebraic
  exact ⟨h2, Algebra.IsAlgebraic.extendScalars (R := Algebra.adjoin k (Set.range s))
    (FaithfulSMul.algebraMap_injective _ _)⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w192515 {k Ω β : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [DecidableEq β]
    (s : β → Ω) (hs : AlgebraicIndependent k s)
    [Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range s)) Ω] :
    ∃ D : β → Derivation k Ω Ω, ∀ a b, D a (s b) = if a = b then 1 else 0 := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range s)) Ω :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have h1 : Algebra.FormallyEtale (Algebra.adjoin k (Set.range s)) (IntermediateField.adjoin k (Set.range s)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  have h2 : Algebra.FormallyEtale (IntermediateField.adjoin k (Set.range s)) Ω :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have h3 : Algebra.FormallyEtale (Algebra.adjoin k (Set.range s)) Ω :=
    Algebra.FormallyEtale.comp _ (IntermediateField.adjoin k (Set.range s)) _
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Algebra.adjoin k (Set.range s)) Ω
  let d : β → Derivation k (Algebra.adjoin k (Set.range s)) Ω := fun a =>
    { toFun := fun x => aeval s (pderiv a (hs.repr x))
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp
      map_one_eq_zero' := by simp
      leibniz' := fun x y => by
        change aeval s (pderiv a (hs.repr (x * y))) =
          x • aeval s (pderiv a (hs.repr y)) + y • aeval s (pderiv a (hs.repr x))
        rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          hs.aeval_repr, hs.aeval_repr, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul] }
  refine ⟨fun a => ((d a).liftKaehlerDifferential.liftBaseChange Ω ∘ₗ e.symm.toLinearMap).compDer
    (KaehlerDifferential.D k Ω), fun a b => ?_⟩
  have hm : s b ∈ Algebra.adjoin k (Set.range s) := Algebra.subset_adjoin (Set.mem_range_self b)
  have hb : s b = algebraMap (Algebra.adjoin k (Set.range s)) Ω ⟨s b, hm⟩ := rfl
  have hr : hs.repr ⟨s b, hm⟩ = X b := by
    apply hs.aevalEquiv.symm_apply_eq.mpr
    apply Subtype.ext
    change s b = algebraMap (Algebra.adjoin k (Set.range s)) Ω (hs.aevalEquiv (X b))
    rw [hs.algebraMap_aevalEquiv, aeval_X]
  change ((d a).liftKaehlerDifferential.liftBaseChange Ω ∘ₗ e.symm.toLinearMap) (KaehlerDifferential.D k Ω (s b)) = _
  rw [hb, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul,
    one_smul, Derivation.liftKaehlerDifferential_comp_D]
  change aeval s (pderiv a (hs.repr _)) = _
  rw [hr, pderiv_X, Pi.single_apply]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

theorem w911203 (w : S.ι → Ω) (hw : Hom (w001567 w687479 w)) [Algebra.IsAlgebraic (S.w397363 w) Ω] (t : ℕ) (ht : 0 < t)
    (h : v159054 w687479 (v343061 w) = t) : ∃ (s : Fin (t + 1) → Ω) (D : Fin (t + 1) → Derivation w687479 Ω Ω),
      (∀ a, s a ∈ Submodule.span w687479 (Set.range w)) ∧ (∀ i, IsIntegral (Algebra.adjoin w687479 (Set.range s)) (w i)) ∧
      ∀ a b, D a (s b) = if a = b then 1 else 0 := by
  classical
  have w861729 : Algebra.IsAlgebraic (IntermediateField.adjoin w687479 (Set.range w)) Ω := ‹Algebra.IsAlgebraic (S.w397363 w) Ω›
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : Algebra.IsAlgebraic w687479 (IntermediateField.adjoin w687479 (v343061 w)) := by
      apply IntermediateField.isAlgebraic_adjoin
      rintro x ⟨a, b, rfl⟩
      rw [hcon a, zero_div]
      exact isIntegral_zero
    have h0 : v159054 w687479 (v343061 w) = 0 := trdeg_eq_zero
    rw [h0] at h
    exact absurd (by exact_mod_cast h : (0 : ℕ) = t) ht.ne
  have w592256 : Algebra.trdeg w687479 (IntermediateField.adjoin w687479 (Set.range w)) = ((t + 1 : ℕ) : Cardinal) := by
    rw [w254093 w hw j hj]
    change v159054 w687479 (v343061 w) + 1 = _
    rw [h]
    push_cast
    rfl
  have w976298 : Algebra.trdeg w687479 Ω = ((t + 1 : ℕ) : Cardinal) := by
    have : FaithfulSMul w687479 (IntermediateField.adjoin w687479 (Set.range w)) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap w687479 (IntermediateField.adjoin w687479 (Set.range w))).injective
    have : FaithfulSMul (IntermediateField.adjoin w687479 (Set.range w)) Ω :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap (IntermediateField.adjoin w687479 (Set.range w)) Ω).injective
    have h0 : Algebra.trdeg (IntermediateField.adjoin w687479 (Set.range w)) Ω = 0 := trdeg_eq_zero
    rw [← trdeg_add_eq w687479 (IntermediateField.adjoin w687479 (Set.range w)) (A := Ω), h0, add_zero, w592256]
  obtain ⟨c, -, hc⟩ := w265628 (k := w687479) (K := w687479) (Ω := Ω) w (t + 1) w592256
    (1 : MvPolynomial (Fin (t + 1) × S.ι) Ω) one_ne_zero
  set w743629 : Fin (t + 1) → Ω := fun a => ∑ i, c (a, i) • w i with w401429
  obtain ⟨halg, w067769⟩ := w597396 w w743629 w861729 hc
  have hT : IsTranscendenceBasis w687479 w743629 :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite w687479 w743629 (by rw [Cardinal.mk_fin, w976298])
  obtain ⟨D, hD⟩ := w192515 w743629 hT.1
  refine ⟨w743629, D, fun a => ?_, hc, hD⟩
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)


namespace w436027
variable (T : w436027 S Ω) {u n m : ℕ}
theorem w138722 {k A σ : Type} [Field k] [Field A] [Algebra k A] [DecidableEq σ] (x : σ → A)
    (D : Derivation k A A) (a : σ) (h : ∀ b, D (x b) = if a = b then 1 else 0)
    (P : MvPolynomial σ k) : D (aeval x P) = aeval x (pderiv a P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p b hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X, h]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, pderiv_X]
    by_cases hab : a = b
    · subst hab; simp [mul_comm]
    · simp [hab, mul_comm, Pi.single_apply, Ne.symm hab]

theorem w414859 {k σ : Type} [CommSemiring k] (P : MvPolynomial σ k) (a : σ) (n : ℕ)
    (h : P.totalDegree ≤ n + 1) : (pderiv a P).totalDegree ≤ n := by
  classical
  rw [totalDegree, Finset.sup_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have h1 : m + Finsupp.single a 1 ∈ P.support := by
    rw [mem_support_iff]; intro h0; apply hm; rw [h0, zero_mul]
  have h2 := le_totalDegree h1
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at h2
  omega

theorem w260247 {k A σ : Type} [Field k] [CharZero k] [Field A] [Algebra k A] [DecidableEq σ] (x : σ → A)
    (D : σ → Derivation k A A) (h : ∀ a b, D a (x b) = if a = b then 1 else 0) :
    AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff]
  have base : ∀ P : MvPolynomial σ k, P = C (P.coeff 0) → aeval x P = 0 → P = 0 := by
    intro P hc hP
    rw [hc, aeval_C] at hP
    rw [hc, (map_eq_zero_iff _ (algebraMap k A).injective).mp hP, C_0]
  suffices H : ∀ n : ℕ, ∀ P : MvPolynomial σ k, P.totalDegree ≤ n → aeval x P = 0 → P = 0 from
    fun P hP => H _ P le_rfl hP
  intro n
  induction n with
  | zero =>
    intro P hd hP
    exact base P (totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hd)) hP
  | succ n ih =>
    intro P hd hP
    have hpd : ∀ a, pderiv a P = 0 := fun a =>
      ih _ (w414859 P a n hd) (by rw [← w138722 x (D a) a (h a), hP, map_zero])
    refine base P ?_ hP
    ext m
    rw [coeff_C]
    split_ifs with hm
    · rw [hm]
    · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hm (Finsupp.ext hcon).symm
      have h3 : P.coeff (m - Finsupp.single i 1 + Finsupp.single i 1) *
          ((((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : k) + 1) = 0 := by
        rw [← coeff_pderiv, hpd i]; simp
      have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
      rw [hm'] at h3
      exact (mul_eq_zero.mp h3).resolve_right (Nat.cast_add_one_ne_zero _)

theorem w812061 (T : w436027 S Ω) (u : ℕ) (i : S.ι) :
    T.w 0 i ∈ Algebra.adjoin w687479 (Set.range (T.w u)) := by
  induction u generalizing i with
  | zero => exact Algebra.subset_adjoin ⟨i, rfl⟩
  | succ u ih =>
    refine Algebra.adjoin_le ?_ (ih i)
    rintro _ ⟨j, rfl⟩
    rw [← T.app u]
    show aeval (T.w (u + 1)) (S.F j) ∈ _
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩

theorem w646257 (T : w436027 S Ω) (u : ℕ) :
    Algebra.IsAlgebraic (Algebra.adjoin w687479 (Set.range (T.s u))) Ω := by
  have hw : ∀ j, IsAlgebraic (Algebra.adjoin w687479 (Set.range (T.s u))) (T.w u j) :=
    fun j => (T.w293828 u j).isAlgebraic
  have h0 : ∀ i, IsAlgebraic (Algebra.adjoin w687479 (Set.range (T.s u))) (T.w 0 i) := by
    intro i
    have h1 : IsAlgebraic (Algebra.adjoin w687479 (Set.range (T.w u))) (T.w 0 i) :=
      isAlgebraic_algebraMap (⟨_, T.w812061 u i⟩ : Algebra.adjoin w687479 (Set.range (T.w u)))
    exact h1.adjoin_of_forall_isAlgebraic (fun x hx => by obtain ⟨j, rfl⟩ := hx.1; exact hw j)
  have halg := T.alg
  constructor
  intro a
  have ha : IsAlgebraic (S.w397363 (T.w 0)) a := halg.isAlgebraic a
  have ha' : IsAlgebraic (Algebra.adjoin w687479 (Set.range (T.w 0))) a :=
    IntermediateField.isAlgebraic_adjoin_iff.mp ha
  exact ha'.adjoin_of_forall_isAlgebraic (fun x hx => by obtain ⟨j, rfl⟩ := hx.1; exact h0 j)

theorem v469795 (u : ℕ) : IsTranscendenceBasis w687479 (T.s u) := by
  have := T.w646257 u
  exact (w260247 (T.s u) (T.D u) (T.dual u)).isTranscendenceBasis_iff_isAlgebraic.mpr this
theorem w433121 {ι : Type} (P : MvPolynomial ι w687479) (n : ℕ) (hP : P.IsHomogeneous n)
    (c : Ω) (x : ι → Ω) : aeval (fun i => c * x i) P = c ^ n * aeval x P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : m.degree = n := by
    have := hP (mem_support_iff.mp hm)
    rwa [Finsupp.degree_eq_weight_one]
  simp only [aeval_monomial, Finsupp.prod]
  have hd' : ∑ i ∈ m.support, m i = n := by rw [← hd]; rfl
  rw [← hd', ← Finset.prod_pow_eq_pow_sum]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

theorem w582808 {ι : Type} (G : MvPolynomial ι w687479) (N : ℕ) (j : ι) :
    (∑ e ∈ Finset.range (N + 1), homogeneousComponent e G * X j ^ (N - e)).IsHomogeneous N := by
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  have h := (homogeneousComponent_isHomogeneous (n := e) (φ := G)).mul (isHomogeneous_X_pow j (N - e))
  have w681963 : e ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  rwa [Nat.add_sub_cancel' w681963] at h

theorem w943230 {ι : Type} (y : ι → Ω) (j : ι) (hj : y j ≠ 0) (G : MvPolynomial ι w687479)
    (N : ℕ) (hN : G.totalDegree ≤ N) :
    aeval y (∑ e ∈ Finset.range (N + 1), homogeneousComponent e G * X j ^ (N - e)) =
      y j ^ N * aeval (fun i => y i / y j) G := by
  have hy : y = fun i => y j * (y i / y j) := funext fun i => by rw [mul_div_cancel₀ _ hj]
  have key : ∀ e ∈ Finset.range (N + 1), aeval y (homogeneousComponent e G * X j ^ (N - e)) =
      y j ^ N * aeval (fun i => y i / y j) (homogeneousComponent e G) := by
    intro e he
    have w681963 : e ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
    rw [map_mul, map_pow, aeval_X]
    have h1 : aeval y (homogeneousComponent e G) =
        y j ^ e * aeval (fun i => y i / y j) (homogeneousComponent e G) := by
      rw [← w433121 _ e (homogeneousComponent_isHomogeneous e G), ← hy]
    rw [h1, mul_right_comm, ← pow_add, Nat.add_sub_cancel' w681963]
  rw [map_sum, Finset.sum_congr rfl key, ← Finset.mul_sum, ← map_sum]
  congr 2
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hN))
    (fun e _ he => homogeneousComponent_eq_zero _ _ (by simpa using he)), sum_homogeneousComponent]

theorem w532211 {ι : Type} (y : ι → Ω) (hH : Hom (w001567 w687479 y)) (j : ι) (hj : y j ≠ 0)
    (G : ℕ → MvPolynomial ι w687479) (n : ℕ)
    (h : ∑ k ∈ Finset.range n, aeval (fun i => y i / y j) (G k) * y j ^ k = 0) :
    ∀ k < n, aeval (fun i => y i / y j) (G k) = 0 := by
  set N := (Finset.range n).sup fun k => (G k).totalDegree with w902749
  have hN : ∀ k ∈ Finset.range n, (G k).totalDegree ≤ N := fun k hk =>
    Finset.le_sup (f := fun k => (G k).totalDegree) hk
  set H : ℕ → MvPolynomial ι w687479 := fun k =>
    ∑ e ∈ Finset.range (N + 1), homogeneousComponent e (G k) * X j ^ (N - e) with w837062
  have hQ : (∑ k ∈ Finset.range n, X j ^ k * H k) ∈ w001567 w687479 y := by
    unfold w001567
    rw [RingHom.mem_ker, map_sum]
    rw [Finset.sum_congr rfl (fun k hk => by
      rw [map_mul, map_pow, aeval_X, w837062, w943230 y j hj (G k) N (hN k hk)])]
    rw [← mul_zero (y j ^ N), ← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  intro k hk
  have w344537 : k ∈ Finset.range n := Finset.mem_range.mpr hk
  have hc : homogeneousComponent (N + k) (∑ k ∈ Finset.range n, X j ^ k * H k) = X j ^ k * H k := by
    have hhom : ∀ b, (X j ^ b * H b).IsHomogeneous (b + N) := fun b =>
      (isHomogeneous_X_pow j b).mul (w582808 (G b) N j)
    rw [map_sum, Finset.sum_eq_single k]
    · rw [homogeneousComponent_of_mem (hhom k)]
      simp [Nat.add_comm]
    · intro b _ w051119
      rw [homogeneousComponent_of_mem (hhom b)]
      simp only [ite_eq_right_iff]
      omega
    · intro hk'; exact absurd w344537 hk'
  have h2 := hH _ hQ (N + k)
  rw [hc] at h2
  unfold w001567 at h2
  rw [RingHom.mem_ker, map_mul, map_pow, aeval_X, w837062, w943230 y j hj (G k) N (hN k w344537)] at h2
  simpa [hj] using h2

theorem w410881 {ι : Type} (y : ι → Ω) (hH : Hom (w001567 w687479 y)) (j : ι) (hj : y j ≠ 0) :
    Transcendental (adjoin w687479 (v343061 y)) (y j) := by
  have hE : adjoin w687479 (v343061 y) = adjoin w687479 (Set.range fun i => y i / y j) := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      rintro _ ⟨a, b, rfl⟩
      rw [← div_div_div_cancel_right₀ hj]
      exact div_mem (subset_adjoin _ _ ⟨a, rfl⟩) (subset_adjoin _ _ ⟨b, rfl⟩)
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact subset_adjoin _ _ ⟨i, j, rfl⟩
  rw [hE, transcendental_adjoin_iff, Algebra.adjoin_range_eq_range_aeval]
  rintro ⟨p, hp0, hp⟩
  apply hp0
  have hc : ∀ k, ∃ G, aeval (fun i => y i / y j) G = (p.coeff k : Ω) := fun k => (p.coeff k).2
  choose G hG using hc
  have hsum : ∑ k ∈ Finset.range (p.natDegree + 1), aeval (fun i => y i / y j) (G k) * y j ^ k = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hp
    rw [← hp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hG, Algebra.smul_def]
    rfl
  ext k
  by_cases hk : k < p.natDegree + 1
  · have := w532211 y hH j hj G _ hsum k hk
    rw [hG] at this
    simpa using this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem w543499 (y : S.ι → Ω) : v343061 (S.v987712 y) ⊆ adjoin w687479 (v343061 y) := by
  rintro _ ⟨a, b, rfl⟩
  by_cases h : ∀ i, y i = 0
  · have h0 : ∀ c, S.v987712 y c = 0 := by
      intro c
      have hy : y = fun i => (0 : Ω) * y i := funext fun i => by simp [h i]
      have hd : S.d ≠ 0 := by have := S.two_le; omega
      show aeval y (S.F c) = 0
      rw [hy, w433121 _ _ (S.w169362 c), zero_pow hd, zero_mul]
    rw [h0 a, h0 b, zero_div]
    exact zero_mem _
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have e : ∀ c, S.v987712 y c = y j ^ S.d * aeval (fun i => y i / y j) (S.F c) := by
      intro c
      rw [← w433121 _ _ (S.w169362 c),
        show (fun i => y j * (y i / y j)) = y from funext fun i => mul_div_cancel₀ _ hj]
      rfl
    have m : ∀ c, aeval (fun i => y i / y j) (S.F c) ∈ adjoin w687479 (v343061 y) := by
      intro c
      have h1 : aeval (fun i => y i / y j) (S.F c) ∈ Algebra.adjoin w687479 (Set.range fun i => y i / y j) := by
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨_, rfl⟩
      have h2 : Algebra.adjoin w687479 (Set.range fun i => y i / y j) ≤ (adjoin w687479 (v343061 y)).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact subset_adjoin _ _ ⟨i, j, rfl⟩
      exact h2 h1
    rw [e a, e b, mul_div_mul_left _ _ (pow_ne_zero _ hj)]
    exact div_mem (m a) (m b)

theorem w302569 (u : ℕ) : adjoin w687479 (v343061 (T.w 0)) ≤ adjoin w687479 (v343061 (T.w u)) := by
  induction u with
  | zero => exact le_rfl
  | succ u ih =>
    refine ih.trans (adjoin_le_iff.mpr ?_)
    rw [← T.app u]
    exact w543499 _

theorem w676379 {K L : IntermediateField w687479 Ω} (h : K ≤ L) {x : Ω} (hx : IsAlgebraic K x) :
    IsAlgebraic L x :=
  IsAlgebraic.tower_top_of_subalgebra_le (A := K.toSubalgebra) (B := L.toSubalgebra) h hx

theorem w339920 (u : ℕ) : Algebra.trdeg w687479 (T.Φ u) = T.t := by
  have w976298 : Algebra.trdeg w687479 Ω = T.t + 1 := by
    rw [← (T.v469795 u).cardinalMk_eq_trdeg]
    simp
  obtain ⟨j, hj⟩ : ∃ j, T.w u j ≠ 0 := by
    by_contra h
    push Not at h
    have hr : Set.range (T.w u) ⊆ ((⊥ : Submodule w687479 Ω) : Set Ω) := by
      rintro _ ⟨i, rfl⟩
      simp [h i]
    have h0 : T.s u 0 = 0 := by
      have := Submodule.span_le.mpr hr (T.w973594 u 0)
      simpa using this
    exact (T.v469795 u).1.ne_zero 0 h0
  have hE : adjoin w687479 (v343061 (T.w u)) ≤ T.Φ u :=
    adjoin_le_iff.mpr fun x hx => subset_adjoin _ _ (Or.inl hx)
  have w592256 : Transcendental (T.Φ u) (T.w u j) := by
    intro halg
    have w807590 : T.Φ u ≤ (algebraicClosure (adjoin w687479 (v343061 (T.w u))) Ω).restrictScalars w687479 := by
      refine adjoin_le_iff.mpr ?_
      rintro x (hx | hx)
      · exact mem_algebraicClosure_iff.mpr
          (isAlgebraic_algebraMap (⟨x, subset_adjoin _ _ hx⟩ : adjoin w687479 (v343061 (T.w u))))
      · exact mem_algebraicClosure_iff.mpr (w676379 (T.w302569 u) (T.w986816 x hx))
    have h1 : IsAlgebraic (algebraicClosure (adjoin w687479 (v343061 (T.w u))) Ω) (T.w u j) :=
      w676379 w807590 halg
    exact w410881 (T.w u) (T.hom u) j hj (h1.restrictScalars _)
  have : FaithfulSMul w687479 (T.Φ u) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap w687479 (T.Φ u)).injective
  have : FaithfulSMul (T.Φ u) Ω :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap (T.Φ u) Ω).injective
  have w081924 := _root_.trdeg_add_eq w687479 (T.Φ u) (A := Ω)
  have : Algebra.Transcendental (T.Φ u) Ω := ⟨⟨_, w592256⟩⟩
  have h1 : 1 ≤ Algebra.trdeg (T.Φ u) Ω := Cardinal.one_le_iff_pos.mpr (_root_.trdeg_pos (T.Φ u) Ω)
  have lower : (T.t : Cardinal) ≤ Algebra.trdeg w687479 (T.Φ u) := by
    have hle := (T.w302569 u).trans hE
    have := _root_.trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle)
    rw [← T.trdeg]
    exact this
  have ha : Algebra.trdeg w687479 (T.Φ u) + 1 ≤ T.t + 1 := by
    rw [← w976298, ← w081924]
    gcongr
  have hlt : Algebra.trdeg w687479 (T.Φ u) < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add.trans ha) (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := T.t + 1))
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
  rw [hn] at ha lower ⊢
  norm_cast at ha lower ⊢
  omega
theorem w279696 (u : ℕ) : T.s u 0 ≠ 0 := by
  intro h
  have := T.dual u 0 0
  rw [h, map_zero] at this
  simp at this

theorem w242138 (u : ℕ) (i : S.ι) (x : Ω) (hx : x ∈ Submodule.span w687479 (Set.range (T.w u))) :
    x / T.w u i ∈ T.Φ u := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact subset_adjoin w687479 _ (Or.inl ⟨j, i, rfl⟩)
  | zero => simp
  | add y z _ _ hy hz => rw [add_div]; exact add_mem hy hz
  | smul c y _ hy => rw [Algebra.smul_def, mul_div_assoc]; exact mul_mem (IntermediateField.algebraMap_mem _ c) hy

theorem w448099 (u : ℕ) : T.Φ u ⊔ w687479⟮T.s u 0⟯ = T.w284578 u := by
  apply le_antisymm
  · exact sup_le (T.w243623 u) (adjoin_simple_le_iff.2 (T.w250482 u 0))
  · apply adjoin_le_iff.2
    rintro x (⟨i, rfl⟩ | hz)
    · by_cases hw : T.w u i = 0
      · rw [hw]; exact zero_mem _
      · have h1 := T.w242138 u i (T.s u 0) (T.w973594 u 0)
        have h2 : T.w u i = (T.s u 0 / T.w u i)⁻¹ * T.s u 0 := by
          field_simp [T.w279696 u]
        rw [h2]
        exact mul_mem ((le_sup_left : T.Φ u ≤ _) (inv_mem h1))
          ((le_sup_right : w687479⟮T.s u 0⟯ ≤ _) (mem_adjoin_simple_self w687479 _))
    · exact (le_sup_left : T.Φ u ≤ _) (subset_adjoin w687479 _ (Or.inr hz))

theorem w640466 (u : ℕ) (h : IsAlgebraic (T.Φ u) (T.s u 0)) : Algebra.IsAlgebraic (T.Φ u) Ω := by
  let K : IntermediateField (T.Φ u) Ω := (T.Φ u)⟮T.s u 0⟯
  have hK : K.restrictScalars w687479 = T.w284578 u := by
    rw [← T.w448099 u]
    exact IntermediateField.restrictScalars_adjoin_eq_sup w687479 (T.Φ u) {T.s u 0}
  have hle : ∀ b ∈ Algebra.adjoin w687479 (Set.range (T.s u)), b ∈ K := by
    intro b hb
    have : Algebra.adjoin w687479 (Set.range (T.s u)) ≤ (T.w284578 u).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact T.w250482 u a
    have hb' := this hb
    rw [← hK] at hb'
    exact hb'
  let B := Algebra.adjoin w687479 (Set.range (T.s u))
  let f : B →+* K :=
    { toFun := fun b => ⟨b.1, hle b.1 b.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra B K := f.toAlgebra
  have : IsScalarTower B K Ω := .of_algebraMap_eq fun _ => rfl
  have hB : Algebra.IsAlgebraic B Ω := (T.v469795 u).isAlgebraic
  have : Algebra.IsAlgebraic K Ω :=
    ⟨fun x => (hB.isAlgebraic x).extendScalars (fun a b hab => Subtype.ext (show (a : Ω) = b from congrArg (fun k : K => (k : Ω)) hab))⟩
  have : Algebra.IsAlgebraic (T.Φ u) K := isAlgebraic_adjoin_simple h.isIntegral
  exact Algebra.IsAlgebraic.trans (T.Φ u) K Ω

theorem w855353 (u : ℕ) : Transcendental (T.Φ u) (T.s u 0) ∧ T.Φ u ⊔ w687479⟮T.s u 0⟯ = T.w284578 u := by
  refine ⟨fun h => ?_, T.w448099 u⟩
  have := T.w640466 u h
  have : FaithfulSMul w687479 (T.Φ u) := (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have : FaithfulSMul (T.Φ u) Ω := (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have h1 := trdeg_add_eq w687479 (T.Φ u) (A := Ω)
  rw [trdeg_eq_zero (R := T.Φ u) (A := Ω), add_zero, T.w339920 u, ← (T.v469795 u).cardinalMk_eq_trdeg,
    Cardinal.mk_fin] at h1
  exact absurd (Nat.cast_injective h1) (by omega)
theorem w548761 (u : ℕ) : adjoin w687479 (Set.range (T.w 0)) ≤ adjoin w687479 (Set.range (T.w u)) := by
  induction u with
  | zero => exact le_rfl
  | succ k ih =>
    refine ih.trans (adjoin_le_iff.mpr ?_)
    rintro _ ⟨i, rfl⟩
    rw [← T.app k]
    show (aeval (T.w (k + 1))) (S.F i) ∈ adjoin w687479 (Set.range (T.w (k + 1)))
    apply algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩

theorem w873232 (u : ℕ) : lift (adjoin w687479 (Set.range (T.w785456 u))) = adjoin w687479 (Set.range (T.s u)) := by
  rw [lift_adjoin, ← Set.range_comp]
  rfl



theorem w042607 (u : ℕ) : restrictScalars w687479 (adjoin (lift (adjoin w687479 (Set.range (T.w785456 u))))
    (Set.range (T.w u) ∪ (T.Z : Set Ω))) = T.w284578 u := by
  rw [restrictScalars_adjoin]
  refine le_antisymm (adjoin_le_iff.mpr (Set.union_subset (lift_le _) (subset_adjoin _ _))) ?_
  exact adjoin.mono _ _ _ Set.subset_union_right

theorem w120294 (u : ℕ) : FiniteDimensional (lift (adjoin w687479 (Set.range (T.w785456 u))))
    (adjoin (lift (adjoin w687479 (Set.range (T.w785456 u)))) (Set.range (T.w u) ∪ (T.Z : Set Ω))) := by
  set K := lift (adjoin w687479 (Set.range (T.w785456 u))) with hK
  have hKs : K = adjoin w687479 (Set.range (T.s u)) := T.w873232 u
  have hw : ∀ i, IsIntegral K (T.w u i) := by
    intro i
    have hle : Algebra.adjoin w687479 (Set.range (T.s u)) ≤ K.toSubalgebra := by
      rw [hKs]; exact algebra_adjoin_le_adjoin _ _
    exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion hle).toRingHom (RingHom.id Ω)
      (RingHom.ext fun _ => rfl) (T.w293828 u i)
  have w636585 : FiniteDimensional K (adjoin K (Set.range (T.w u))) := by
    apply finiteDimensional_adjoin
    rintro _ ⟨i, rfl⟩
    exact hw i
  apply finiteDimensional_adjoin
  rintro x (⟨i, rfl⟩ | hx)
  · exact hw i
  · set E₀ := adjoin K (Set.range (T.w u))
    have hM : (adjoin w687479 (v343061 (T.w 0))).toSubalgebra ≤ (restrictScalars w687479 E₀).toSubalgebra := by
      show adjoin w687479 (v343061 (T.w 0)) ≤ restrictScalars w687479 E₀
      have h1 : adjoin w687479 (Set.range (T.w u)) ≤ restrictScalars w687479 E₀ := by
        rw [restrictScalars_adjoin]; exact adjoin.mono _ _ _ Set.subset_union_right
      have h2 := (T.w548761 u).trans h1
      refine adjoin_le_iff.mpr ?_
      rintro _ ⟨i, j, rfl⟩
      exact div_mem (h2 (subset_adjoin _ _ ⟨i, rfl⟩)) (h2 (subset_adjoin _ _ ⟨j, rfl⟩))
    have ha : IsAlgebraic E₀ x := (T.w986816 x hx).tower_top_of_subalgebra_le hM
    exact isIntegral_trans (R := K) (A := E₀) x (isAlgebraic_iff_isIntegral.mp ha)

theorem w044436 (u : ℕ) : FiniteDimensional (adjoin w687479 (Set.range (T.w785456 u))) (T.w284578 u) := by
  have hmem : ∀ x, x ∈ adjoin (lift (adjoin w687479 (Set.range (T.w785456 u)))) (Set.range (T.w u) ∪ (T.Z : Set Ω)) ↔
      x ∈ T.w284578 u := fun x => by
    have h := SetLike.ext_iff.mp (T.w042607 u) x
    rwa [mem_restrictScalars] at h
  have := T.w120294 u
  let e : adjoin (lift (adjoin w687479 (Set.range (T.w785456 u)))) (Set.range (T.w u) ∪ (T.Z : Set Ω)) ≃+* T.w284578 u :=
    { toFun := fun x => ⟨x.1, (hmem x.1).1 x.2⟩, invFun := fun x => ⟨x.1, (hmem x.1).2 x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl,
      map_add' := fun _ _ => rfl }
  exact Module.Finite.of_equiv_equiv (liftAlgEquiv (adjoin w687479 (Set.range (T.w785456 u)))).symm.toRingEquiv e
    (RingHom.ext fun _ => rfl)
theorem w310041 (u : ℕ) (E : Derivation w687479 Ω Ω) (hE : ∀ c, E (T.s u c) = 0) (x : Ω) : E x = 0 := by
  classical
  have h0 : ∀ y ∈ Algebra.adjoin w687479 (Set.range (T.s u)), E y = 0 := by
    intro y hy
    have := E.eqOn_adjoin (D2 := 0) (s := Set.range (T.s u)) (by rintro _ ⟨c, rfl⟩; simpa using hE c) hy
    simpa using this
  let E' : Derivation (Algebra.adjoin w687479 (Set.range (T.s u))) Ω Ω :=
    { toFun := E, map_add' := E.map_add,
      map_smul' := fun k y => by
        show E ((k : Ω) * y) = (k : Ω) * E y
        rw [E.leibniz, h0 _ k.2, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := E.map_one_eq_zero,
      leibniz' := E.leibniz }
  have w745764 : ∀ y, E' y = E y := fun _ => rfl
  have := (T.v469795 u).isAlgebraic
  obtain ⟨p, hp0, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin w687479 (Set.range (T.s u))) x
  have hex : ∃ n, ∃ q : Polynomial (Algebra.adjoin w687479 (Set.range (T.s u))),
      q ≠ 0 ∧ Polynomial.aeval x q = 0 ∧ q.natDegree = n := ⟨_, p, hp0, hpx, rfl⟩
  obtain ⟨q, w190203, w255491, w516914⟩ := Nat.find_spec hex
  have w286472 : ∀ r : Polynomial (Algebra.adjoin w687479 (Set.range (T.s u))), r ≠ 0 → Polynomial.aeval x r = 0 →
      q.natDegree ≤ r.natDegree := fun r hr hrx => w516914 ▸ Nat.find_min' hex ⟨r, hr, hrx, rfl⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap w687479 Ω).injective
  have w795580 : q.natDegree ≠ 0 := by
    intro h
    have w335871 := w255491
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.aeval_C] at w335871
    have hc : q.coeff 0 = 0 := Subtype.ext w335871
    exact w190203 (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hc, map_zero])
  have w195987 : Polynomial.derivative q ≠ 0 := fun h =>
    w795580 (Polynomial.derivative_eq_zero.1 h)
  have hlt : (Polynomial.derivative q).natDegree < q.natDegree := Polynomial.natDegree_derivative_lt w795580
  have hdx : Polynomial.aeval x (Polynomial.derivative q) ≠ 0 := fun h =>
    absurd (w286472 _ w195987 h) (not_le.2 hlt)
  have key := E'.map_aeval q x
  rw [w255491, map_zero] at key
  rw [← w745764]
  exact (smul_eq_zero.1 key.symm).resolve_left hdx

theorem w212556 (u : ℕ) (a b : Fin (T.t + 1)) (z : Ω) : T.D u a (T.D u b z) = T.D u b (T.D u a z) := by
  have h := T.w310041 u ⁅T.D u a, T.D u b⁆ (fun c => by
    rw [Derivation.commutator_apply, T.dual u b c, T.dual u a c]
    split_ifs <;> simp) z
  rw [Derivation.commutator_apply, sub_eq_zero] at h
  exact h

theorem w603461 (u : ℕ) {l l' : List (Fin (T.t + 1))} (h : l.Perm l') (g : Ω) : w107538 (T.D u) l g = w107538 (T.D u) l' g := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (T.D u x) ih
  | swap x y l => exact T.w212556 u y x _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
theorem w563775 (K L : IntermediateField w687479 Ω) (hKL : K ≤ L) (D : Derivation w687479 Ω Ω)
    (hD : ∀ y ∈ K, D y ∈ K) (f : Ω) (hf : f ∈ L) (ha : IsAlgebraic K f) : D f ∈ L := by
  have key : ∀ p : Polynomial K, Polynomial.aeval f p ∈ L ∧
      D (Polynomial.aeval f p) - Polynomial.aeval f (Polynomial.derivative p) * D f ∈ L := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      refine ⟨by simpa using add_mem hp.1 hq.1, ?_⟩
      have := add_mem hp.2 hq.2
      convert this using 1
      simp only [map_add, Polynomial.derivative_add]
      ring
    | monomial n c =>
      have hc : (c : Ω) ∈ L := hKL c.2
      have w058356 : D c ∈ L := hKL (hD c c.2)
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial]
      refine ⟨mul_mem hc (pow_mem hf n), ?_⟩
      have e : D (algebraMap K Ω c * f ^ n) - algebraMap K Ω (c * n) * f ^ (n - 1) * D f = f ^ n * D c := by
        rw [Derivation.leibniz, Derivation.leibniz_pow]
        simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, IntermediateField.algebraMap_apply]
        ring
      rw [e]
      exact mul_mem (pow_mem hf n) w058356
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap w687479 K).injective
  have hsep : (minpoly K f).Separable := (minpoly.irreducible ha.isIntegral).separable
  have hq := hsep.aeval_derivative_ne_zero (minpoly.aeval K f)
  obtain ⟨-, h2⟩ := key (minpoly K f)
  obtain ⟨h3, -⟩ := key (Polynomial.derivative (minpoly K f))
  rw [minpoly.aeval, map_zero, zero_sub] at h2
  have h4 := neg_mem h2
  rw [neg_neg] at h4
  have h5 : D f = (Polynomial.aeval f (Polynomial.derivative (minpoly K f)))⁻¹ *
      (Polynomial.aeval f (Polynomial.derivative (minpoly K f)) * D f) := by
    field_simp
  rw [h5]
  exact mul_mem (inv_mem h3) h4

theorem w994201 (D : Derivation w687479 Ω Ω) (z : Ω) (hz : z ≠ 0) (e : ℤ) :
    D (z ^ e) = (e : Ω) * z ^ e / z * D z := by
  cases e with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      field_simp
  | negSucc n =>
    rw [zpow_negSucc, Derivation.leibniz_inv, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Int.cast_negSucc, Nat.add_sub_cancel]
    rw [pow_succ]
    field_simp
    ring

theorem w037532 (T : w436027 S Ω) (u : ℕ) (z : Ω) (hz : ∀ i, T.w u i / z ∈ T.Φ u) (y : Ω)
    (hy : y ∈ Submodule.span w687479 (Set.range (T.w u))) : y / z ∈ T.Φ u := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hz i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_div]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [smul_div_assoc]
    exact (T.Φ u).smul_mem hx

theorem w638265 (T : w436027 S Ω) (u : ℕ) :
    adjoin w687479 (Set.range fun b => T.s u b / T.s u 0) ≤ T.Φ u := by
  rw [adjoin_le_iff]
  rintro _ ⟨b, rfl⟩
  have h1 : ∀ i, T.s u 0 / T.w u i ∈ T.Φ u := fun i =>
    w037532 T u (T.w u i) (fun j => subset_adjoin _ _ (Or.inl ⟨j, i, rfl⟩)) _ (T.w973594 u 0)
  have h2 : ∀ i, T.w u i / T.s u 0 ∈ T.Φ u := fun i => by
    rw [← inv_div]
    exact inv_mem (h1 i)
  exact w037532 T u (T.s u 0) h2 _ (T.w973594 u b)

theorem w157644 (T : w436027 S Ω) (u : ℕ) (a : Fin (T.t + 1)) (y : Ω)
    (hy : y ∈ adjoin w687479 (Set.range fun b => T.s u b / T.s u 0)) :
    (T.s u 0 • T.D u a) y ∈ adjoin w687479 (Set.range fun b => T.s u b / T.s u 0) := by
  have hs0 : T.s u 0 ≠ 0 := (T.w855353 u).1.ne_zero
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    have e : (T.s u 0 • T.D u a) (T.s u b / T.s u 0) =
        (if a = b then 1 else 0) - T.s u b / T.s u 0 * (if a = 0 then 1 else 0) := by
      rw [Derivation.smul_apply, Derivation.leibniz_div, T.dual, T.dual]
      simp only [smul_eq_mul]
      field_simp
    rw [e]
    refine sub_mem ?_ (mul_mem (subset_adjoin _ _ ⟨b, rfl⟩) ?_)
    · split_ifs
      · exact one_mem _
      · exact zero_mem _
    · split_ifs
      · exact one_mem _
      · exact zero_mem _
  | algebraMap x =>
    rw [Derivation.map_algebraMap]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem w177912 (K : IntermediateField w687479 Ω) (A : Subalgebra K Ω) (L : IntermediateField w687479 Ω)
    (h : ∀ y ∈ A, y ∈ L) (x : Ω) (hx : Transcendental L x) : Transcendental A x := by
  let i : A →+* L :=
    { toFun := fun y => ⟨y.1, h y.1 y.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  exact Transcendental.of_ringHom_of_comp_eq i (RingHom.id Ω) hx
    (fun y z hyz => Subtype.ext (congrArg Subtype.val hyz :)) (RingHom.ext fun _ => rfl)

theorem w149047 (B : Subalgebra w687479 Ω) (K : IntermediateField w687479 Ω) (A : Subalgebra K Ω)
    (h : ∀ y ∈ B, y ∈ A) (x : Ω) (hx : IsAlgebraic B x) : IsAlgebraic A x := by
  let i : B →+* A :=
    { toFun := fun y => ⟨y.1, h y.1 y.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  exact hx.ringHom_of_comp_eq i (RingHom.id Ω)
    (fun y z hyz => Subtype.ext (congrArg Subtype.val hyz :)) (RingHom.ext fun _ => rfl)

theorem w856763 (K : IntermediateField w687479 Ω) (x y : Ω) (hx : Transcendental K x)
    (hy : Transcendental (Algebra.adjoin K {x}) y) : Transcendental (Algebra.adjoin K {y}) x := by
  have w573381 : AlgebraicIndependent K (fun o : Option Unit => o.elim y (fun _ => x)) := by
    refine AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_unique_type_iff.2 hx, ?_⟩
    rw [Set.range_const]
    exact hy
  have hg : Function.Injective (fun o : Option Unit => o.elim (some ()) (fun _ => none)) := by
    intro a b hab
    cases a <;> cases b <;> simp_all
  have hw : AlgebraicIndependent K (fun o : Option Unit => o.elim x (fun _ => y)) := by
    convert w573381.comp _ hg using 1
    funext o
    cases o <;> rfl
  have h2 := (AlgebraicIndependent.option_iff.1 hw).2
  rw [Set.range_const] at h2
  exact h2

theorem w311576 (T : w436027 S Ω) (u : ℕ) (f : Ω) (hf : f ∈ T.Φ u) :
    IsAlgebraic (adjoin w687479 (Set.range fun b => T.s u b / T.s u 0)) f := by
  have hs0 : T.s u 0 ≠ 0 := (T.w855353 u).1.ne_zero
  have w589761 := w638265 T u
  by_contra w592256
  have hsub : ∀ y ∈ Algebra.adjoin (adjoin w687479 (Set.range fun b => T.s u b / T.s u 0)) {f}, y ∈ T.Φ u := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact hf
    | algebraMap r => exact w589761 r.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have w342257 := w856763 _ f (T.s u 0) w592256
    (w177912 _ _ (T.Φ u) hsub _ (T.w855353 u).1)
  have w804401 : ∀ y ∈ Algebra.adjoin w687479 (Set.range (T.s u)),
      y ∈ Algebra.adjoin (adjoin w687479 (Set.range fun b => T.s u b / T.s u 0)) {T.s u 0} := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      have e : T.s u b = algebraMap (adjoin w687479 (Set.range fun b => T.s u b / T.s u 0)) Ω
          ⟨T.s u b / T.s u 0, subset_adjoin _ _ ⟨b, rfl⟩⟩ * T.s u 0 := by
        simp [IntermediateField.algebraMap_apply, div_mul_cancel₀ _ hs0]
      rw [e]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
    | algebraMap r =>
      rw [IsScalarTower.algebraMap_apply w687479 (adjoin w687479 (Set.range fun b => T.s u b / T.s u 0)) Ω]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have halg : Algebra.IsAlgebraic (Algebra.adjoin w687479 (Set.range (T.s u))) Ω := (T.v469795 u).isAlgebraic
  exact w342257 (w149047 _ _ _ w804401 f (halg.isAlgebraic f))

theorem w276829 {g : Ω} {e : ℤ} (h : T.w830580 u g e) (a) : T.w830580 u (T.D u a g) (e - 1) := by
  have hs0 : T.s u 0 ≠ 0 := (T.w855353 u).1.ne_zero
  have hf : g / T.s u 0 ^ e ∈ T.Φ u := h
  have hD' : (T.s u 0 • T.D u a) (g / T.s u 0 ^ e) ∈ T.Φ u :=
    w563775 _ (T.Φ u) (w638265 T u) _ (w157644 T u a) _ hf
      (w311576 T u _ hf)
  show T.D u a g / T.s u 0 ^ (e - 1) ∈ T.Φ u
  have key : T.D u a g / T.s u 0 ^ (e - 1) = (T.s u 0 • T.D u a) (g / T.s u 0 ^ e) +
      (e : Ω) * (if a = 0 then 1 else 0) * (g / T.s u 0 ^ e) := by
    rw [Derivation.smul_apply, Derivation.leibniz_div, w994201 _ _ hs0, T.dual]
    simp only [smul_eq_mul]
    rw [zpow_sub_one₀ hs0]
    have hz : T.s u 0 ^ e ≠ 0 := zpow_ne_zero e hs0
    field_simp
    ring
  rw [key]
  refine add_mem hD' (mul_mem (mul_mem (intCast_mem _ e) ?_) hf)
  split_ifs
  · exact one_mem _
  · exact zero_mem _
theorem w844374 (u : ℕ) (j : S.ι) (P : S.R) (m : ℕ) (hP : P.IsHomogeneous m) :
    aeval (T.w u) P / T.w u j ^ m ∈ T.Φ u := by
  have hr : ∀ i, T.w u i / T.w u j ∈ T.Φ u := fun i =>
    (subset_adjoin w687479 (v343061 (T.w u) ∪ T.Z) (Or.inl ⟨i, j, rfl⟩) : _)
  rw [P.as_sum]
  rw [map_sum, Finset.sum_div]
  refine sum_mem fun α hα => ?_
  have w795580 : α.degree = m := by
    have := hP (mem_support_iff.mp hα)
    rw [Finsupp.degree_eq_weight_one]; exact this
  rw [aeval_monomial, mul_div_assoc]
  refine mul_mem (IntermediateField.algebraMap_mem _ _) ?_
  have hp : (α.prod fun i k => T.w u i ^ k) / T.w u j ^ m = α.prod fun i k => (T.w u i / T.w u j) ^ k := by
    have w237745 : ∑ i ∈ α.support, α i = m := w795580
    rw [← w237745, Finsupp.prod, Finsupp.prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [div_pow]
  rw [hp]
  exact prod_mem fun i _ => pow_mem (hr i) _

theorem w019602 {ι : Type} (K : IntermediateField w687479 Ω) (f : ι → Ω) (c y : Ω)
    (hy : y ∈ Submodule.span w687479 (Set.range f)) (hf : ∀ i, f i / c ∈ K) : y / c ∈ K := by
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hf i
  | zero => rw [zero_div]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_div_assoc]; exact K.smul_mem hx

theorem w946639 (u : ℕ) (hs : T.s (u + 1) 0 ≠ 0) :
    T.s u 0 / T.s (u + 1) 0 ^ S.d ∈ T.Φ (u + 1) := by
  obtain ⟨j, hj⟩ : ∃ j, T.w (u + 1) j ≠ 0 := by
    by_contra h
    push Not at h
    apply hs
    have h0 := T.w973594 (u + 1) 0
    have : Set.range (T.w (u + 1)) ⊆ {0} := by
      rintro _ ⟨i, rfl⟩; exact h i
    have h1 := Submodule.span_mono (R := w687479) this h0
    simpa using h1
  have h1 : T.s u 0 / T.w (u + 1) j ^ S.d ∈ T.Φ (u + 1) := by
    refine w019602 _ (T.w u) _ _ (T.w973594 u 0) fun i => ?_
    have : T.w u i = aeval (T.w (u + 1)) (S.F i) := by
      rw [← T.app u]; rfl
    rw [this]
    exact w844374 T (u + 1) j _ _ (S.w169362 i)
  have h2 : T.s (u + 1) 0 / T.w (u + 1) j ∈ T.Φ (u + 1) := by
    refine w019602 _ (T.w (u + 1)) _ _ (T.w973594 (u + 1) 0) fun i => ?_
    exact (subset_adjoin w687479 (v343061 (T.w (u + 1)) ∪ T.Z) (Or.inl ⟨i, j, rfl⟩) : _)
  have he : T.s u 0 / T.s (u + 1) 0 ^ S.d =
      (T.s u 0 / T.w (u + 1) j ^ S.d) / (T.s (u + 1) 0 / T.w (u + 1) j) ^ S.d := by
    rw [div_pow]
    field_simp
  rw [he]
  exact div_mem h1 (pow_mem h2 _)

theorem w952328 (u : ℕ) (hs : ∀ v, T.s v 0 ≠ 0) (J : ℕ) :
    T.s u 0 / T.s (u + J) 0 ^ (S.d ^ J) ∈ T.Φ (u + J) := by
  induction J with
  | zero => simp [div_self (hs u)]
  | succ J ih =>
    have he : T.s u 0 / T.s (u + (J + 1)) 0 ^ (S.d ^ (J + 1)) =
        (T.s u 0 / T.s (u + J) 0 ^ (S.d ^ J)) * (T.s (u + J) 0 / T.s (u + J + 1) 0 ^ S.d) ^ (S.d ^ J) := by
      have h1 := hs (u + J)
      have h2 := hs (u + J + 1)
      rw [← add_assoc, pow_succ, pow_mul', div_pow, ← pow_mul]
      field_simp
    rw [he]
    exact mul_mem (T.w298112 (by omega) ih) (pow_mem (w946639 T (u + J) (hs _)) _)

theorem w701147 {g : Ω} {e : ℤ} (h : T.w830580 u g e) (J : ℕ) : T.w830580 (u + J) g (S.d ^ J * e) := by
  have hs : ∀ v, T.s v 0 ≠ 0 := fun v => ((T.v469795 v).1.transcendental 0).ne_zero
  have hx := w952328 T u hs J
  have hg : g / T.s u 0 ^ e ∈ T.Φ (u + J) := T.w298112 (by omega) h
  have he : g / T.s (u + J) 0 ^ ((S.d : ℤ) ^ J * e) =
      g / T.s u 0 ^ e * (T.s u 0 / T.s (u + J) 0 ^ (S.d ^ J)) ^ e := by
    have h1 := hs u
    have h2 := hs (u + J)
    rw [div_zpow, ← zpow_natCast (T.s (u + J) 0) (S.d ^ J), ← zpow_mul]
    push_cast
    field_simp
  show g / T.s (u + J) 0 ^ ((S.d : ℤ) ^ J * e) ∈ T.Φ (u + J)
  rw [he]
  exact mul_mem hg (zpow_mem hx e)
theorem w358120 (w : S.ι → Ω) (K : IntermediateField w687479 Ω) (hK : v343061 w ⊆ K) (j : S.ι)
    (s : Ω) (hs : s ∈ Submodule.span w687479 (Set.range w)) : s / w j ∈ K := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hK ⟨i, j, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def, mul_div_assoc]
    exact mul_mem (IntermediateField.algebraMap_mem K c) hx

theorem w294137 (w : S.ι → Ω) (s : Ω) (hs : s ∈ Submodule.span w687479 (Set.range w))
    (h : s ≠ 0) : ∃ j, w j ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  clear h
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hc i
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | smul c x _ hx => rw [hx, smul_zero]

theorem w352029 (w : S.ι → Ω) (K : IntermediateField w687479 Ω) (hK : v343061 w ⊆ K) (s : Ω)
    (hs : s ∈ Submodule.span w687479 (Set.range w)) (m : ℕ) (P : S.R) (hP : P.IsHomogeneous m) :
    aeval w P / s ^ m ∈ K := by
  rw [aeval_def, eval₂_eq', Finset.sum_div]
  refine sum_mem fun d hd => ?_
  have hdm : ∑ i, d i = m := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hP (mem_support_iff.mp hd)
  by_cases hs0 : s = 0
  · subst hs0
    by_cases hm : m = 0
    · subst hm
      have w579870 : ∀ i, d i = 0 := fun i => by
        have := Finset.sum_eq_zero_iff.mp hdm i (Finset.mem_univ i)
        exact this
      have : ∏ i, w i ^ d i = 1 := Finset.prod_eq_one fun i _ => by rw [w579870 i, pow_zero]
      rw [this, pow_zero, mul_one, div_one]
      exact IntermediateField.algebraMap_mem K _
    · rw [zero_pow hm, _root_.div_zero]
      exact zero_mem K
  · obtain ⟨j, hj⟩ := w294137 w s hs hs0
    have hsj := w358120 w K hK j s hs
    have h1 : ∏ i, (w i / w j) ^ d i = (∏ i, w i ^ d i) / w j ^ m := by
      simp_rw [div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum Finset.univ d (w j), hdm]
    have key : (algebraMap w687479 Ω (P.coeff d) * ∏ i, w i ^ d i) / s ^ m =
        algebraMap w687479 Ω (P.coeff d) * (∏ i, (w i / w j) ^ d i) / (s / w j) ^ m := by
      rw [h1, div_pow]
      field_simp
    rw [key]
    exact div_mem (mul_mem (IntermediateField.algebraMap_mem K _) (prod_mem fun i _ => pow_mem (hK ⟨i, j, rfl⟩) _))
      (pow_mem hsj _)

theorem w687360 (A : Subalgebra w687479 Ω) (w : S.ι → Ω) (hw : ∀ i, IsIntegral A (w i)) (P : S.R) :
    IsIntegral A (aeval w P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply w687479 A Ω a]
    exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (hw i)

theorem w032591 {P : S.R} (h : P.IsHomogeneous m) : T.w830580 u (aeval (T.w u) P) m ∧ T.Int u (aeval (T.w u) P) := by
  refine ⟨?_, w687360 _ (T.w u) (T.w293828 u) P⟩
  unfold w830580 Φ
  rw [zpow_natCast]
  exact w352029 (T.w u) _ (fun x hx => subset_adjoin _ _ (Or.inl hx)) (T.s u 0) (T.w973594 u 0) m P h
theorem w361225 (A B : Type) [CommRing A] [CommRing B] [Algebra A Ω] [Algebra B Ω] (f : A →+* B)
    (hf : ∀ a, algebraMap B Ω (f a) = algebraMap A Ω a) {g : Ω} (hg : IsIntegral A g) : IsIntegral B g := by
  have := IsIntegral.map_of_comp_eq f (RingHom.id Ω) (RingHom.ext fun a => by simp [hf]) hg
  simpa using this

theorem w300001 (V : ValuationSubring Ω) {g : Ω} (hg : IsIntegral V g) : g ∈ V := by
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff).mp hg
  exact y.2

theorem w804687 (X : Set Ω) (V : ValuationSubring Ω) (hV : Over w687479 V) (hX : X ⊆ V) :
    ∀ x ∈ Algebra.adjoin w687479 X, x ∈ V := by
  intro x hx
  let W : Subalgebra w687479 Ω := { V.toSubring with algebraMap_mem' := hV }
  exact Algebra.adjoin_le (S := W) hX hx

theorem w036315 (X : Set Ω) (g : Ω) : IsIntegral (Algebra.adjoin w687479 X) g ↔
    ∀ V : ValuationSubring Ω, Over w687479 V → X ⊆ V → g ∈ V := by
  constructor
  · intro hg V hV hX
    apply w300001 V
    let f : Algebra.adjoin w687479 X →+* V :=
      { toFun := fun a => ⟨a.1, w804687 X V hV hX a.1 a.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact w361225 _ _ f (fun _ => rfl) hg
  · intro h
    have hmem : g ∈ (integralClosure (Subring.closure (Set.range (algebraMap w687479 Ω) ∪ X)) Ω).toSubring := by
      rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
      intro V
      exact h V.1 (fun c => V.2 (Or.inl ⟨c, rfl⟩)) (fun x hx => V.2 (Or.inr hx))
    have hI : IsIntegral (Subring.closure (Set.range (algebraMap w687479 Ω) ∪ X)) g := hmem
    have hsub : ∀ x ∈ Subring.closure (Set.range (algebraMap w687479 Ω) ∪ X), x ∈ Algebra.adjoin w687479 X := by
      intro x hx
      rw [← Algebra.adjoin_eq_ring_closure] at hx
      exact hx
    let f : Subring.closure (Set.range (algebraMap w687479 Ω) ∪ X) →+* Algebra.adjoin w687479 X :=
      { toFun := fun a => ⟨a.1, hsub a.1 a.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact w361225 _ _ f (fun _ => rfl) hI

theorem w102013 (u : ℕ) (V : ValuationSubring Ω) (hV : Over w687479 V) :
    Set.range (T.s u) ⊆ V ↔ Set.range (T.w u) ⊆ V := by
  constructor
  · rintro h _ ⟨i, rfl⟩
    exact (w036315 _ _).mp (T.w293828 u i) V hV h
  · rintro h _ ⟨a, rfl⟩
    exact w804687 _ V hV h _ (Algebra.span_le_adjoin w687479 _ (T.w973594 u a))

theorem w757761 (u : ℕ) (V : ValuationSubring Ω) (hV : Over w687479 V) :
    Set.range (T.w u) ⊆ V ↔ Set.range (T.w (u + 1)) ⊆ V := by
  constructor
  · intro h
    have happ : ∀ i, aeval (T.w (u + 1)) (S.F i) = T.w u i := fun i => congrFun (T.app u) i
    have w660186 : ∀ i, T.w (u + 1) (.inl i) ∈ V := by
      have hp := S.pole Ω (T.w (u + 1)) V hV (T.on (u + 1))
      have h1 : w874281 V (fun i => aeval (T.w (u + 1)) (S.F (.inl i))) ≤ 1 :=
        Finset.sup_le fun i _ => (V.valuation_le_one_iff _).mpr (by
          show aeval (T.w (u + 1)) (S.F (.inl i)) ∈ V
          rw [happ]; exact h ⟨_, rfl⟩)
      rw [max_eq_left h1] at hp
      have h2 : max 1 (w874281 V fun i => T.w (u + 1) (.inl i)) ≤ 1 :=
        calc _ ≤ (max 1 (w874281 V fun i => T.w (u + 1) (.inl i))) ^ S.d :=
              le_self_pow (le_max_left _ _) (by have := S.two_le; omega)
          _ = 1 := hp.symm
      intro i
      exact (V.valuation_le_one_iff _).mp ((Finset.le_sup (f := fun i => V.valuation (T.w (u + 1) (.inl i)))
        (Finset.mem_univ i)).trans ((le_max_right _ _).trans h2))
    rintro _ ⟨j, rfl⟩
    rcases j with i | j
    · exact w660186 i
    · obtain ⟨χ, hχ, hI⟩ := S.integral j
      have h0 := T.on (u + 1) hI
      rw [w001567, RingHom.mem_ker] at h0
      let φ : MvPolynomial (Fin S.n) w687479 →ₐ[w687479] Algebra.adjoin w687479 (Set.range fun i => T.w (u + 1) (.inl i)) :=
        aeval fun i => ⟨T.w (u + 1) (.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩
      have hc : ((Algebra.adjoin w687479 (Set.range fun i => T.w (u + 1) (.inl i))).val.comp φ) =
          (aeval (T.w (u + 1))).comp (rename Sum.inl) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [φ]
      have hint : IsIntegral (Algebra.adjoin w687479 (Set.range fun i => T.w (u + 1) (.inl i))) (T.w (u + 1) (.inr j)) := by
        refine ⟨χ.map φ.toRingHom, hχ.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have hc' : (algebraMap (Algebra.adjoin w687479 (Set.range fun i => T.w (u + 1) (.inl i))) Ω).comp φ.toRingHom =
            (aeval (T.w (u + 1))).toRingHom.comp (rename Sum.inl : MvPolynomial (Fin S.n) w687479 →ₐ[w687479] _).toRingHom := by
          have := congrArg AlgHom.toRingHom hc
          exact this
        rw [hc']
        have e := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) w687479 →ₐ[w687479] _).toRingHom
          (aeval (T.w (u + 1))).toRingHom (X (.inr j))
        convert e.symm.trans h0 using 2
        all_goals simp
      exact (w036315 _ _).mp hint V hV (by rintro _ ⟨i, rfl⟩; exact w660186 i)
  · rintro h _ ⟨i, rfl⟩
    rw [← T.app u]
    apply w804687 _ V hV h
    show aeval (T.w (u + 1)) (S.F i) ∈ _
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩

theorem w566765 (u : ℕ) (g : Ω) : T.Int u g ↔ T.Int (u + 1) g := by
  simp only [w436027.Int]
  rw [w036315, w036315]
  exact forall_congr' fun V => forall_congr' fun hV => by
    rw [w102013 T u V hV, w102013 T (u + 1) V hV, w757761 T u V hV]

theorem w652152 (u : ℕ) (g : Ω) : T.Int 0 g ↔ T.Int u g := by
  induction u with
  | zero => rfl
  | succ u ih => exact ih.trans (w566765 T u g)

theorem w912447 (u u' : ℕ) (g : Ω) : T.Int u g ↔ T.Int u' g :=
  (w652152 T u g).symm.trans (w652152 T u' g)
theorem w317725 {K L : Type} [Field K] [Field L] [Algebra K L] (f : L) (hf : Transcendental K f)
    {g : L} (hg : g ∈ K⟮f⟯) (M : Polynomial (Polynomial K)) (hM : M.Monic)
    (h : M.eval₂ (Polynomial.aeval f).toRingHom g = 0) : ∃ p : Polynomial K, Polynomial.aeval f p = g := by
  let e := RatFunc.algEquivOfTranscendental f hf
  let ι : RatFunc K →+* L := (K⟮f⟯).val.toRingHom.comp (e : RatFunc K →+* K⟮f⟯)
  have hι : ∀ p : Polynomial K, ι (algebraMap _ _ p) = Polynomial.aeval f p := by
    intro p
    simp [ι, e]
  have w337739 : Function.Injective ι := ι.injective
  obtain ⟨r, hr⟩ : ∃ r, ι r = g := ⟨e.symm ⟨g, hg⟩, by simp [ι]⟩
  have hcomp : ι.comp (algebraMap (Polynomial K) (RatFunc K)) = (Polynomial.aeval f).toRingHom :=
    RingHom.ext hι
  have hint : IsIntegral (Polynomial K) r := by
    refine ⟨M, hM, w337739 ?_⟩
    rw [Polynomial.hom_eval₂, hcomp, hr, map_zero]
    exact h
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨p, by rw [← hι, hp, hr]⟩

theorem w105818 {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] (P : Polynomial K → Prop)
    (h0 : P 0) (hsub : ∀ a b, P a → P b → P (a - b))
    (w387345 : ∀ (c : k) a, P a → P (Polynomial.C (algebraMap k K c) * a)) (q : Polynomial K)
    (hq : ∀ c : k, P (q.comp (Polynomial.C (algebraMap k K c) * Polynomial.X))) (e : ℕ) :
    P (Polynomial.monomial e (q.coeff e)) := by
  classical
  have w081924 : ∀ a b, P a → P b → P (a + b) := fun a b ha hb => by
    have := hsub a (0 - b) ha (hsub 0 b h0 hb)
    simpa using this
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial K), (∀ i ∈ s, P (f i)) → P (∑ i ∈ s, f i) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact w081924 _ _ (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))
  have w313712 : ∀ q : Polynomial K, (∀ c : k, P (q.comp (Polynomial.C (algebraMap k K c) * Polynomial.X))) → P q := by
    intro q hP
    simpa using hP 1
  have key : ∀ N (q : Polynomial K), q.natDegree ≤ N →
      (∀ c : k, P (q.comp (Polynomial.C (algebraMap k K c) * Polynomial.X))) →
      ∀ e, P (Polynomial.monomial e (q.coeff e)) := by
    intro N
    induction N with
    | zero =>
      intro q hq hP e
      have w094685 : P q := w313712 q hP
      rcases Nat.eq_zero_or_pos e with rfl | he
      · have h2 : Polynomial.monomial 0 (q.coeff 0) = q := by
          rw [Polynomial.monomial_zero_left]
          exact (Polynomial.eq_C_of_natDegree_le_zero hq).symm
        rw [h2]; exact w094685
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact h0
    | succ N ih =>
      intro q hq hP
      set q' := q.comp (Polynomial.C (algebraMap k K 2) * Polynomial.X) -
        Polynomial.C (algebraMap k K (2 ^ (N + 1))) * q with hq'
      have w639332 : ∀ e, q'.coeff e = (algebraMap k K (2 ^ e - 2 ^ (N + 1))) * q.coeff e := by
        intro e
        simp only [q', Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff]
        rw [map_sub, map_pow, map_pow, map_ofNat]
        ring
      have w795580 : q'.natDegree ≤ N := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro e he
        rw [w639332]
        rcases Nat.lt_or_ge (N + 1) e with h | h
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
        · have : e = N + 1 := by
            have : N < e := by exact_mod_cast he
            omega
          subst this; simp
      have hP' : ∀ c : k, P (q'.comp (Polynomial.C (algebraMap k K c) * Polynomial.X)) := by
        intro c
        have e1 : q'.comp (Polynomial.C (algebraMap k K c) * Polynomial.X) =
            q.comp (Polynomial.C (algebraMap k K (2 * c)) * Polynomial.X) -
              Polynomial.C (algebraMap k K (2 ^ (N + 1))) *
                q.comp (Polynomial.C (algebraMap k K c) * Polynomial.X) := by
          ext n
          simp only [q', Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp]
          simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff]
          rw [map_mul, mul_pow]
          ring
        rw [e1]
        exact hsub _ _ (hP _) (w387345 _ _ (hP c))
      have w800715 : ∀ e, e ≤ N → P (Polynomial.monomial e (q.coeff e)) := by
        intro e he
        have w713276 : (2 : k) ^ e - 2 ^ (N + 1) ≠ 0 := by
          intro h
          have h3 : ((2 ^ e : ℕ) : k) = ((2 ^ (N + 1) : ℕ) : k) := by
            push_cast; exact sub_eq_zero.mp h
          have h4 := Nat.pow_right_injective (le_refl 2) (Nat.cast_injective h3)
          omega
        have h1 := w387345 ((2 ^ e - 2 ^ (N + 1))⁻¹) _ (ih q' w795580 hP' e)
        convert h1 using 1
        rw [Polynomial.C_mul_monomial, w639332, ← mul_assoc, ← map_mul, inv_mul_cancel₀ w713276, map_one, one_mul]
      intro e
      rcases Nat.lt_or_ge (N + 1) e with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact h0
      rcases Nat.lt_or_ge e (N + 1) with h' | h'
      · exact w800715 e (by omega)
      have he : e = N + 1 := by omega
      subst he
      have hs := Polynomial.as_sum_range' q (N + 2) (by omega)
      rw [Finset.sum_range_succ] at hs
      have h5 : Polynomial.monomial (N + 1) (q.coeff (N + 1)) =
          q - ∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (q.coeff i) := by
        rw [eq_sub_iff_add_eq, add_comm]
        exact hs.symm
      rw [h5]
      exact hsub _ _ (w313712 q hP) (hsum _ _ fun i hi => w800715 i (by simp at hi; omega))
  exact key _ q le_rfl hq e

theorem w758957 {y : Ω} (hy : y ∈ Submodule.span w687479 (Set.range (T.w u))) (i : S.ι) :
    y / T.w u i ∈ T.Φ u := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact subset_adjoin _ _ (Or.inl ⟨j, i, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_div]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def, mul_div_assoc]
    exact mul_mem (IntermediateField.algebraMap_mem _ c) hx

theorem w726632 (a : Fin (T.t + 1)) : T.s u a / T.s u 0 ∈ T.Φ u := by
  by_cases h0 : T.s u 0 = 0
  · simp [h0]
  obtain ⟨i, hi⟩ : ∃ i, T.w u i ≠ 0 := by
    by_contra w713276
    push Not at w713276
    apply h0
    have w217862 := T.w973594 u 0
    have : Set.range (T.w u) ⊆ ({0} : Set Ω) := by
      rintro _ ⟨j, rfl⟩
      exact w713276 j
    have := Submodule.span_mono (R := w687479) this w217862
    simpa using this
  rw [← div_div_div_cancel_right₀ hi]
  exact div_mem (T.w758957 (T.w973594 u a) i) (T.w758957 (T.w973594 u 0) i)

theorem w769798 {g : Ω} (hg : g ∈ T.w284578 u) (h : T.Int u g) : ∃ c : ℕ →₀ Ω, g = c.sum (fun _ x => x) ∧
    ∀ e, T.Int u (c e) ∧ T.w830580 u (c e) e := by
  obtain ⟨w592256, hsup⟩ := T.w855353 u
  have w308160 : T.s u 0 ≠ 0 := w592256.ne_zero
  let r : Fin (T.t + 1) → T.Φ u := fun a => ⟨T.s u a / T.s u 0, T.w726632 a⟩
  have hr : ∀ a, (r a : Ω) * T.s u 0 = T.s u a := fun a => div_mul_cancel₀ _ w308160
  let ψ : MvPolynomial (Fin (T.t + 1)) w687479 →ₐ[w687479] Polynomial (T.Φ u) :=
    MvPolynomial.aeval (fun a => Polynomial.C (r a) * Polynomial.X)
  have hψ : ((Polynomial.aeval (T.s u 0)).restrictScalars w687479).comp ψ = MvPolynomial.aeval (T.s u) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp [ψ, hr]
  let B := Algebra.adjoin w687479 (Set.range (T.s u))
  let φ : MvPolynomial (Fin (T.t + 1)) w687479 →ₐ[w687479] B :=
    MvPolynomial.aeval (fun a => ⟨T.s u a, Algebra.subset_adjoin ⟨a, rfl⟩⟩)
  have hφ : B.val.comp φ = MvPolynomial.aeval (T.s u) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp [φ]
  have w398641 : Function.Surjective φ := by
    rintro ⟨b, hb⟩
    have hb' : b ∈ (MvPolynomial.aeval (R := w687479) (T.s u)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact hb
    obtain ⟨P, hP⟩ := hb'
    refine ⟨P, Subtype.ext ?_⟩
    show (φ P : Ω) = b
    rw [← hP, ← hφ]
    rfl
  have hcomp : (Polynomial.aeval (T.s u 0)).toRingHom.comp ψ.toRingHom = (algebraMap (↥B) Ω).comp φ.toRingHom := by
    apply RingHom.ext
    intro P
    have h1 := congrArg (fun F => F P) hψ
    have h2 := congrArg (fun F => F P) hφ
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h1 h2
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h1, ← h2]
    rfl
  obtain ⟨M0, w646646, w825307⟩ := h
  obtain ⟨w064955, w721365, -, hM1⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := φ.toRingHom)
    ((Polynomial.lifts_iff_coeff_lifts _).mpr fun n => w398641 _) w646646
  have w000881 : ∀ q : Polynomial (T.Φ u), Polynomial.aeval (T.s u 0) q = g →
      Polynomial.aeval (T.s u 0) (w064955.eval₂ ψ.toRingHom q) = 0 := by
    intro q hq
    calc Polynomial.aeval (T.s u 0) (w064955.eval₂ ψ.toRingHom q)
        = (Polynomial.aeval (T.s u 0)).toRingHom (w064955.eval₂ ψ.toRingHom q) := rfl
      _ = w064955.eval₂ ((Polynomial.aeval (T.s u 0)).toRingHom.comp ψ.toRingHom)
          ((Polynomial.aeval (T.s u 0)).toRingHom q) := Polynomial.hom_eval₂ _ _ _ _
      _ = w064955.eval₂ ((algebraMap (↥B) Ω).comp φ.toRingHom) g := by
          rw [hcomp]
          congr 1
      _ = 0 := by
          rw [← Polynomial.eval₂_map, w721365]
          exact w825307
  have w333139 : g ∈ (T.Φ u)⟮T.s u 0⟯ := by
    rw [← IntermediateField.mem_restrictScalars (K := w687479), restrictScalars_adjoin_eq_sup, hsup]
    exact hg
  have hM2 : (w064955.map ψ.toRingHom).eval₂ (Polynomial.aeval (T.s u 0)).toRingHom g = 0 := by
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.eval₂_map, w721365]
    exact w825307
  obtain ⟨p, hp⟩ := w317725 (T.s u 0) w592256 w333139 (w064955.map ψ.toRingHom) (hM1.map _) hM2
  have hinj : Function.Injective (Polynomial.aeval (R := T.Φ u) (T.s u 0)) :=
    (transcendental_iff_injective).mp w592256
  have w458778 : w064955.eval₂ ψ.toRingHom p = 0 := hinj (by rw [w000881 p hp, map_zero])
  let _ : Algebra (MvPolynomial (Fin (T.t + 1)) w687479) (Polynomial (T.Φ u)) := ψ.toRingHom.toAlgebra
  have w256395 : ∀ c : w687479, IsIntegral (MvPolynomial (Fin (T.t + 1)) w687479)
      (p.comp (Polynomial.C (algebraMap w687479 (T.Φ u) c) * Polynomial.X)) := by
    intro c
    let τ : Polynomial (T.Φ u) →+* Polynomial (T.Φ u) :=
      Polynomial.compRingHom (Polynomial.C (algebraMap w687479 (T.Φ u) c) * Polynomial.X)
    let ρ : MvPolynomial (Fin (T.t + 1)) w687479 →ₐ[w687479] MvPolynomial (Fin (T.t + 1)) w687479 :=
      MvPolynomial.aeval (fun a => MvPolynomial.C c * MvPolynomial.X a)
    have w660011 : τ.comp ψ.toRingHom = ψ.toRingHom.comp ρ.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro x
        simp [τ, ρ, ψ]
      · intro a
        simp [τ, ρ, ψ]
        ring
    refine ⟨w064955.map ρ.toRingHom, hM1.map _, ?_⟩
    show Polynomial.eval₂ ψ.toRingHom (τ p) (w064955.map ρ.toRingHom) = 0
    rw [Polynomial.eval₂_map, ← w660011, ← Polynomial.hom_eval₂, w458778, map_zero]
  have w258903 : ∀ e, IsIntegral (MvPolynomial (Fin (T.t + 1)) w687479) (Polynomial.monomial e (p.coeff e)) := by
    intro e
    refine w105818 (k := w687479) (fun q => IsIntegral (MvPolynomial (Fin (T.t + 1)) w687479) q)
      isIntegral_zero (fun a b ha hb => ha.sub hb) ?_ p w256395 e
    intro c a ha
    have hC : Polynomial.C (algebraMap w687479 (T.Φ u) c) =
        algebraMap (MvPolynomial (Fin (T.t + 1)) w687479) (Polynomial (T.Φ u)) (MvPolynomial.C c) := by
      show _ = ψ (MvPolynomial.C c)
      simp [ψ, Polynomial.algebraMap_apply]
    rw [hC]
    exact isIntegral_algebraMap.mul ha
  refine ⟨Finsupp.onFinset p.support (fun e => (p.coeff e : Ω) * T.s u 0 ^ e) ?_, ?_, ?_⟩
  · intro e he
    rw [Polynomial.mem_support_iff]
    intro h0
    apply he
    simp [h0]
  · rw [Finsupp.onFinset_sum _ (fun _ => rfl), ← hp, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
      Polynomial.sum_def]
    rfl
  · intro e
    simp only [Finsupp.onFinset_apply]
    constructor
    · obtain ⟨N, hN, hNe⟩ := w258903 e
      have w029045 : N.eval₂ ψ.toRingHom (Polynomial.monomial e (p.coeff e)) = 0 := hNe
      refine ⟨N.map φ.toRingHom, hN.map _, ?_⟩
      have key : (p.coeff e : Ω) * T.s u 0 ^ e =
          (Polynomial.aeval (T.s u 0)).toRingHom (Polynomial.monomial e (p.coeff e)) := by
        simp [Polynomial.aeval_monomial]
      rw [key, Polynomial.eval₂_map, ← hcomp, ← Polynomial.hom_eval₂, w029045, map_zero]
    · show (p.coeff e : Ω) * T.s u 0 ^ e / T.s u 0 ^ (e : ℤ) ∈ T.Φ u
      rw [zpow_natCast, mul_div_cancel_right₀ _ (pow_ne_zero _ w308160)]
      exact (p.coeff e).2
theorem w294871 (u : ℕ) : T.s u 0 ≠ 0 := (T.w855353 u).1.ne_zero

theorem w484470 (u : ℕ) {g : Ω} {e : ℤ} (h : T.w830580 u g e) : g ∈ T.w284578 u := by
  have hs : T.s u 0 ^ e ≠ 0 := zpow_ne_zero _ (T.w294871 u)
  have h1 : g / T.s u 0 ^ e ∈ T.w284578 u := T.w243623 u h
  have h2 : T.s u 0 ^ e ∈ T.w284578 u := zpow_mem (T.w250482 u 0) e
  have : g = g / T.s u 0 ^ e * T.s u 0 ^ e := (div_mul_cancel₀ g hs).symm
  rw [this]
  exact mul_mem h1 h2

theorem w441154 (u : ℕ) {g h : Ω} {e f : ℤ} (hg : T.w830580 u g e) (hh : T.w830580 u h f) : T.w830580 u (g * h) (e + f) := by
  unfold w830580 at *
  rw [zpow_add₀ (T.w294871 u), mul_div_mul_comm]
  exact mul_mem hg hh

theorem w249958 (u : ℕ) {g h : Ω} {e : ℤ} (hg : T.w830580 u g e) (hh : T.w830580 u h e) : T.w830580 u (g + h) e := by
  unfold w830580 at *
  rw [add_div]
  exact add_mem hg hh

theorem w129057 (u : ℕ) (a : Fin (T.t + 1)) : T.w830580 u (T.s u a) 1 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun w687479).mp (T.w973594 u a)
  have hP : (∑ i, c i • X i : S.R).IsHomogeneous 1 := by
    apply (mem_homogeneousSubmodule _ _).mp
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X _ _))
  have h := (T.w032591 (u := u) hP).1
  have he : aeval (T.w u) (∑ i, c i • X i : S.R) = T.s u a := by
    rw [← hc, map_sum]
    simp [map_smul, aeval_X]
  rw [he] at h
  exact_mod_cast h

theorem w450313 (u : ℕ) : T.w830580 u 1 0 := by
  unfold w830580
  simp only [zpow_zero, div_one]
  exact one_mem _

theorem w629303 (u : ℕ) (a : Fin (T.t + 1)) (k : ℕ) : T.w830580 u (T.s u a ^ k) (k : ℤ) := by
  induction k with
  | zero => simpa using T.w450313 u
  | succ k ih =>
    rw [pow_succ]
    have := T.w441154 u ih (T.w129057 u a)
    exact_mod_cast this

theorem w654392 (u : ℕ) (α : Fin (T.t + 1) →₀ ℕ) : T.w830580 u (aeval (T.s u) (monomial α (1 : w687479))) (α.degree : ℤ) := by
  induction α using Finsupp.induction with
  | zero => simpa using T.w450313 u
  | single_add a k β ha hk ih =>
    have e1 : (monomial (Finsupp.single a k + β) (1 : w687479) : MvPolynomial (Fin (T.t + 1)) w687479) =
        monomial (Finsupp.single a k) 1 * monomial β 1 := by rw [monomial_mul_monomial, one_mul]
    rw [e1, map_mul, ← X_pow_eq_monomial, map_pow, aeval_X, map_add, Finsupp.degree_single]
    have := T.w441154 u (T.w629303 u a k) ih
    exact_mod_cast this

theorem w719825 (u : ℕ) (D : Finset ℤ) (x : ℤ → Ω) (hx : ∀ d ∈ D, T.w830580 u (x d) d) (hs : ∑ d ∈ D, x d = 0) : ∀ d ∈ D, x d = 0 := by
  set s0 := T.s u 0 with w593243
  have hs0 : s0 ≠ 0 := T.w294871 u
  set m0 : ℤ := -∑ d ∈ D, |d| with hm0
  have hle : ∀ d ∈ D, m0 ≤ d := by
    intro d hd
    have h1 : |d| ≤ ∑ d ∈ D, |d| := Finset.single_le_sum (f := fun d => |d|) (fun i _ => abs_nonneg i) hd
    have h2 := neg_abs_le d
    linarith
  let φ : ℤ → T.Φ u := fun d => if h : d ∈ D then ⟨x d / s0 ^ d, hx d h⟩ else 0
  have hφ : ∀ d ∈ D, ((φ d : T.Φ u) : Ω) = x d / s0 ^ d := by
    intro d hd
    simp [φ, hd]
  let p : Polynomial (T.Φ u) := ∑ d ∈ D, Polynomial.C (φ d) * Polynomial.X ^ (d - m0).toNat
  have hp : Polynomial.aeval s0 p = 0 := by
    have : Polynomial.aeval s0 p = (∑ d ∈ D, x d) * s0 ^ (-m0) := by
      rw [Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      have h0 : (0 : ℤ) ≤ d - m0 := by linarith [hle d hd]
      have : s0 ^ (d - m0).toNat = s0 ^ (d - m0) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg h0]
      rw [this, IntermediateField.algebraMap_apply, hφ d hd, sub_eq_add_neg, zpow_add₀ hs0]
      field_simp
    rw [this, hs, zero_mul]
  have hp0 : p = 0 := by
    by_contra w713276
    exact (T.w855353 u).1 ⟨p, w713276, hp⟩
  intro d hd
  have hc := congrArg (fun q => Polynomial.coeff q (d - m0).toNat) hp0
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single d] at hc
  · simp only [ite_true] at hc
    have h1 := hφ d hd
    rw [hc] at h1
    simp only [ZeroMemClass.coe_zero] at h1
    have := (div_eq_zero_iff.mp h1.symm)
    rcases this with h | h
    · exact h
    · exact absurd h (zpow_ne_zero _ hs0)
  · intro b hb w700477
    rw [if_neg]
    intro heq
    apply w700477
    have h1 : (0 : ℤ) ≤ d - m0 := by linarith [hle d hd]
    have h2 : (0 : ℤ) ≤ b - m0 := by linarith [hle b hb]
    have := congrArg (fun n : ℕ => (n : ℤ)) heq
    simp only [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
    linarith
  · intro h; exact absurd hd h


theorem w098945 (u : ℕ) :
    (Algebra.adjoin w687479 (Set.range (T.w785456 u))).map (T.w284578 u).val = Algebra.adjoin w687479 (Set.range (T.s u)) := by
  rw [AlgHom.map_adjoin, ← Set.range_comp]
  rfl

theorem w757703 (u : ℕ) (x : T.w284578 u) :
    IsIntegral (Algebra.adjoin w687479 (Set.range (T.w785456 u))) x ↔ T.Int u (x : Ω) := by
  have hmem : ∀ r : Algebra.adjoin w687479 (Set.range (T.w785456 u)),
      ((r : T.w284578 u) : Ω) ∈ Algebra.adjoin w687479 (Set.range (T.s u)) := by
    intro r
    rw [← T.w098945 u]
    exact ⟨r, r.2, rfl⟩
  let f : Algebra.adjoin w687479 (Set.range (T.w785456 u)) →+* Algebra.adjoin w687479 (Set.range (T.s u)) :=
    { toFun := fun r => ⟨((r : T.w284578 u) : Ω), hmem r⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : Algebra.adjoin w687479 (Set.range (T.s u)) => (z : Ω)) h
    · intro r
      have hr : (r : Ω) ∈ (Algebra.adjoin w687479 (Set.range (T.w785456 u))).map (T.w284578 u).val := by
        rw [T.w098945 u]
        exact r.2
      obtain ⟨a, ha, h⟩ := hr
      exact ⟨⟨a, ha⟩, Subtype.ext h⟩
  have hcomp : (algebraMap (Algebra.adjoin w687479 (Set.range (T.s u))) Ω).comp f =
      ((T.w284578 u).val : T.w284578 u →+* Ω).comp (algebraMap (Algebra.adjoin w687479 (Set.range (T.w785456 u))) (T.w284578 u)) := by
    ext r
    rfl
  constructor
  · intro h
    exact IsIntegral.map_of_comp_eq f ((T.w284578 u).val : T.w284578 u →+* Ω) hcomp h
  · rintro ⟨p, hp, hx⟩
    let e := RingEquiv.ofBijective f hf
    refine ⟨p.map (e.symm : Algebra.adjoin w687479 (Set.range (T.s u)) →+* Algebra.adjoin w687479 (Set.range (T.w785456 u))),
      hp.map _, ?_⟩
    have w759487 : f.comp (e.symm : Algebra.adjoin w687479 (Set.range (T.s u)) →+* Algebra.adjoin w687479 (Set.range (T.w785456 u))) =
        RingHom.id _ := by
      ext r
      exact congrArg Subtype.val (e.apply_symm_apply r)
    have key : ((T.w284578 u).val : T.w284578 u →+* Ω)
        ((p.map (e.symm : Algebra.adjoin w687479 (Set.range (T.s u)) →+* Algebra.adjoin w687479 (Set.range (T.w785456 u)))).eval₂
          (algebraMap (Algebra.adjoin w687479 (Set.range (T.w785456 u))) (T.w284578 u)) x) = 0 := by
      rw [Polynomial.hom_eval₂, ← hcomp, Polynomial.eval₂_map, RingHom.comp_assoc, w759487, RingHom.comp_id]
      exact hx
    exact ((T.w284578 u).val : T.w284578 u →+* Ω).injective (by rw [key, map_zero])

open Classical in
theorem w948348 (u : ℕ) : ∃ Z : Finset (Ω × ℕ), (∀ p ∈ Z, T.w830580 u p.1 p.2) ∧ ∀ g ∈ T.w284578 u, T.Int u g →
    g ∈ Submodule.span (Algebra.adjoin w687479 (Set.range (T.s u))) ((Z.image Prod.fst : Finset Ω) : Set Ω) := by
  have := T.w044436 u
  obtain ⟨w752523, w019127⟩ := w917979 (k := w687479) (T.w785456 u)
  have hc : ∀ z : T.w284578 u, ∃ c : ℕ →₀ Ω, T.Int u (z : Ω) →
      ((z : Ω) = c.sum (fun _ x => x) ∧ ∀ e, T.Int u (c e) ∧ T.w830580 u (c e) e) := by
    intro z
    by_cases h : T.Int u (z : Ω)
    · obtain ⟨c, hc1, w009678⟩ := T.w769798 z.2 h
      exact ⟨c, fun _ => ⟨hc1, w009678⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hc
  have hint : ∀ z ∈ w752523, T.Int u (z : Ω) := fun z hz =>
    (T.w757703 u z).1 ((w019127 z).2 (Submodule.subset_span hz))
  refine ⟨w752523.biUnion (fun z => (c z).support.image (fun e => (c z e, e))), ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_biUnion, Finset.mem_image] at hp
    obtain ⟨z, hz, e, -, rfl⟩ := hp
    exact ((hc z (hint z hz)).2 e).2
  · have key : ∀ x : T.w284578 u, x ∈ Submodule.span (Algebra.adjoin w687479 (Set.range (T.w785456 u))) (w752523 : Set (T.w284578 u)) →
        (x : Ω) ∈ Submodule.span (Algebra.adjoin w687479 (Set.range (T.s u)))
          (((w752523.biUnion (fun z => (c z).support.image (fun e => (c z e, e)))).image Prod.fst : Finset Ω) : Set Ω) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        rw [(hc x (hint x hx)).1, Finsupp.sum]
        refine Submodule.sum_mem _ (fun e he => Submodule.subset_span ?_)
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨(c x e, e), ⟨x, hx, e, he, rfl⟩, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        have hr : ((r : T.w284578 u) : Ω) ∈ Algebra.adjoin w687479 (Set.range (T.s u)) := by
          rw [← T.w098945 u]
          exact ⟨r, r.2, rfl⟩
        have : ((r • x : T.w284578 u) : Ω) =
            (⟨((r : T.w284578 u) : Ω), hr⟩ : Algebra.adjoin w687479 (Set.range (T.s u))) • ((x : T.w284578 u) : Ω) := rfl
        rw [this]
        exact Submodule.smul_mem _ _ hx
    intro g hg hgi
    exact key ⟨g, hg⟩ ((w019127 _).1 ((T.w757703 u ⟨g, hg⟩).2 hgi))

theorem w374591 (u : ℕ) {g : Ω} {e : ℤ} (hg : T.w830580 u g e) : T.w830580 u (-g) e := by
  unfold w830580 at *
  rw [neg_div]
  exact neg_mem hg

open Classical in
theorem w716111 (u : ℕ) (Z : Finset (Ω × ℕ)) (w512847 : ∀ p ∈ Z, T.w830580 u p.1 p.2) {g : Ω} {e : ℤ} (hg : T.w830580 u g e)
    (h : g ∈ Submodule.span (Algebra.adjoin w687479 (Set.range (T.s u))) ((Z.image Prod.fst : Finset Ω) : Set Ω)) :
    g ∈ Submodule.span w687479 {x | ∃ p ∈ Z, ∃ α : Fin (T.t + 1) →₀ ℕ, (α.degree : ℤ) + p.2 = e ∧
      x = aeval (T.s u) (monomial α (1 : w687479)) * p.1} := by
  let V : ℤ → Submodule w687479 Ω := fun d => Submodule.span w687479 {x | ∃ p ∈ Z, ∃ α : Fin (T.t + 1) →₀ ℕ,
    (α.degree : ℤ) + p.2 = d ∧ x = aeval (T.s u) (monomial α (1 : w687479)) * p.1}
  show g ∈ V e
  have hV : ∀ d, ∀ x ∈ V d, T.w830580 u x d := by
    intro d x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, α, hα, rfl⟩ := hx
      rw [← hα]
      exact T.w441154 u (T.w654392 u α) (w512847 p hp)
    | zero =>
      show (0 : Ω) / _ ∈ T.Φ u
      rw [zero_div]
      exact zero_mem _
    | add x y _ _ hx hy => exact T.w249958 u hx hy
    | smul c x _ hx =>
      unfold w830580 at hx ⊢
      rw [smul_div_assoc]
      exact IntermediateField.smul_mem _ hx
  have hS : ∀ a d, ∀ x ∈ V d, T.s u a * x ∈ V (d + 1) := by
    intro a d x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, α, hα, rfl⟩ := hx
      apply Submodule.subset_span
      refine ⟨p, hp, α + Finsupp.single a 1, ?_, ?_⟩
      · rw [map_add, Finsupp.degree_single]
        push_cast
        omega
      · rw [monomial_add_single, map_mul, map_pow, aeval_X, pow_one]
        ring
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact add_mem hx hy
    | smul c x _ hx =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hx
  let W : Submodule w687479 Ω := ⨆ d, V d
  have w226031 : ∀ a, ∀ x ∈ W, T.s u a * x ∈ W := by
    intro a x hx
    exact Submodule.iSup_induction V (motive := fun x => T.s u a * x ∈ W) hx
      (fun d x hx => Submodule.mem_iSup_of_mem (d + 1) (hS a d x hx)) (by simp)
      (fun x y hx hy => by rw [mul_add]; exact add_mem hx hy)
  have w511750 : ∀ r ∈ Algebra.adjoin w687479 (Set.range (T.s u)), ∀ x ∈ W, r * x ∈ W := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      exact w226031 a
    | algebraMap c =>
      intro x hx
      rw [← Algebra.smul_def]
      exact W.smul_mem c hx
    | add y z _ _ hy hz =>
      intro x hx
      rw [add_mul]
      exact add_mem (hy x hx) (hz x hx)
    | mul y z _ _ hy hz =>
      intro x hx
      rw [mul_assoc]
      exact hy _ (hz x hx)
  have w477261 : ∀ x ∈ Submodule.span (Algebra.adjoin w687479 (Set.range (T.s u)))
      ((Z.image Prod.fst : Finset Ω) : Set Ω), x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      apply Submodule.mem_iSup_of_mem (p.2 : ℤ)
      apply Submodule.subset_span
      exact ⟨p, hp, 0, by simp, by simp⟩
    | zero => exact W.zero_mem
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact w511750 r r.2 x hx
  have w554030 : ∀ x ∈ W, ∃ f : ℤ →₀ Ω, (∀ d, f d ∈ V d) ∧ x = f.sum (fun _ y => y) := by
    intro x hx
    refine Submodule.iSup_induction V (motive := fun x => ∃ f : ℤ →₀ Ω, (∀ d, f d ∈ V d) ∧
      x = f.sum (fun _ y => y)) hx ?_ ?_ ?_
    · intro d x hx
      refine ⟨Finsupp.single d x, fun d' => ?_, by simp [Finsupp.sum_single_index]⟩
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h
        exact hx
      · exact zero_mem _
    · exact ⟨0, fun _ => by simp, by simp⟩
    · rintro x y ⟨f, hf, rfl⟩ ⟨f', hf', rfl⟩
      refine ⟨f + f', fun d => by simpa using add_mem (hf d) (hf' d), ?_⟩
      rw [Finsupp.sum_add_index'] <;> simp
  obtain ⟨f, hf, hfg⟩ := w554030 g (w477261 g h)
  have key := T.w719825 u (insert e f.support) (fun d => f d - if d = e then g else 0) ?_ ?_ e
    (Finset.mem_insert_self _ _)
  · have hfe : f e = g := by simpa [sub_eq_zero] using key
    rw [← hfe]
    exact hf e
  · intro d _
    split_ifs with hd
    · subst hd
      rw [sub_eq_add_neg]
      exact T.w249958 u (hV _ _ (hf _)) (T.w374591 u hg)
    · rw [sub_zero]
      exact hV _ _ (hf d)
  · rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (insert e f.support) e (fun _ => g)]
    simp only [Finset.mem_insert_self, ite_true, sub_eq_zero]
    rw [hfg, Finsupp.sum]
    exact (Finset.sum_subset (Finset.subset_insert _ _)
      (fun d _ hd => Finsupp.notMem_support_iff.mp hd)).symm

theorem w426562 (u : ℕ) (l : List (Fin (T.t + 1))) : ∃ f : Ω →ₗ[w687479] Ω, ∀ g, f g = w107538 (T.D u) l g := by
  refine ⟨{ toFun := fun g => w107538 (T.D u) l g, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro x y
    induction l with
    | nil => simp [w107538]
    | cons i l ih => simp only [w107538, List.foldr_cons] at ih ⊢; rw [ih, map_add]
  · intro c x
    induction l with
    | nil => simp [w107538]
    | cons i l ih => simp only [w107538, List.foldr_cons, RingHom.id_apply] at ih ⊢; rw [ih, Derivation.map_smul]

theorem w477616 (u : ℕ) (l : List (Fin (T.t + 1))) : w107538 (T.D u) l 0 = 0 := by
  obtain ⟨f, hf⟩ := T.w426562 u l
  rw [← hf, map_zero]

theorem w143428 (M : Submodule w687479 Ω) (hM : 1 ≤ M) {a b : ℕ} (h : a ≤ b) : M ^ a ≤ M ^ b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  calc M ^ a = M ^ a * 1 := (mul_one _).symm
    _ ≤ M ^ a * M ^ c := mul_le_mul_right (Left.one_le_pow_of_le hM c) _

theorem w838636 (u : ℕ) (e : ℤ) : ∃ V : Submodule w687479 Ω, FiniteDimensional w687479 V ∧ (e < 0 → V = ⊥) ∧
    ∀ g, T.Int u g → T.w830580 u g e → g ∈ V := by
  classical
  obtain ⟨Z, w512847, w477261⟩ := T.w948348 u
  refine ⟨Submodule.span w687479 {x | ∃ p ∈ Z, ∃ α : Fin (T.t + 1) →₀ ℕ, (α.degree : ℤ) + p.2 = e ∧
      x = aeval (T.s u) (monomial α (1 : w687479)) * p.1}, ?_, ?_, ?_⟩
  · apply FiniteDimensional.span_of_finite
    let F : Finset (Ω × (Fin (T.t + 1) →₀ ℕ)) := Z.biUnion fun p =>
      ((Finset.univ : Finset (Fin (T.t + 1))).finsuppAntidiag (e - p.2).toNat).image fun α => (p.1, α)
    refine (F.finite_toSet.image fun q => aeval (T.s u) (monomial q.2 (1 : w687479)) * q.1).subset ?_
    rintro x ⟨p, hp, α, hα, rfl⟩
    refine ⟨(p.1, α), ?_, rfl⟩
    simp only [F, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
    refine ⟨p, hp, α, ?_, rfl⟩
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    have : α.degree = (e - p.2).toNat := by omega
    rw [← this, Finsupp.degree_eq_sum]
  · intro he
    rw [Submodule.span_eq_bot]
    rintro x ⟨p, -, α, hα, -⟩
    omega
  · intro g hi hh
    exact T.w716111 u Z w512847 hh (w477261 g (T.w484470 u hh) hi)

theorem w373206 (u : ℕ) : ∃ Q : Subalgebra w687479 Ω, FiniteDimensional w687479 (Subalgebra.toSubmodule Q) ∧
    ∀ g, T.Int u g → T.w830580 u g 0 → g ∈ Q := by
  obtain ⟨V, hV, -, w108657⟩ := T.w838636 u 0
  let Q : Subalgebra w687479 Ω := (T.Φ u).toSubalgebra ⊓
    (integralClosure (Algebra.adjoin w687479 (Set.range (T.s u))) Ω).restrictScalars w687479
  have hQ : ∀ g, g ∈ Q ↔ T.Int u g ∧ T.w830580 u g 0 := by
    intro g
    simp only [Q, Algebra.mem_inf, Subalgebra.mem_restrictScalars, mem_integralClosure_iff, w830580, Int,
      zpow_zero, div_one, IntermediateField.mem_toSubalgebra]
    exact and_comm
  refine ⟨Q, ?_, fun g h1 h2 => (hQ g).2 ⟨h1, h2⟩⟩
  exact Submodule.finiteDimensional_of_le (S₂ := V) fun g hg => w108657 g ((hQ g).1 hg).1 ((hQ g).1 hg).2

theorem w913072 (u n : ℕ) (Q : Subalgebra w687479 Ω) (hQ : ∀ g, T.Int u g → T.w830580 u g 0 → g ∈ Q)
    (W : Submodule w687479 Ω) (hW : ∀ (l : List (Fin (T.t + 1))) (g : Ω) (e : ℤ), T.Int u g → T.w830580 u g e →
      0 ≤ e → l.length ≤ n → e ≤ 2 * n → w107538 (T.D u) l g ∈ W)
    (L : List (List (Fin (T.t + 1)) × Ω × ℤ)) (hL : ∀ p ∈ L, T.Int u p.2.1 ∧ T.w830580 u p.2.1 p.2.2)
    (h0 : ∀ p ∈ L, w107538 (T.D u) p.1 p.2.1 ≠ 0) (hb : ∀ p ∈ L, p.1.length ≤ n ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 2 * n) :
    (L.map fun p => w107538 (T.D u) p.1 p.2.1).prod ∈
      Subalgebra.toSubmodule Q * (1 ⊔ W) ^ (L.map fun p => p.1.length + p.2.2.toNat).sum := by
  induction L with
  | nil => simpa using Submodule.mul_mem_mul (Subalgebra.one_mem Q) (Submodule.one_le.mp le_sup_left)
  | cons p L ih =>
    have ih' := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) (fun q hq => h0 q (List.mem_cons_of_mem _ hq))
      (fun q hq => hb q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    set k := (L.map fun p => p.1.length + p.2.2.toNat).sum
    have hp := hL p List.mem_cons_self
    have hp0 := h0 p List.mem_cons_self
    have hpb := hb p List.mem_cons_self
    by_cases hc : p.1.length = 0 ∧ p.2.2 = 0
    · have hl : p.1 = [] := List.length_eq_zero_iff.mp hc.1
      have hmem : w107538 (T.D u) p.1 p.2.1 ∈ Q := by
        rw [hl]
        exact hQ _ hp.1 (hc.2 ▸ hp.2)
      have : p.1.length + p.2.2.toNat + k = k := by rw [hc.1, hc.2]; simp
      rw [this]
      have h2 := Submodule.mul_mem_mul (show w107538 (T.D u) p.1 p.2.1 ∈ Subalgebra.toSubmodule Q from hmem) ih'
      rw [← mul_assoc] at h2
      have w038899 : Subalgebra.toSubmodule Q * Subalgebra.toSubmodule Q ≤ Subalgebra.toSubmodule Q := by
        simpa using Subalgebra.mul_toSubmodule_le Q Q
      exact mul_le_mul_left w038899 _ h2
    · have hmem : w107538 (T.D u) p.1 p.2.1 ∈ 1 ⊔ W :=
        Submodule.mem_sup_right (hW _ _ _ hp.1 hp.2 hpb.2.1 hpb.1 hpb.2.2)
      have h2 := Submodule.mul_mem_mul hmem ih'
      rw [mul_left_comm, ← pow_succ'] at h2
      have hk : k + 1 ≤ p.1.length + p.2.2.toNat + k := by omega
      exact mul_le_mul_right (w143428 _ le_sup_left hk) _ h2

theorem w672226 (L : List (List (Fin (T.t + 1)) × Ω × ℤ)) (h : ∀ p ∈ L, 0 ≤ p.2.2) :
    (((L.map fun p => p.1.length + p.2.2.toNat).sum : ℕ) : ℤ) =
      (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum + 2 * (((L.map fun p => p.1.length).sum : ℕ) : ℤ) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have h1 := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have h2 := h p List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [h1, Int.toNat_of_nonneg h2]
    ring

theorem w794679 (L : List (List (Fin (T.t + 1)) × Ω × ℤ)) (h : ∀ p ∈ L, 0 ≤ p.2.2) :
    ∀ p ∈ L, p.2.2 ≤ (L.map fun p => p.2.2).sum ∧ p.1.length ≤ (L.map fun p => p.1.length).sum := by
  induction L with
  | nil => simp
  | cons q L ih =>
    intro p hp
    have h1 := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hs : 0 ≤ (L.map fun p => p.2.2).sum :=
      List.sum_nonneg (by simpa using fun c a b hc => h (a, b, c) (List.mem_cons_of_mem _ hc))
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨by linarith, by omega⟩
    · have := h1 p hp
      have := h q List.mem_cons_self
      exact ⟨by linarith, by omega⟩

theorem w683710 (L : List (List (Fin (T.t + 1)) × Ω × ℤ)) :
    (L.map fun p => p.2.2).sum = (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum + (((L.map fun p => p.1.length).sum : ℕ) : ℤ) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [ih]
    ring

theorem w395538 (u n : ℕ) : FiniteDimensional w687479 (T.A u n) := by
  classical
  choose F hF using fun l => T.w426562 u l
  obtain ⟨Q, hQf, hQ⟩ := T.w373206 u
  choose V w072954 w520115 w108657 using fun e : ℤ => T.w838636 u e
  let w046264 : Finset (List (Fin (T.t + 1))) := (Finset.range (n + 1)).biUnion fun k =>
    (Finset.univ : Finset (Fin k → Fin (T.t + 1))).image List.ofFn
  let W : Submodule w687479 Ω := (Finset.Icc (0 : ℤ) (2 * n) ×ˢ w046264).sup fun q => (V q.1).map (F q.2)
  have w315228 : W.FG := by
    apply Submodule.fg_finset_sup
    intro q _
    exact (Module.Finite.iff_fg.mp (w072954 q.1)).map _
  have hW : ∀ (l : List (Fin (T.t + 1))) (g : Ω) (e : ℤ), T.Int u g → T.w830580 u g e →
      0 ≤ e → l.length ≤ n → e ≤ 2 * n → w107538 (T.D u) l g ∈ W := by
    intro l g e hi hh he hl w441559
    have hq : (e, l) ∈ Finset.Icc (0 : ℤ) (2 * n) ×ˢ w046264 := by
      rw [Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨he, w441559⟩, Finset.mem_biUnion.mpr ⟨l.length, Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨l.get, Finset.mem_univ _, List.ofFn_get l⟩⟩⟩
    refine Finset.le_sup (f := fun q => (V q.1).map (F q.2)) hq ?_
    rw [← hF]
    exact Submodule.mem_map_of_mem (w108657 e g hi hh)
  let M : Submodule w687479 Ω := Subalgebra.toSubmodule Q * (1 ⊔ W) ^ (3 * n)
  have hM : M.FG := (Module.Finite.iff_fg.mp hQf).mul
    (((show (1 : Submodule w687479 Ω).FG from ⟨{1}, by rw [Submodule.one_eq_span]; simp⟩).sup w315228).pow _)
  have : FiniteDimensional w687479 M := Module.Finite.iff_fg.mpr hM
  refine Submodule.finiteDimensional_of_le (S₂ := M) ?_
  rw [A, Submodule.span_le]
  rintro x ⟨L, hL, hlen, hsum, rfl⟩
  by_cases hz : ∃ p ∈ L, w107538 (T.D u) p.1 p.2.1 = 0
  · obtain ⟨p, hp, h0⟩ := hz
    rw [SetLike.mem_coe, List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, h0⟩)]
    exact zero_mem _
  simp only [not_exists, not_and] at hz
  have hpos : ∀ p ∈ L, 0 ≤ p.2.2 := by
    intro p hp
    by_contra hneg
    have hm := w108657 _ _ (hL p hp).1 (hL p hp).2
    rw [w520115 p.2.2 (by omega), Submodule.mem_bot] at hm
    apply hz p hp
    rw [hm]
    exact T.w477616 u _
  have hS := T.w672226 L hpos
  have hE := T.w794679 L hpos
  have w695223 := T.w683710 L
  have hlen' : (((L.map fun p => p.1.length).sum : ℕ) : ℤ) ≤ n := by exact_mod_cast hlen
  have hmem := T.w913072 u n Q hQ W hW L hL hz (fun p hp => by
    have w655835 := hE p hp
    have hpp := hpos p hp
    refine ⟨le_trans w655835.2 hlen, hpp, ?_⟩
    linarith [w655835.1])
  refine mul_le_mul_right (w143428 _ le_sup_left ?_) _ hmem
  have : (((L.map fun p => p.1.length + p.2.2.toNat).sum : ℕ) : ℤ) ≤ 3 * n := by
    rw [hS, hsum]
    linarith
  omega
theorem w999050 (u : ℕ) : T.s u 0 ≠ 0 := by
  intro h
  have h1 := T.dual u 0 0
  rw [h, map_zero] at h1
  simp at h1

theorem w696700 (u : ℕ) (m : ℤ) : ∃ p : Submodule w687479 Ω, ∀ g, g ∈ p ↔ T.w830580 u g m :=
  ⟨(T.Φ u).toSubalgebra.toSubmodule.comap (LinearMap.mulRight w687479 (T.s u 0 ^ m)⁻¹), fun g => by
    simp [w436027.w830580, div_eq_mul_inv]⟩

theorem w806361 (u : ℕ) (l : List (Fin (T.t + 1))) (g : Ω) (e : ℤ) (h : T.w830580 u g e) :
    T.w830580 u (w107538 (T.D u) l g) (e - l.length) := by
  induction l with
  | nil => simpa [w107538] using h
  | cons a l ih =>
    show T.w830580 u (T.D u a (w107538 (T.D u) l g)) (e - ((a :: l).length : ℤ))
    have h2 := T.w276829 ih a
    rw [List.length_cons, Nat.cast_succ, ← sub_sub]
    exact h2

theorem w257269 (u : ℕ) (a b : Ω) (e f : ℤ) (ha : T.w830580 u a e) (hb : T.w830580 u b f) :
    T.w830580 u (a * b) (e + f) := by
  unfold w436027.w830580 at *
  rw [zpow_add₀ (T.w999050 u), ← div_mul_div_comm]
  exact mul_mem ha hb

theorem w991912 (u : ℕ) (L : List (List (Fin (T.t + 1)) × Ω × ℤ))
    (hL : ∀ p ∈ L, T.w830580 u p.2.1 p.2.2) :
    T.w830580 u (L.map fun p => w107538 (T.D u) p.1 p.2.1).prod (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum := by
  induction L with
  | nil => simp [w436027.w830580, one_mem]
  | cons p L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact T.w257269 u _ _ _ _ (T.w806361 u p.1 p.2.1 p.2.2 (hL p (by simp)))
      (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))

theorem w140705 (u n m : ℕ) : T.A u n * T.A u m ≤ T.A u (n + m) := by
  unfold w436027.A
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨a, ⟨L, hL, hl, hs, rfl⟩, b, ⟨M, hM, hm, hs', rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨L ++ M, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    exacts [hL p hp, hM p hp]
  · simp only [List.map_append, List.sum_append]
    omega
  · simp only [List.map_append, List.sum_append]
    omega
  · simp [List.map_append, List.prod_append]
theorem w560739 {g : Ω} (h : g ∈ T.A u n) : T.w830580 u g n := by
  obtain ⟨p, hp⟩ := T.w696700 u n
  rw [← hp]
  unfold w436027.A at h
  refine Submodule.span_le.mpr ?_ h
  rintro x ⟨L, hL, -, hsum, rfl⟩
  rw [SetLike.mem_coe, hp, ← hsum]
  exact T.w991912 u L fun q hq => (hL q hq).2
theorem w799990 {g : Ω} (h : T.Int u g) (h' : T.w830580 u g n) : g ∈ T.A u n := by
  unfold w436027.A
  refine Submodule.subset_span ⟨[(([] : List (Fin (T.t + 1))), g, (n : ℤ))], ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨h, h'⟩
  · simp
  · simp
  · simp [w107538]
theorem w619194 (F : Finset ℕ) (d : ℕ → Ω) (hd : ∀ e ∈ F, T.w830580 u (d e) e)
    (hs : ∑ e ∈ F, d e = 0) : ∀ e ∈ F, d e = 0 := by
  classical
  intro e he
  have h0 : T.s u 0 ≠ 0 := by
    intro h0
    apply (T.w855353 u).1
    rw [h0]
    exact isAlgebraic_zero
  let φ : ℕ → T.Φ u := fun e => if h : e ∈ F then ⟨d e / T.s u 0 ^ (e : ℤ), hd e h⟩ else 0
  let p : Polynomial (T.Φ u) := ∑ e ∈ F, Polynomial.monomial e (φ e)
  have hp : Polynomial.aeval (T.s u 0) p = 0 := by
    simp only [p, map_sum, Polynomial.aeval_monomial]
    rw [← hs]
    apply Finset.sum_congr rfl
    intro b hb
    simp only [φ, hb, ↓reduceDIte, zpow_natCast]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h0)
  have hp0 : p = 0 := by
    by_contra w713276
    exact (T.w855353 u).1 ⟨p, w713276, hp⟩
  have hc : p.coeff e = φ e := by
    simp [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, he]
  have h2 : ((φ e : T.Φ u) : Ω) = 0 := by
    rw [← hc, hp0, Polynomial.coeff_zero]
    rfl
  simp only [φ, he, ↓reduceDIte] at h2
  calc d e = d e / T.s u 0 ^ (e : ℤ) * T.s u 0 ^ (e : ℤ) := (div_mul_cancel₀ _ (zpow_ne_zero _ h0)).symm
    _ = 0 := by rw [h2, zero_mul]

theorem w433097 {g : Ω} (h : g ∈ T.Φ u) : ∃ (n : ℕ) (a b : Ω), T.Int u a ∧ T.w830580 u a n ∧ T.Int u b ∧ T.w830580 u b n ∧
    b ≠ 0 ∧ g = a / b := by
  classical
  have hB := T.v469795 u
  have := hB.isAlgebraic
  obtain ⟨y, hy0, hyi⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin w687479 (Set.range (T.s u))) g).exists_integral_multiple
  have w091781 : (y : Ω) ∈ T.w284578 u := by
    have hle : Algebra.adjoin w687479 (Set.range (T.s u)) ≤ (T.w284578 u).toSubalgebra := by
      apply Algebra.adjoin_le
      rintro _ ⟨a, rfl⟩
      exact T.w250482 u a
    exact hle y.2
  have w047689 : g ∈ T.w284578 u := T.w243623 u h
  have hyI : T.Int u (y : Ω) := isIntegral_algebraMap (x := y)
  have w835185 : T.Int u ((y : Ω) * g) := by
    have := hyi
    rwa [Subalgebra.smul_def] at this
  obtain ⟨c1, hc1, w780043⟩ := T.w769798 w091781 hyI
  obtain ⟨c2, w009678, w730691⟩ := T.w769798 (mul_mem w091781 w047689) w835185
  let F := c1.support ∪ c2.support
  have e1 : (y : Ω) = ∑ e ∈ F, c1 e := by
    rw [hc1, Finsupp.sum_of_support_subset c1 Finset.subset_union_left _ (fun _ _ => rfl)]
  have e2 : (y : Ω) * g = ∑ e ∈ F, c2 e := by
    rw [w009678, Finsupp.sum_of_support_subset c2 Finset.subset_union_right _ (fun _ _ => rfl)]
  have hsum : ∑ e ∈ F, (c2 e - c1 e * g) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← e1, ← e2, sub_self]
  have hz := T.w619194 F (fun e => c2 e - c1 e * g) (fun e _ => by
    show (c2 e - c1 e * g) / T.s u 0 ^ (e : ℤ) ∈ T.Φ u
    rw [sub_div, mul_div_right_comm]
    exact sub_mem (w730691 e).2 (mul_mem (w780043 e).2 h)) hsum
  have hy' : (y : Ω) ≠ 0 := fun h' => hy0 (Subtype.ext h')
  have w720581 : c1 ≠ 0 := by
    rintro rfl
    apply hy'
    rw [hc1]
    simp
  obtain ⟨e, he⟩ := Finsupp.ne_iff.mp w720581
  have w681963 : c1 e ≠ 0 := by simpa using he
  have heF : e ∈ F := Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr w681963)
  have hce : c2 e = c1 e * g := sub_eq_zero.mp (hz e heF)
  refine ⟨e, c2 e, c1 e, (w730691 e).1, (w730691 e).2, (w780043 e).1, (w780043 e).2, w681963, ?_⟩
  rw [hce, mul_div_cancel_left₀ _ w681963]
theorem w746554 (X : Set Ω) (D : Derivation w687479 Ω Ω) (hD : ∀ x ∈ X, D x = 0) :
    ∀ x ∈ adjoin w687479 X, D x = 0 := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap x => exact D.map_algebraMap x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem w703226 (X : Set Ω) (F : IntermediateField w687479 Ω) (w983376 : X ⊆ F) (D : Derivation w687479 Ω Ω)
    (hD : ∀ x ∈ X, D x ∈ F) : ∀ x ∈ adjoin w687479 X, D x ∈ F := by
  have hle : adjoin w687479 X ≤ F := adjoin_le_iff.mpr w983376
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap x => rw [D.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx ih =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem (hle hx)) 2)) ih
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (hle hx) ihy) (mul_mem (hle hy) ihx)

theorem w178435 (K F : IntermediateField w687479 Ω) (D : Derivation w687479 Ω Ω)
    (hK : ∀ x ∈ K, D x ∈ F) (x : Ω) (hx : x ∈ F) (p : Polynomial K) :
    D (Polynomial.aeval x p) - Polynomial.aeval x (Polynomial.derivative p) * D x ∈ F := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := add_mem hp hq
    simp only [map_add, Polynomial.derivative_add]
    convert h using 1
    ring
  | monomial n a =>
    have ha : D (algebraMap K Ω a) ∈ F := hK _ (by simp)
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    convert mul_mem (pow_mem hx n) ha using 1
    ring

theorem w912117 (K : IntermediateField w687479 Ω) (D : Derivation w687479 Ω Ω)
    (hK : ∀ x ∈ K, D x = 0) (x : Ω) (p : Polynomial K) :
    D (Polynomial.aeval x p) = Polynomial.aeval x (Polynomial.derivative p) * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.derivative_add, hp, hq]
    ring
  | monomial n a =>
    have ha : D (algebraMap K Ω a) = 0 := hK _ (by simp)
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, ha]
    ring

theorem w084211 (K F : IntermediateField w687479 Ω) (w345919 : K ≤ F) (x : Ω) (hx : x ∈ F)
    (p : Polynomial K) : Polynomial.aeval x p ∈ F := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (w345919 (by simp)) (pow_mem hx n)

theorem w848966 (K : IntermediateField w687479 Ω) (hA : Algebra.IsAlgebraic K Ω) (x : Ω) :
    Polynomial.aeval x (Polynomial.derivative (minpoly K x)) ≠ 0 := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap w687479 Ω).injective
  have : CharZero K := RingHom.charZero (algebraMap K Ω)
  have := hA
  have : Algebra.IsSeparable K Ω := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact (Algebra.IsSeparable.isSeparable K x).aeval_derivative_ne_zero (minpoly.aeval K x)

theorem w119001 (K : IntermediateField w687479 Ω) (hA : Algebra.IsAlgebraic K Ω) (D : Derivation w687479 Ω Ω)
    (hK : ∀ x ∈ K, D x = 0) (x : Ω) : D x = 0 := by
  have h := w912117 K D hK x (minpoly K x)
  rw [minpoly.aeval, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (w848966 K hA x)

theorem w224289 (K F : IntermediateField w687479 Ω) (w345919 : K ≤ F) (hA : Algebra.IsAlgebraic K Ω)
    (D : Derivation w687479 Ω Ω) (hK : ∀ x ∈ K, D x ∈ F) : ∀ x ∈ F, D x ∈ F := by
  intro x hx
  have h := w178435 K F D hK x hx (minpoly K x)
  rw [minpoly.aeval, map_zero, zero_sub, neg_mem_iff] at h
  have hq := w084211 K F w345919 x hx (Polynomial.derivative (minpoly K x))
  have w713276 := w848966 K hA x
  have e : D x = (Polynomial.aeval x (Polynomial.derivative (minpoly K x)))⁻¹ *
      (Polynomial.aeval x (Polynomial.derivative (minpoly K x)) * D x) := by
    rw [← mul_assoc, inv_mul_cancel₀ w713276, one_mul]
  rw [e]
  exact mul_mem (inv_mem hq) h

theorem w017775 (ι : Type) (s : Finset ι) (f : ι → Derivation w687479 Ω Ω) (y : Ω) :
    (∑ c ∈ s, f c) y = ∑ c ∈ s, f c y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem w210330 (u v : ℕ) (a : Fin (T.t + 1)) (x : Ω) :
    T.D u a x = ∑ c, T.D u a (T.s v c) * T.D v c x := by
  let E : Derivation w687479 Ω Ω := T.D u a - ∑ c, (T.D u a (T.s v c)) • T.D v c
  have hE : ∀ y, E y = T.D u a y - ∑ c, T.D u a (T.s v c) * T.D v c y := by
    intro y
    simp only [E, Derivation.sub_apply, w017775, Derivation.smul_apply, smul_eq_mul]
  have h0 : ∀ y ∈ Set.range (T.s v), E y = 0 := by
    rintro _ ⟨c', rfl⟩
    rw [hE]
    simp [T.dual]
  have h1 := w746554 (Set.range (T.s v)) E h0
  have h2 := w119001 _ (T.v469795 v).isAlgebraic_field E h1 x
  rw [hE, sub_eq_zero] at h2
  exact h2

theorem w720335 (v : ℕ) (c : Fin (T.t + 1)) (x : Ω) (hx : x ∈ T.w284578 v) : T.D v c x ∈ T.w284578 v := by
  have hsub : Set.range (T.s v) ⊆ (T.w284578 v : Set Ω) := by
    rintro _ ⟨c', rfl⟩
    exact T.w250482 v c'
  have w345919 : adjoin w687479 (Set.range (T.s v)) ≤ T.w284578 v := adjoin_le_iff.mpr hsub
  refine w224289 _ _ w345919 (T.v469795 v).isAlgebraic_field (T.D v c) ?_ x hx
  refine w703226 _ _ hsub (T.D v c) ?_
  rintro _ ⟨c', rfl⟩
  rw [T.dual]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem w783240 (v : ℕ) (m m' : ℤ) (k k' : ℕ) (x : Ω) (hm : m = m') (hk : k = k')
    (hx : x ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod}) : x ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k' ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m' ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
  subst hm; subst hk; exact hx

theorem w176326 (v : ℕ) (m : ℤ) (k k' : ℕ) (h : k ≤ k') : Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} ≤ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k' ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
  apply Submodule.span_mono
  rintro x ⟨L, h1, h2, h3, h4⟩
  exact ⟨L, h1, h2.trans h, h3, h4⟩

theorem w809393 (v : ℕ) (L1 L2 : List (List (Fin (T.t + 1)) × Ω × ℤ))
    (hL : ∀ p ∈ L1, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) (hL' : ∀ p ∈ L2, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) :
    (L1.map fun p => w107538 (T.D v) p.1 p.2.1).prod * (L2.map fun p => w107538 (T.D v) p.1 p.2.1).prod ∈
      Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ ((L1.map fun p => p.1.length).sum + (L2.map fun p => p.1.length).sum) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((L1.map fun p => p.2.2 - (p.1.length : ℤ)).sum + (L2.map fun p => p.2.2 - (p.1.length : ℤ)).sum) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
  apply Submodule.subset_span
  refine ⟨L1 ++ L2, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hL p h
    · exact hL' p h
  · simp only [List.map_append, List.sum_append, le_refl]
  · simp only [List.map_append, List.sum_append]
  · simp only [List.map_append, List.prod_append]

theorem w472624 (v : ℕ) (m m' : ℤ) (k k' : ℕ) (x y : Ω) (hx : x ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod})
    (hy : y ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k' ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m' ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod}) : x * y ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (k + k') ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (m + m') ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    induction hy using Submodule.span_induction with
    | mem y hy' =>
      obtain ⟨L, h1, h2, h3, rfl⟩ := hx'
      obtain ⟨L', w860464, h2', w977972, rfl⟩ := hy'
      have h4 := w809393 T v L L' h1 w860464
      have h5 := w783240 T v _ (m + m') _ _ _ (by rw [h3, w977972]) rfl h4
      exact w176326 T v (m + m') _ (k + k') (Nat.add_le_add h2 h2') h5
    | zero => simp
    | add y z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul r y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
  | zero => simp
  | add x z _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul r x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h

theorem w744705 (v : ℕ) : (1 : Ω) ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 0 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = 0 ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
  apply Submodule.subset_span
  exact ⟨[], by simp, by simp, by simp, by simp⟩

theorem w233141 (v : ℕ) (l : List (Fin (T.t + 1))) (f : Ω) (e : ℤ) (hI : T.Int v f) (hH : T.w830580 v f e) :
    w107538 (T.D v) l f ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ l.length ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (e - (l.length : ℤ)) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
  apply Submodule.subset_span
  refine ⟨[(l, f, e)], ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨hI, hH⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, le_refl]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem w433282 (v : ℕ) (c : Fin (T.t + 1)) (L1 : List (List (Fin (T.t + 1)) × Ω × ℤ))
    (hL : ∀ p ∈ L1, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) :
    T.D v c (L1.map fun p => w107538 (T.D v) p.1 p.2.1).prod ∈
      Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ ((L1.map fun p => p.1.length).sum + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((L1.map fun p => p.2.2 - (p.1.length : ℤ)).sum - 1) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
  induction L1 with
  | nil => simp
  | cons p L1 ih =>
    have hp := hL p (by simp)
    have ih' := ih (fun q hq => hL q (by simp [hq]))
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Derivation.leibniz]
    apply add_mem
    · have h1 := w233141 T v p.1 p.2.1 p.2.2 hp.1 hp.2
      have := w472624 T v (p.2.2 - (p.1.length : ℤ)) ((L1.map fun p => p.2.2 - (p.1.length : ℤ)).sum - 1)
        p.1.length ((L1.map fun p => p.1.length).sum + 1) _ _ h1 ih'
      rw [smul_eq_mul]
      refine w783240 T v _ _ _ _ _ ?_ ?_ this
      · ring
      · omega
    · have hg : T.D v c (w107538 (T.D v) p.1 p.2.1) * (L1.map fun p => w107538 (T.D v) p.1 p.2.1).prod ∈
          Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ ((((c :: p.1, p.2.1, p.2.2) :: L1).map fun p => p.1.length).sum) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((((c :: p.1, p.2.1, p.2.2) :: L1).map fun p => p.2.2 - (p.1.length : ℤ)).sum) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
        apply Submodule.subset_span
        refine ⟨(c :: p.1, p.2.1, p.2.2) :: L1, ?_, le_rfl, rfl, rfl⟩
        intro q hq
        rcases List.mem_cons.mp hq with h | h
        · subst h; exact hp
        · exact hL q (by simp [h])
      rw [smul_eq_mul, mul_comm]
      refine w783240 T v _ _ _ _ _ ?_ ?_ hg
      · simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast; ring
      · simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem w994987 (v : ℕ) (c : Fin (T.t + 1)) (m : ℤ) (k : ℕ) (x : Ω) (hx : x ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod}) :
    T.D v c x ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (k + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (m - 1) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨L, h1, h2, h3, rfl⟩ := hx'
    have := w433282 T v c L h1
    exact w176326 T v (m - 1) _ _ (by omega) (w783240 T v _ (m - 1) _ _ _ (by rw [h3]) rfl this)
  | zero => simp
  | add x z _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul r x _ h => rw [Derivation.map_smul]; exact Submodule.smul_mem _ r h

theorem w581753 (v : ℕ) (m : ℤ) (k : ℕ) (x : Ω) (n : ℕ) (hx : x ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod}) :
    x ^ n ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (n * k) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (n * m) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact w783240 T v 0 _ 0 _ 1 (by simp) (by simp) (w744705 T v)
  | succ n ih =>
    rw [pow_succ]
    refine w783240 T v _ _ _ _ _ ?_ ?_ (w472624 T v (n * m) m (n * k) k _ _ ih hx)
    · push_cast; ring
    · ring

theorem w888963 (v : ℕ) (ι : Type) (s : Finset ι) (f : ι → Ω) (δ : ι → ℤ) (len : ι → ℕ)
    (h : ∀ i ∈ s, f i ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (len i) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (δ i) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod}) :
    (∏ i ∈ s, f i) ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (∑ i ∈ s, len i) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (∑ i ∈ s, δ i) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact w783240 T v 0 _ 0 _ 1 (by simp) (by simp) (w744705 T v)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact w472624 T v (δ i) (∑ i ∈ s, δ i) (len i) (∑ i ∈ s, len i) _ _ (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem w319626 (v : ℕ) (N : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω) (δ : ℤ)
    (h : ∀ c a, N c a ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 1 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = δ ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod}) : N.det ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (T.t + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t + 1 : ℕ) * δ) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ (fun σ _ => ?_)
  have hp := w888963 T v (Fin (T.t + 1)) Finset.univ (fun i => N (σ i) i) (fun _ => δ) (fun _ => 1)
    (fun i _ => h (σ i) i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, nsmul_eq_mul] at hp
  rw [Units.smul_def]
  exact zsmul_mem hp _

theorem w777264 (v : ℕ) (N : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω) (δ : ℤ)
    (h : ∀ c a, N c a ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 1 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = δ ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod}) (a c : Fin (T.t + 1)) :
    N.adjugate a c ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ T.t ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t : ℕ) * δ) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine Submodule.sum_mem _ (fun σ _ => ?_)
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  set i0 := σ.symm c with w802658
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  have h1 : (N.updateRow c (Pi.single a 1)) (σ i0) i0 ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 0 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = 0 ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
    have hs : σ i0 = c := by simp [w802658]
    rw [hs, Matrix.updateRow_self]
    by_cases ha : i0 = a
    · subst ha; simpa using w744705 T v
    · rw [Pi.single_eq_of_ne ha]; exact zero_mem _
  have hp := w888963 T v (Fin (T.t + 1)) (Finset.univ.erase i0)
    (fun i => (N.updateRow c (Pi.single a 1)) (σ i) i) (fun _ => δ) (fun _ => 1) (fun i hi => by
      have w713276 : σ i ≠ c := by
        intro hc; apply (Finset.mem_erase.1 hi).1; rw [w802658, ← hc]; simp
      simp only [Matrix.updateRow_ne w713276]; exact h (σ i) i)
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_cancel, smul_eq_mul, mul_one, nsmul_eq_mul] at hp
  have := w472624 T v 0 _ 0 _ _ _ h1 hp
  simpa using this

theorem w610123 (v : ℕ) (m m' : ℤ) (k k' : ℕ) (x : Ω) (hx : x ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod}) (hm : m = m')
    (hk : k = k') : x ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k' ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m' ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
  subst hm hk; exact hx

theorem w134837 (u v : ℕ) (w271445 : Ω) (A : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω) (δ : ℤ)
    (hrel : ∀ a x, w271445 * T.D u a x = ∑ c, A a c * T.D v c x)
    (hj0 : w271445 ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (T.t + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t + 1 : ℕ) * δ) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod})
    (hA : ∀ a c, A a c ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ T.t ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t : ℕ) * δ) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod}) (a : Fin (T.t + 1)) (k : ℕ) (y : Ω) (m : ℤ) (l : ℕ)
    (hy : w271445 ^ (2 * k) * y ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ l ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod}) :
    w271445 ^ (2 * k + 2) * T.D u a y ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (l + (2 * T.t + 2)) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (m + (((2 * T.t + 1 : ℕ) : ℤ) * δ - 1)) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
  have key : w271445 ^ (2 * k + 2) * T.D u a y = w271445 * (w271445 * T.D u a (w271445 ^ (2 * k) * y)) -
      ((2 * k : ℕ) : Ω) * ((w271445 ^ (2 * k) * y) * (w271445 * T.D u a w271445)) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    rcases k with _ | k
    · simp; ring
    · simp only [smul_eq_mul, nsmul_eq_mul]
      have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [this]; push_cast; ring
  rw [key, hrel a, hrel a]
  apply sub_mem
  · refine T.w610123 v (((T.t + 1 : ℕ) * δ) + ((T.t : ℕ) * δ + (m - 1))) _ ((T.t + 1) + (T.t + (l + 1))) _ _ ?_ ?_ ?_
    · apply T.w472624 v _ _ _ _ _ _ hj0
      apply Submodule.sum_mem
      intro c _
      exact T.w472624 v _ _ _ _ _ _ (hA a c) (T.w994987 v c _ _ _ hy)
    · push_cast; ring
    · ring
  · have h1 : w271445 ^ (2 * k) * y * ∑ c, A a c * T.D v c w271445 ∈
        Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (l + (T.t + (T.t + 1 + 1))) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (m + ((T.t : ℕ) * δ + ((T.t + 1 : ℕ) * δ - 1))) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
      apply T.w472624 v _ _ _ _ _ _ hy
      apply Submodule.sum_mem
      intro c _
      exact T.w472624 v _ _ _ _ _ _ (hA a c) (T.w994987 v c _ _ _ hj0)
    have h2 := nsmul_mem h1 (2 * k)
    rw [nsmul_eq_mul] at h2
    refine T.w610123 v _ _ _ _ _ h2 ?_ ?_
    · push_cast; ring
    · ring

theorem w965149 (u v : ℕ) (w271445 : Ω) (A : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω) (δ : ℤ)
    (hrel : ∀ a x, w271445 * T.D u a x = ∑ c, A a c * T.D v c x)
    (hj0 : w271445 ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (T.t + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t + 1 : ℕ) * δ) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod})
    (hA : ∀ a c, A a c ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ T.t ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t : ℕ) * δ) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod}) (f : Ω) (e : ℤ) (hI : T.Int v f) (hH : T.w830580 v f e) (l : List (Fin (T.t + 1))) :
    w271445 ^ (2 * l.length) * w107538 (T.D u) l f ∈
      Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (l.length * (2 * T.t + 2)) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (e + (l.length : ℤ) * (((2 * T.t + 1 : ℕ) : ℤ) * δ - 1)) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
  induction l with
  | nil =>
    have h := T.w233141 v [] f e hI hH
    have e1 : w271445 ^ (2 * ([] : List (Fin (T.t + 1))).length) * w107538 (T.D u) [] f = w107538 (T.D v) [] f := by
      simp [w107538]
    rw [e1]
    refine T.w610123 v _ _ _ _ _ h ?_ ?_
    · simp
    · simp
  | cons a l ih =>
    have h := T.w134837 u v w271445 A δ hrel hj0 hA a l.length _ _ _ ih
    have e1 : w271445 ^ (2 * (a :: l).length) * w107538 (T.D u) (a :: l) f =
        w271445 ^ (2 * l.length + 2) * T.D u a (w107538 (T.D u) l f) := by
      rw [List.length_cons, show 2 * (l.length + 1) = 2 * l.length + 2 by ring]; rfl
    rw [e1]
    refine T.w610123 v _ _ _ _ _ h ?_ ?_
    · rw [List.length_cons]; push_cast; ring
    · rw [List.length_cons]; ring

theorem w299114 (u v : ℕ) (w271445 : Ω) (A : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω) (δ : ℤ)
    (hrel : ∀ a x, w271445 * T.D u a x = ∑ c, A a c * T.D v c x)
    (hj0 : w271445 ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (T.t + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t + 1 : ℕ) * δ) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod})
    (hA : ∀ a c, A a c ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ T.t ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t : ℕ) * δ) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod}) (Dg : ℤ) (hI : ∀ f, T.Int u f → T.Int v f)
    (hH : ∀ f e, T.w830580 u f e → T.w830580 v f (Dg * e)) (w046264 : List (List (Fin (T.t + 1)) × Ω × ℤ))
    (hL : ∀ p ∈ w046264, T.Int u p.2.1 ∧ T.w830580 u p.2.1 p.2.2) :
    w271445 ^ (2 * (w046264.map fun p => p.1.length).sum) * (w046264.map fun p => w107538 (T.D u) p.1 p.2.1).prod ∈
      Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ ((w046264.map fun p => p.1.length).sum * (2 * T.t + 2)) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (Dg * (w046264.map fun p => p.2.2 - (p.1.length : ℤ)).sum + ((w046264.map fun p => p.1.length).sum : ℤ) * (Dg + (((2 * T.t + 1 : ℕ) : ℤ) * δ - 1))) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
  induction w046264 with
  | nil =>
    have h := T.w744705 v
    have e1 : w271445 ^ (2 * (([] : List (List (Fin (T.t + 1)) × Ω × ℤ)).map fun p => p.1.length).sum) *
        (([] : List (List (Fin (T.t + 1)) × Ω × ℤ)).map fun p => w107538 (T.D u) p.1 p.2.1).prod = 1 := by simp
    rw [e1]
    refine T.w610123 v _ _ _ _ _ h ?_ ?_
    · simp
    · simp
  | cons p w046264 ih =>
    have h1 := T.w965149 u v w271445 A δ hrel hj0 hA p.2.1 (Dg * p.2.2) (hI _ (hL p (by simp)).1)
      (hH _ _ (hL p (by simp)).2) p.1
    have h2 := ih (fun q hq => hL q (by simp [hq]))
    have h3 := T.w472624 v _ _ _ _ _ _ h1 h2
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [show w271445 ^ (2 * (p.1.length + (w046264.map fun p => p.1.length).sum)) *
        (w107538 (T.D u) p.1 p.2.1 * (w046264.map fun p => w107538 (T.D u) p.1 p.2.1).prod) =
        (w271445 ^ (2 * p.1.length) * w107538 (T.D u) p.1 p.2.1) *
        (w271445 ^ (2 * (w046264.map fun p => p.1.length).sum) * (w046264.map fun p => w107538 (T.D u) p.1 p.2.1).prod) by
      rw [mul_add, pow_add]; ring]
    refine T.w610123 v _ _ _ _ _ h3 ?_ ?_
    · push_cast; ring
    · ring

theorem w517295 (u : ℕ) (a : Fin (T.t + 1)) : T.Int u (T.s u a) ∧ T.w830580 u (T.s u a) 1 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun w687479).1 (T.w973594 u a)
  have hP : (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i : S.R).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => MvPolynomial.isHomogeneous_C_mul_X (c i) i)
  have h := T.w032591 (u := u) hP
  have e1 : aeval (T.w u) (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i : S.R) = T.s u a := by
    rw [← hc]; simp [Algebra.smul_def]
  rw [e1] at h
  exact ⟨h.2, by exact_mod_cast h.1⟩

theorem w441062 (b : ℕ) : ∃ C, ∀ u, ∃ j ∈ T.w284578 (u + b), j ≠ 0 ∧ ∀ n, ∀ g ∈ T.A u n, j ^ n * g ∈ T.A (u + b) (C * n) := by
  refine ⟨((2 * T.t + 3) * S.d ^ b + 2 * T.t + 2), fun u => ?_⟩
  set v := u + b with w573381
  let N : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω := fun c a => T.D v c (T.s u a)
  let M : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω := fun a c => T.D u a (T.s v c)
  have hMN : M * N = 1 := by
    ext a a'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, N]
    rw [← T.w210330 u v a (T.s u a')]
    exact T.dual u a a'
  have w557112 : N.det ≠ 0 := by
    have h := congrArg Matrix.det hMN
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact right_ne_zero_of_mul_eq_one h
  have hadj : N.adjugate = N.det • M := by
    have h1 : N * M = 1 := mul_eq_one_comm.mp hMN
    calc N.adjugate = N.adjugate * (N * M) := by rw [h1, Matrix.mul_one]
      _ = (N.adjugate * N) * M := by rw [Matrix.mul_assoc]
      _ = N.det • M := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hrel : ∀ a x, N.det * T.D u a x = ∑ c, N.adjugate a c * T.D v c x := by
    intro a x
    rw [T.w210330 u v a x, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [hadj, Matrix.smul_apply, smul_eq_mul]
    simp only [M]; ring
  set δ : ℤ := (S.d : ℤ) ^ b - 1 with hδ
  have w464295 : ∀ f e, T.w830580 u f e → T.w830580 v f ((S.d : ℤ) ^ b * e) := by
    intro f e hf
    have h := T.w701147 hf b
    push_cast at h
    exact h
  have hN : ∀ c a, N c a ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 1 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = δ ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
    intro c a
    obtain ⟨hI, hH⟩ := T.w517295 u a
    have h := T.w233141 v [c] (T.s u a) _ ((T.w912447 u v _).1 hI) (w464295 _ _ hH)
    refine T.w610123 v _ _ _ _ _ h ?_ ?_
    · simp [hδ]
    · simp
  have hj0 := T.w319626 v N δ hN
  have hA := T.w777264 v N δ hN
  have hs0 : T.s v 0 ≠ 0 := (T.v469795 v).1.ne_zero 0
  have hsB : T.s v 0 ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 0 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = 1 ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod} := by
    have h := T.w233141 v [] (T.s v 0) 1 (T.w517295 v 0).1 (T.w517295 v 0).2
    exact T.w610123 v _ _ _ _ _ h (by simp) (by simp)
  refine ⟨N.det ^ 2 * T.s v 0 ^ (4 * (T.t + 1)), ?_, ?_, ?_⟩
  · have hE : ∀ c a, N c a ∈ T.w284578 v := fun c a =>
      T.w720335 v c _ (T.w493760 (Nat.le_add_right u b) (T.w250482 u a))
    have hD : N.det ∈ T.w284578 v := by
      rw [Matrix.det_apply]
      refine sum_mem (fun σ _ => ?_)
      rw [Units.smul_def]
      exact zsmul_mem (prod_mem (fun i _ => hE _ _)) _
    exact mul_mem (pow_mem hD _) (pow_mem (T.w250482 v 0) _)
  · exact mul_ne_zero (pow_ne_zero _ w557112) (pow_ne_zero _ hs0)
  · intro n g hg
    show _ ∈ Submodule.span w687479 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.w830580 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (((2 * T.t + 3) * S.d ^ b + 2 * T.t + 2) * n) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((((2 * T.t + 3) * S.d ^ b + 2 * T.t + 2) * n : ℕ) : ℤ) ∧ x = (L.map fun p => w107538 (T.D v) p.1 p.2.1).prod}
    change g ∈ Submodule.span w687479 _ at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨L, hL, hlen, w795580, rfl⟩ := hx
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hlen
      have h1 := T.w299114 u v N.det N.adjugate δ hrel hj0 hA ((S.d : ℤ) ^ b)
        (fun f hf => (T.w912447 u v f).1 hf) w464295 L hL
      have h2 := T.w581753 v _ _ N.det (2 * r) hj0
      have h3 := T.w581753 v _ _ (T.s v 0) (4 * (T.t + 1) * n) hsB
      have h4 := T.w472624 v _ _ _ _ _ _ (T.w472624 v _ _ _ _ _ _ h2 h3) h1
      have e1 : (N.det ^ 2 * T.s v 0 ^ (4 * (T.t + 1))) ^ n * (L.map fun p => w107538 (T.D u) p.1 p.2.1).prod =
          N.det ^ (2 * r) * T.s v 0 ^ (4 * (T.t + 1) * n) *
          (N.det ^ (2 * (L.map fun p => p.1.length).sum) * (L.map fun p => w107538 (T.D u) p.1 p.2.1).prod) := by
        rw [hr]; ring
      rw [e1]
      have hle : 2 * (T.t + 1) * n ≤ ((2 * T.t + 3) * S.d ^ b + 2 * T.t + 2) * n := by
        apply Nat.mul_le_mul_right
        generalize (2 * T.t + 3) * S.d ^ b = X
        omega
      refine T.w176326 v _ (2 * (T.t + 1) * n) _ hle (T.w610123 v _ _ _ _ _ h4 ?_ ?_)
      · clear h1 h2 h3 h4 hj0 hA hN hsB hrel w464295 hL e1
        have hKc : (List.map (fun p => ((p.1.length : ℕ) : ℤ)) L).sum = (((List.map (fun p => p.1.length) L).sum : ℕ) : ℤ) := by
          rw [Nat.cast_list_sum, List.map_map]; rfl
        rw [w795580, hKc]
        generalize (List.map (fun p => p.1.length) L).sum = K at hr ⊢
        subst hr; rw [hδ]; push_cast; ring
      · rw [hr]; ring
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx
theorem w657901 (u : ℕ) : (Algebra.adjoin w687479 (Set.range (T.w785456 u))).map (T.w284578 u).val =
    Algebra.adjoin w687479 (Set.range (T.s u)) := by
  rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl

theorem w681170 (u : ℕ) (x : T.w284578 u) (hx : IsIntegral (Algebra.adjoin w687479 (Set.range (T.w785456 u))) x) :
    T.Int u x := by
  let e := ((Algebra.adjoin w687479 (Set.range (T.w785456 u))).equivMapOfInjective (T.w284578 u).val Subtype.val_injective).trans
    (Subalgebra.equivOfEq _ _ (T.w657901 u))
  exact IsIntegral.map_of_comp_eq (e : Algebra.adjoin w687479 (Set.range (T.w785456 u)) →+* Algebra.adjoin w687479 (Set.range (T.s u)))
    (T.w284578 u).val.toRingHom (by ext a; rfl) hx

theorem w321452 (u : ℕ) (x : T.w284578 u) (hx : T.Int u x) :
    IsIntegral (Algebra.adjoin w687479 (Set.range (T.w785456 u))) x := by
  let e := ((Algebra.adjoin w687479 (Set.range (T.w785456 u))).equivMapOfInjective (T.w284578 u).val Subtype.val_injective).trans
    (Subalgebra.equivOfEq _ _ (T.w657901 u))
  obtain ⟨p, w527694, hp⟩ := hx
  refine ⟨p.map (e.symm : Algebra.adjoin w687479 (Set.range (T.s u)) →+* Algebra.adjoin w687479 (Set.range (T.w785456 u))),
    w527694.map _, ?_⟩
  apply Subtype.val_injective
  rw [Polynomial.eval₂_map, ZeroMemClass.coe_zero]
  have key := Polynomial.hom_eval₂ p ((algebraMap (Algebra.adjoin w687479 (Set.range (T.w785456 u))) (T.w284578 u)).comp
    (e.symm : Algebra.adjoin w687479 (Set.range (T.s u)) →+* Algebra.adjoin w687479 (Set.range (T.w785456 u))))
    (T.w284578 u).val.toRingHom x
  have hc : (T.w284578 u).val.toRingHom.comp ((algebraMap (Algebra.adjoin w687479 (Set.range (T.w785456 u))) (T.w284578 u)).comp
      (e.symm : Algebra.adjoin w687479 (Set.range (T.s u)) →+* Algebra.adjoin w687479 (Set.range (T.w785456 u)))) =
      algebraMap (Algebra.adjoin w687479 (Set.range (T.s u))) Ω := by
    ext b
    exact congrArg Subtype.val (e.apply_symm_apply b)
  rw [hc] at key
  exact key.trans hp

theorem w872792 (u : ℕ) (v : w877358 w687479 (T.w284578 u)) (w573381 : ∀ i, v.w961495 (T.w785456 u i) 0) (x : T.w284578 u)
    (hx : IsIntegral (Algebra.adjoin w687479 (Set.range (T.w785456 u))) x) : v.val x ≤ 1 := by
  have hm : ∀ a : Algebra.adjoin w687479 (Set.range (T.w785456 u)),
      algebraMap (Algebra.adjoin w687479 (Set.range (T.w785456 u))) (T.w284578 u) a ∈ v.val.integer := by
    intro a
    have ha : (a : T.w284578 u) ∈ (MvPolynomial.aeval (R := w687479) (T.w785456 u)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
    obtain ⟨P, hP⟩ := ha
    change v.val (a : T.w284578 u) ≤ 1
    rw [← hP]
    exact v.w000389.1 (w877358.w961495.aeval w573381 P)
  have h := IsIntegral.map_of_comp_eq ((algebraMap (Algebra.adjoin w687479 (Set.range (T.w785456 u))) (T.w284578 u)).codRestrict _ hm)
    (RingHom.id (T.w284578 u)) (by ext a; rfl) hx
  exact (Valuation.integer.integers v.val).mem_of_integral h

theorem w313429 (u : ℕ) : T.s u 0 ≠ 0 := fun h => (T.w855353 u).1 (by rw [h]; exact isAlgebraic_zero)

theorem w446704 (u : ℕ) (x y : Ω) (a b : ℤ) (hx : T.w830580 u x a) (hy : T.w830580 u y b) :
    T.w830580 u (x * y) (a + b) := by
  unfold w830580 at *
  have : x * y / T.s u 0 ^ (a + b) = (x / T.s u 0 ^ a) * (y / T.s u 0 ^ b) := by
    rw [zpow_add₀ (T.w313429 u)]; ring
  rw [this]; exact mul_mem hx hy

theorem w559210 (u : ℕ) (x y : Ω) (a : ℤ) (hx : T.w830580 u x a) (hy : T.w830580 u y a) :
    T.w830580 u (x - y) a := by
  unfold w830580 at *
  rw [sub_div]; exact sub_mem hx hy

theorem w464111 (u : ℕ) (a : ℤ) : T.w830580 u 0 a := by
  unfold w830580; rw [zero_div]; exact zero_mem _

theorem w004324 (u : ℕ) (x : Ω) (a : ℤ) (hx : T.w830580 u x a) : x ∈ T.w284578 u := by
  have : x = x / T.s u 0 ^ a * T.s u 0 ^ a := by
    rw [div_mul_cancel₀ _ (zpow_ne_zero _ (T.w313429 u))]
  rw [this]
  exact mul_mem (T.w243623 u hx) (zpow_mem (T.w250482 u 0) _)

theorem w898707 (u : ℕ) (F : Finset ℤ) (φ : ℤ → Ω) (hφ : ∀ m ∈ F, T.w830580 u (φ m) m)
    (h0 : ∑ m ∈ F, φ m = 0) (m₀ : ℤ) (hm₀ : m₀ ∈ F) : φ m₀ = 0 := by
  classical
  have hX : T.s u 0 ≠ 0 := T.w313429 u
  have hN : ∀ m ∈ F, 0 ≤ m + (F.sup (fun m : ℤ => m.natAbs) : ℕ) := by
    intro m hm
    have : m.natAbs ≤ F.sup (fun m : ℤ => m.natAbs) := Finset.le_sup (f := fun m : ℤ => m.natAbs) hm
    omega
  let b : ℤ → T.Φ u := fun m => if h : φ m / T.s u 0 ^ m ∈ T.Φ u then ⟨_, h⟩ else 0
  have hb : ∀ m ∈ F, ((b m : T.Φ u) : Ω) = φ m / T.s u 0 ^ m := by
    intro m hm
    have h : φ m / T.s u 0 ^ m ∈ T.Φ u := hφ m hm
    simp [b, h]
  let P : Polynomial (T.Φ u) :=
    ∑ m ∈ F, Polynomial.monomial (m + (F.sup (fun m : ℤ => m.natAbs) : ℕ)).toNat (b m)
  have hP : Polynomial.aeval (T.s u 0) P = 0 := by
    simp only [P, map_sum, Polynomial.aeval_monomial]
    have : ∀ m ∈ F, algebraMap (T.Φ u) Ω (b m) * T.s u 0 ^ (m + (F.sup (fun m : ℤ => m.natAbs) : ℕ)).toNat =
        T.s u 0 ^ ((F.sup (fun m : ℤ => m.natAbs) : ℕ) : ℤ) * φ m := by
      intro m hm
      rw [IntermediateField.algebraMap_apply, hb m hm, ← zpow_natCast, Int.toNat_of_nonneg (hN m hm),
        zpow_add₀ hX]
      field_simp
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, h0, mul_zero]
  have hP0 : P = 0 := by
    by_contra w713276
    exact (T.w855353 u).1 ⟨P, w713276, hP⟩
  have hc := congrArg (fun Q => Polynomial.coeff Q (m₀ + (F.sup (fun m : ℤ => m.natAbs) : ℕ)).toNat) hP0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single m₀] at hc
  · simp only [↓reduceIte] at hc
    have h1 := hb m₀ hm₀
    rw [hc, ZeroMemClass.coe_zero] at h1
    exact (div_eq_zero_iff.1 h1.symm).resolve_right (zpow_ne_zero _ hX)
  · intro m hm w713276
    refine ite_eq_right_iff.2 (fun heq => absurd ?_ w713276)
    have := hN m hm
    have := hN m₀ hm₀
    omega
  · intro h; exact absurd hm₀ h

theorem w179823 {v} (w573381 : T.w841992 u v) {g : T.w284578 u} {e : ℤ} (hg : T.w830580 u g e) (h : v.w961495 g 0) : ∃ (s : T.w284578 u) (e' : ℕ),
    v.val s = 1 ∧ T.Int u s ∧ T.w830580 u s e' ∧ T.Int u (s * g) := by
  classical
  have := T.w044436 u
  obtain ⟨s, hs1, hsi, w036812⟩ := w160464 (T.w785456 u) w573381.1 h
  obtain ⟨c, hcs, hc⟩ := T.w769798 s.2 (T.w681170 u s hsi)
  obtain ⟨d, hds, hd⟩ := T.w769798 (s * g).2 (T.w681170 u (s * g) w036812)
  have w672386 : ∀ n, c n ∈ T.w284578 u := fun n => T.w004324 u _ _ (hc n).2
  have hcle : ∀ n, v.val ⟨c n, w672386 n⟩ ≤ 1 := fun n =>
    T.w872792 u v w573381.1.1 _ (T.w321452 u _ (hc n).1)
  obtain ⟨e₀, he₀⟩ : ∃ e₀, v.val ⟨c e₀, w672386 e₀⟩ = 1 := by
    by_contra w713276
    simp only [not_exists] at w713276
    have hlt : ∀ n, v.val ⟨c n, w672386 n⟩ < 1 := fun n => lt_of_le_of_ne (hcle n) (w713276 n)
    have hsum : s = ∑ n ∈ c.support, (⟨c n, w672386 n⟩ : T.w284578 u) := by
      apply Subtype.ext
      rw [hcs, Finsupp.sum]
      simp
    have := v.val.map_sum_lt (one_ne_zero) (fun n _ => hlt n) (s := c.support)
    rw [← hsum, hs1] at this
    exact lt_irrefl _ this
  refine ⟨⟨c e₀, w672386 e₀⟩, e₀, he₀, (hc e₀).1, (hc e₀).2, ?_⟩
  change T.Int u (c e₀ * (g : Ω))
  have w183632 : c e₀ ≠ 0 := by
    intro h0
    have : (⟨c e₀, w672386 e₀⟩ : T.w284578 u) = 0 := Subtype.ext h0
    rw [this, map_zero] at he₀
    exact zero_ne_one he₀
  let w684624 : ℤ → Ω := fun m => if 0 ≤ m - e then c (m - e).toNat else 0
  let w833574 : ℤ → Ω := fun m => if 0 ≤ m then d m.toNat else 0
  let F : Finset ℤ := c.support.image (fun n : ℕ => (n : ℤ) + e) ∪ d.support.image (fun n : ℕ => (n : ℤ))
  have h1 : ∑ n ∈ c.support, c n * (g : Ω) = ∑ m ∈ F, w684624 m * (g : Ω) := by
    rw [← Finset.sum_subset Finset.subset_union_left, Finset.sum_image (by intro a _ b _ h; simpa using h)]
    · refine Finset.sum_congr rfl (fun n _ => ?_)
      simp [w684624]
    · intro m _ hm
      simp only [w684624]
      split_ifs with w049095
      · have : c (m - e).toNat = 0 := by
          by_contra hc0
          apply hm
          exact Finset.mem_image.2 ⟨(m - e).toNat, Finsupp.mem_support_iff.2 hc0, by omega⟩
        rw [this, zero_mul]
      · rw [zero_mul]
  have h2 : ∑ n ∈ d.support, d n = ∑ m ∈ F, w833574 m := by
    rw [← Finset.sum_subset Finset.subset_union_right, Finset.sum_image (by intro a _ b _ h; simpa using h)]
    · refine Finset.sum_congr rfl (fun n _ => ?_)
      simp [w833574]
    · intro m _ hm
      simp only [w833574]
      split_ifs with w049095
      · by_contra w579870
        apply hm
        exact Finset.mem_image.2 ⟨m.toNat, Finsupp.mem_support_iff.2 w579870, by omega⟩
      · rfl
  have hsg : ((s * g : T.w284578 u) : Ω) = (s : Ω) * g := rfl
  have w579418 : ∑ m ∈ F, (w684624 m * (g : Ω) - w833574 m) = 0 := by
    rw [Finset.sum_sub_distrib, ← h1, ← h2, ← Finset.sum_mul]
    have e1 : ∑ n ∈ c.support, c n = (s : Ω) := by rw [hcs, Finsupp.sum]
    have e2 : ∑ n ∈ d.support, d n = (s : Ω) * g := by rw [← hsg, hds, Finsupp.sum]
    rw [e1, e2, sub_self]
  have hhom : ∀ m ∈ F, T.w830580 u (w684624 m * (g : Ω) - w833574 m) m := by
    intro m _
    apply T.w559210
    · simp only [w684624]
      split_ifs with w049095
      · have hc' : T.w830580 u (c (m - e).toNat) (m - e) := by
          have := (hc (m - e).toNat).2
          rwa [Int.toNat_of_nonneg w049095] at this
        have := T.w446704 u _ _ _ _ hc' hg
        rwa [sub_add_cancel] at this
      · rw [zero_mul]; exact T.w464111 u m
    · simp only [w833574]
      split_ifs with w049095
      · have := (hd m.toNat).2
        rwa [Int.toNat_of_nonneg w049095] at this
      · exact T.w464111 u m
  have hmem : (e₀ : ℤ) + e ∈ F :=
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨e₀, Finsupp.mem_support_iff.2 w183632, rfl⟩)
  have key := T.w898707 u F (fun m => w684624 m * (g : Ω) - w833574 m) hhom w579418 _ hmem
  have hcz : w684624 ((e₀ : ℤ) + e) = c e₀ := by simp [w684624]
  rw [hcz, sub_eq_zero] at key
  rw [key]
  simp only [w833574]
  split_ifs
  · exact (hd _).1
  · exact isIntegral_zero
theorem w173863 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) (x : w770264 v) :
    v040221 v (x : K) = IsLocalRing.residue (w770264 v) x := by
  simp [v040221]

theorem w217983 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) {x : K} (h : v.w961495 x 0) :
    x ∈ w770264 v := by
  rw [w877358.w000389] at h
  exact (Valuation.mem_valuationSubring_iff _ _).2 h

theorem w344562 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) {x y : K}
    (hx : v.w961495 x 0) (hy : v.w961495 y 0) : v040221 v (x + y) = v040221 v x + v040221 v y := by
  have := w173863 v (⟨x, w217983 v hx⟩ + ⟨y, w217983 v hy⟩)
  rw [map_add, ← w173863, ← w173863] at this
  simpa using this

theorem w615539 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) {x y : K}
    (hx : v.w961495 x 0) (hy : v.w961495 y 0) : v040221 v (x * y) = v040221 v x * v040221 v y := by
  have := w173863 v (⟨x, w217983 v hx⟩ * ⟨y, w217983 v hy⟩)
  rw [map_mul, ← w173863, ← w173863] at this
  simpa using this

theorem w972954 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) {x : K}
    (hx : v.w961495 x 0) (n : ℕ) : v040221 v (x ^ n) = v040221 v x ^ n := by
  have := w173863 v (⟨x, w217983 v hx⟩ ^ n)
  rw [map_pow, ← w173863] at this
  simpa using this

theorem w751132 {k K ι : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) (s : Finset ι)
    (f : ι → K) (h : ∀ i ∈ s, v.w961495 (f i) 0) : v040221 v (∑ i ∈ s, f i) = ∑ i ∈ s, v040221 v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w173863 v 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, w344562 v (h i (by simp))
      (w877358.w961495.v078602 fun j hj => h j (by simp [hj])), ih fun j hj => h j (by simp [hj])]

theorem w474516 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) {x : K}
    (hx : v.w961495 x 0) : v040221 v x = 0 ↔ v.w961495 x 1 := by
  rw [← Subtype.coe_mk (p := fun y => y ∈ w770264 v) x (w217983 v hx), w173863,
    IsLocalRing.residue_eq_zero_iff, w877358.w263539, ValuationSubring.valuation_lt_one_iff]
  have h := (Valuation.isEquiv_valuation_valuationSubring v.val).lt_iff_lt (x := x) (y := 1)
  simp only [map_one] at h
  exact h.symm


theorem w143398 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) {a : K}
    (h : a ∈ w770264 v) : v040221 v a = IsLocalRing.residue (w770264 v) ⟨a, h⟩ := by
  simp [v040221, h]

theorem w351815 {k K ι : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) (f : ι → K)
    (hf : ∀ i, f i ∈ w770264 v) (P : MvPolynomial ι k) :
    ∃ h : aeval f P ∈ w770264 v, v040221 v (aeval f P) = aeval (fun i => v040221 v (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h0 : aeval f (C a) ∈ w770264 v := by rw [aeval_C]; exact w509576 v a
    refine ⟨h0, ?_⟩
    rw [w143398 v h0]
    simp only [aeval_C]
    rfl
  | add p q hp hq =>
    obtain ⟨h1, e1⟩ := hp
    obtain ⟨h2, e2⟩ := hq
    have h0 : aeval f (p + q) ∈ w770264 v := by rw [map_add]; exact add_mem h1 h2
    refine ⟨h0, ?_⟩
    rw [w143398 v h0, map_add (aeval fun i => v040221 v (f i)), ← e1, ← e2,
      w143398 v h1, w143398 v h2, ← map_add]
    congr 1
    exact Subtype.ext (map_add _ _ _)
  | mul_X p i hp =>
    obtain ⟨h1, e1⟩ := hp
    have h0 : aeval f (p * X i) ∈ w770264 v := by rw [map_mul, aeval_X]; exact mul_mem h1 (hf i)
    refine ⟨h0, ?_⟩
    rw [w143398 v h0, map_mul (aeval fun i => v040221 v (f i)), aeval_X, ← e1,
      w143398 v h1, w143398 v (hf i), ← map_mul]
    congr 1
    exact Subtype.ext (by simp)

theorem w249236 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) {a : K}
    (h : a ∈ w770264 v) (hr : v040221 v a ≠ 0) : v.val a = 1 := by
  by_contra w713276
  have hlt : v.val a < 1 := lt_of_le_of_ne h w713276
  apply hr
  rw [w143398 v h, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨w, hw⟩
  have h2 : v.val (((w⁻¹ : (w770264 v)ˣ) : w770264 v) : K) ≤ 1 := ((w⁻¹ : (w770264 v)ˣ) : w770264 v).2
  have h3 : v.val ((w : w770264 v) : K) * v.val (((w⁻¹ : (w770264 v)ˣ) : w770264 v) : K) = 1 := by
    rw [← map_mul]
    have : ((w : w770264 v) : K) * (((w⁻¹ : (w770264 v)ˣ) : w770264 v) : K) = 1 := by
      exact congrArg (fun x : w770264 v => (x : K)) (Units.mul_inv w)
    rw [this, map_one]
  rw [hw] at h3
  have : v.val a * v.val (((w⁻¹ : (w770264 v)ˣ) : w770264 v) : K) < 1 :=
    (mul_le_mul' le_rfl h2).trans_lt (by rwa [mul_one])
  exact absurd h3 (ne_of_lt this)

theorem w746666 {k K ι : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) (f : ι → K)
    (hf : ∀ i, v.w961495 (f i) 0) (hr : AlgebraicIndependent k (fun i => v040221 v (f i))) {p : K} (hp : v.w961495 p 1)
    (hp0 : p ≠ 0) : AlgebraicIndependent k (fun o : Option ι => o.elim p f) := by
  have hf' : ∀ i, f i ∈ w770264 v := fun i => v.w000389.1 (hf i)
  have hp1 : v.val p < 1 := v.w263539.1 hp
  have hind : AlgebraicIndependent k f := by
    rw [algebraicIndependent_iff]
    intro P hP
    obtain ⟨h, e⟩ := w351815 v f hf' P
    apply (algebraicIndependent_iff.1 hr) P
    rw [← e, hP, w143398 v (zero_mem _)]
    exact map_zero _
  have hA : ∀ a ∈ Algebra.adjoin k (Set.range f), a ∈ w770264 v ∧ (a ≠ 0 → v.val a = 1) := by
    intro a ha
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨P, rfl⟩ := ha
    change aeval f P ∈ w770264 v ∧ (aeval f P ≠ 0 → v.val (aeval f P) = 1)
    obtain ⟨h, e⟩ := w351815 v f hf' P
    refine ⟨h, fun ha0 => w249236 v h ?_⟩
    rw [e]
    intro h0
    apply ha0
    rw [(algebraicIndependent_iff.1 hr) P h0, map_zero]
  refine AlgebraicIndependent.option_iff.2 ⟨hind, ?_⟩
  have w000881 : ∀ q : Polynomial (Algebra.adjoin k (Set.range f)), Polynomial.aeval p q ∈ w770264 v := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => rw [Polynomial.aeval_C]; exact (hA a a.2).1
    | add q r hq hr => rw [map_add]; exact add_mem hq hr
    | monomial n a _ =>
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      exact mul_mem (hA a a.2).1 (pow_mem (le_of_lt hp1) _)
  rintro ⟨q, w190203, hq⟩
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ n ih =>
  by_cases hc : q.coeff 0 = 0
  · have hq' : q = Polynomial.X * q.divX := by
      have := Polynomial.X_mul_divX_add q
      rw [hc, map_zero, add_zero] at this
      exact this.symm
    have w579870 : q.divX ≠ 0 := by
      intro h; apply w190203; rw [hq', h, mul_zero]
    have w795580 : q.natDegree ≠ 0 := by
      intro h0
      apply w190203
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    have h1 : Polynomial.aeval p q.divX = 0 := by
      rw [hq', map_mul, Polynomial.aeval_X] at hq
      exact (mul_eq_zero.1 hq).resolve_left hp0
    exact ih _ (by rw [← hn, Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega) q.divX w579870 h1 rfl
  · have he : Polynomial.aeval p q = p * Polynomial.aeval p q.divX + algebraMap _ K (q.coeff 0) := by
      conv_lhs => rw [← Polynomial.X_mul_divX_add q]
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    have hc1 : v.val (algebraMap (Algebra.adjoin k (Set.range f)) K (q.coeff 0)) = 1 :=
      (hA _ (q.coeff 0).2).2 (by
        intro h0; apply hc; exact Subtype.ext h0)
    have hlt : v.val (p * Polynomial.aeval p q.divX) < v.val (algebraMap _ K (q.coeff 0)) := by
      rw [hc1, map_mul]
      exact (mul_le_mul' le_rfl (w000881 _)).trans_lt (by rwa [mul_one])
    have := Valuation.map_add_eq_of_lt_right v.val hlt
    rw [← he, hq, map_zero, hc1] at this
    exact zero_ne_one this


theorem w827152 {k A ι β : Type} [Field k] [Field A] [Algebra k A] [Finite ι] [Finite β] (G : ι → A) (ρ : A)
    (hρ : IsAlgebraic (Algebra.adjoin k (Set.range G)) ρ) (R : β → A)
    (hR : ∀ b, R b ∈ Algebra.adjoin k (insert ρ (Set.range G))) (hind : AlgebraicIndependent k R) :
    ∃ J : Set ι, AlgebraicIndependent k (fun j : J => G j) ∧ Nat.card β ≤ Nat.card J := by
  classical
  let M := AlgebraicIndependent.matroid k A
  obtain ⟨B, hB⟩ := M.exists_isBasis (Set.range G) (by simp [M])
  have w541748 : B ⊆ Set.range G := hB.subset
  have w005232 : ∀ b, R b ∈ M.closure B := by
    intro b
    rw [hB.closure_eq_closure, AlgebraicIndependent.matroid_closure_eq]
    have hle : Algebra.adjoin k (insert ρ (Set.range G)) ≤
        (Subalgebra.algebraicClosure (Algebra.adjoin k (Set.range G)) A).restrictScalars k := by
      rw [Algebra.adjoin_le_iff]
      rintro x (rfl | ⟨i, rfl⟩)
      · exact (Subalgebra.mem_algebraicClosure _ _).2 hρ
      · exact (Subalgebra.mem_algebraicClosure _ _).2
          (isAlgebraic_algebraMap (⟨G i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (Set.range G)))
    exact hle (hR b)
  have hI : M.Indep (Set.range R) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hind.to_subtype_range
  have w156263 : M.IsBasis B (M.closure B) := hB.indep.isBasis_closure
  have hcard := hI.cardinalMk_le_isBasis w156263 (by rintro _ ⟨b, rfl⟩; exact w005232 b)
  have w351976 : B.Finite := (Set.finite_range G).subset w541748
  have w114966 : ∀ b : B, G (w541748 b.2).choose = b := fun b => (w541748 b.2).choose_spec
  let sec : B → ι := fun b => (w541748 b.2).choose
  have w806316 : Function.Injective sec := by
    intro w747348 w583709 h
    apply Subtype.ext
    rw [← w114966 w747348, ← w114966 w583709]
    exact congrArg G h
  have hmem : ∀ j : Set.range sec, G j ∈ B := by
    rintro ⟨_, b, rfl⟩
    change G (w541748 b.2).choose ∈ B
    rw [w114966 b]; exact b.2
  let φ : Set.range sec → B := fun j => ⟨G j, hmem j⟩
  have hφ : Function.Injective φ := by
    rintro ⟨_, w747348, rfl⟩ ⟨_, w583709, rfl⟩ h
    have h' : G (sec w747348) = G (sec w583709) := congrArg Subtype.val h
    change G (w541748 w747348.2).choose = G (w541748 w583709.2).choose at h'
    rw [w114966 w747348, w114966 w583709] at h'
    rw [Subtype.ext h']
  have hBi : AlgebraicIndependent k (fun x : B => (x : A)) :=
    (AlgebraicIndependent.matroid_indep_iff).1 hB.indep
  refine ⟨Set.range sec, hBi.comp φ hφ, ?_⟩
  have h1 : Nat.card β = Nat.card (Set.range R) := (Nat.card_range_of_injective hind.injective).symm
  have h2 : Nat.card (Set.range sec) = Nat.card B := Nat.card_range_of_injective w806316
  have hBf : Finite B := w351976.to_subtype
  have h3 : Nat.card (Set.range R) ≤ Nat.card B :=
    Cardinal.toNat_le_toNat hcard (Cardinal.lt_aleph0_of_finite _)
  omega


open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w008690 {F E : Type} [Field F] [Field E] [Algebra F E] (s : Set E) :
    Algebra.trdeg F (Algebra.adjoin F s) = Algebra.trdeg F (IntermediateField.adjoin F s) := by
  have : Nontrivial (Algebra.adjoin F s) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have : FaithfulSMul F (Algebra.adjoin F s) :=
    (faithfulSMul_iff_algebraMap_injective F _).mpr (algebraMap F (Algebra.adjoin F s)).injective
  have h := trdeg_add_eq F (Algebra.adjoin F s) (A := IntermediateField.adjoin F s)
  have h0 : Algebra.trdeg (Algebra.adjoin F s) (IntermediateField.adjoin F s) = 0 := trdeg_eq_zero
  rw [h0, add_zero] at h
  exact h


theorem w168948 (T : w436027 S Ω) (u : ℕ) : Algebra.trdeg w687479 (T.w284578 u) = (T.t : Cardinal) + 1 := by
  have hb := T.v469795 u
  have h1 : AlgebraicIndependent w687479 (T.w785456 u) := by
    have : AlgebraicIndependent w687479 ((T.w284578 u).val ∘ T.w785456 u) := hb.1
    exact this.of_comp
  have w976298 : Algebra.trdeg w687479 Ω = (T.t : Cardinal) + 1 := by
    rw [← hb.cardinalMk_eq_trdeg]; simp
  apply le_antisymm
  · rw [← w976298]; exact trdeg_le_of_injective (T.w284578 u).val Subtype.val_injective
  · have := h1.cardinalMk_le_trdeg; simpa using this

theorem w349120 {v : w877358 w687479 (T.w284578 u)} (w573381 : T.w841992 u v) :
    ∃ J : Set (Fin (T.t + 1)), AlgebraicIndependent w687479 (fun b : J => v040221 v (T.w785456 u b)) ∧ T.t ≤ Nat.card J := by
  classical
  set r : Fin (T.t + 1) → v949032 v := fun i => v040221 v (T.w785456 u i) with hr
  have hH := w573381.1.2
  rw [w168948] at hH
  unfold v159054 at hH
  have hE : Algebra.trdeg w687479 (Algebra.adjoin w687479 (Set.range r)) = T.t := by
    rw [w008690]
    have hlt : Algebra.trdeg w687479 (IntermediateField.adjoin w687479 (Set.range r)) < Cardinal.aleph0 := by
      have hle : Algebra.trdeg w687479 (IntermediateField.adjoin w687479 (Set.range r)) ≤
        Algebra.trdeg w687479 (IntermediateField.adjoin w687479 (Set.range r)) + 1 := le_self_add
      refine lt_of_le_of_lt hle ?_
      rw [hH]; exact_mod_cast Cardinal.natCast_lt_aleph0 (n := T.t + 1)
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hlt
    rw [hm] at hH ⊢
    norm_cast at hH ⊢
    omega
  let w574571 := Algebra.adjoin w687479 (Set.range r)
  have : Nontrivial w574571 := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have : FaithfulSMul w687479 w574571 :=
    (faithfulSMul_iff_algebraMap_injective w687479 _).mpr (algebraMap w687479 w574571).injective
  let r' : Fin (T.t + 1) → w574571 := fun i => ⟨r i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have htop : Algebra.adjoin w687479 (Set.range r') = ⊤ := by
    have h2 := Algebra.adjoin_adjoin_coe_preimage (R := w687479) (s := Set.range r)
    convert h2 using 2
    ext x
    simp only [Set.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin w687479 (Set.range r')) w574571 := by
    rw [htop]
    exact ⟨fun x => isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : Subalgebra w687479 w574571))⟩
  obtain ⟨t0, w846707, hB⟩ := exists_isTranscendenceBasis_subset (R := w687479) (Set.range r')
  have hcard : Cardinal.mk t0 = T.t := by rw [hB.cardinalMk_eq_trdeg, hE]
  have hpre : ∀ x : t0, ∃ i, r' i = x := fun x => w846707 x.2
  choose g hg using hpre
  have ginj : Function.Injective g := fun a b h => Subtype.ext (by rw [← hg a, ← hg b, h])
  refine ⟨Set.range g, ?_, ?_⟩
  · have hA : AlgebraicIndependent w687479 (fun x : t0 => ((x : w574571) : v949032 v)) :=
      hB.1.map' (f := w574571.val) Subtype.val_injective
    have hC := hA.comp (Equiv.ofInjective g ginj).symm (Equiv.injective _)
    convert hC using 1
    funext ⟨b, hb⟩
    obtain ⟨x, rfl⟩ := hb
    simp only [Function.comp]
    have hx : (Equiv.ofInjective g ginj).symm ⟨g x, ⟨x, rfl⟩⟩ = x := Equiv.ofInjective_symm_apply ginj x
    rw [hx, ← hg x]
  · rw [Nat.card_congr (Equiv.ofInjective g ginj).symm]
    show T.t ≤ Cardinal.toNat (Cardinal.mk t0)
    rw [hcard]
    simp

theorem w905009 {v : w877358 w687479 (T.w284578 u)} (w573381 : T.w841992 u v) {ι : Type} [Finite ι] (f : ι → T.w284578 u)
    (hf : ∀ i, (f i : Ω) ∈ T.Φ u) (w029106 : ∀ i, v.w961495 (f i) 0) (hr : AlgebraicIndependent w687479 (fun i => v040221 v (f i))) :
    Nat.card ι + 1 ≤ T.t := by
  obtain ⟨_, a, w382985, ha⟩ := w573381
  have ha0 : a ≠ 0 := by rintro rfl; exact ha v.v511322
  obtain ⟨p, hp, hp0, w631618⟩ : ∃ p : T.w284578 u, v.w961495 p 1 ∧ p ≠ 0 ∧ (p : Ω) ∈ T.Φ u := by
    by_cases h1 : v.w961495 a 1
    · exact ⟨a, h1, ha0, w382985⟩
    · refine ⟨a⁻¹, ?_, inv_ne_zero ha0, ?_⟩
      · rw [v.v364476 (inv_ne_zero ha0), v.w926864]
        rw [v.v364476 ha0] at h1
        omega
      · rw [IntermediateField.coe_inv]
        exact inv_mem w382985
  have hg := w746666 v f w029106 hr hp hp0
  have hg' := hg.map' (f := (T.w284578 u).val) Subtype.val_injective
  let g' : Option ι → T.Φ u := fun o => ⟨((o.elim p f : T.w284578 u) : Ω), by
    cases o with
    | none => exact w631618
    | some i => exact hf i⟩
  have w988809 : AlgebraicIndependent w687479 g' := by
    apply AlgebraicIndependent.of_comp (T.Φ u).val
    convert hg' using 1
    funext o
    cases o <;> rfl
  have hc := w988809.cardinalMk_le_trdeg
  rw [T.w339920 u, ← Nat.cast_card, Nat.cast_le] at hc
  haveI := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card] at hc
  exact hc


theorem w316926 (u : ℕ) : (Algebra.adjoin w687479 (Set.range (T.w785456 u))).map (T.w284578 u).val =
    Algebra.adjoin w687479 (Set.range (T.s u)) := by
  rw [AlgHom.map_adjoin, ← Set.range_comp]
  rfl

theorem w504803 {x : T.w284578 u} (h : IsIntegral (Algebra.adjoin w687479 (Set.range (T.w785456 u))) x) : T.Int u x := by
  let e := (Subalgebra.equivMapOfInjective (Algebra.adjoin w687479 (Set.range (T.w785456 u))) (T.w284578 u).val
    Subtype.val_injective).trans (Subalgebra.equivOfEq _ _ (T.w316926 u))
  exact IsIntegral.map_of_comp_eq (φ := e.toRingEquiv.toRingHom) (ψ := (T.w284578 u).val.toRingHom)
    (by ext y; rfl) h

theorem w846232 {v : w877358 w687479 (T.w284578 u)} (w573381 : w764325 (T.w785456 u) v) {g : T.w284578 u} (h : T.Int u g) :
    v.w961495 g 0 := by
  classical
  have w298347 : ∀ x ∈ Algebra.adjoin w687479 (Set.range (T.w785456 u)), v.w961495 x 0 := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact w573381.1 a
    | algebraMap r => exact v.w133803 r
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => simpa using hx.mul hy
  let e := (Subalgebra.equivMapOfInjective (Algebra.adjoin w687479 (Set.range (T.w785456 u))) (T.w284578 u).val
    Subtype.val_injective).trans (Subalgebra.equivOfEq _ _ (T.w316926 u))
  letI : Algebra (w770264 v) Ω := ((T.w284578 u).val.toRingHom.comp (algebraMap (w770264 v) (T.w284578 u))).toAlgebra
  let φ : Algebra.adjoin w687479 (Set.range (T.s u)) →+* w770264 v :=
    ((Algebra.adjoin w687479 (Set.range (T.w785456 u))).val.toRingHom.comp e.symm.toRingEquiv.toRingHom).codRestrict
      (w770264 v) (fun y => w217983 v (w298347 _ (e.symm y).2))
  have h1 : IsIntegral (w770264 v) (g : Ω) := by
    refine IsIntegral.map_of_comp_eq (φ := φ) (ψ := RingHom.id Ω) ?_ h
    ext y
    have := congrArg Subtype.val (e.apply_symm_apply y)
    exact this
  let f : T.w284578 u →ₐ[w770264 v] Ω := { (T.w284578 u).val.toRingHom with commutes' := fun r => rfl }
  have h2 : IsIntegral (w770264 v) g := (isIntegral_algHom_iff f Subtype.val_injective).1 h1
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  rw [w877358.w000389, ← Valuation.mem_valuationSubring_iff, ← hy]
  exact y.2

theorem w216789 (a) : T.w830580 u (T.s u a) 1 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun w687479).1 (T.w973594 u a)
  have hP : (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i : S.R).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ _
  have := (T.w032591 (u := u) hP).1
  have he : aeval (T.w u) (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i : S.R) = T.s u a := by
    rw [← hc]; simp [map_sum, Algebra.smul_def]
  rw [he] at this
  exact_mod_cast this

theorem w418087 {v : w877358 w687479 (T.w284578 u)} (w573381 : T.w841992 u v) :
    ∃ (s : T.w284578 u) (e : ℕ), v.v121985 s = 1 ∧ T.Int u s ∧ T.w830580 u s e := by
  classical
  haveI := T.w044436 u
  obtain ⟨J, w513829, hJt⟩ := T.w349120 w573381
  have w173942 : Nonempty J := by
    have : 0 < Nat.card J := lt_of_lt_of_le T.w162176 hJt
    exact (Nat.card_pos_iff.1 this).1
  obtain ⟨⟨a, haJ⟩⟩ := w173942
  set q := T.w785456 u a with w072005
  have w190203 : v.w961495 q 0 := w573381.1.1 a
  have hqr : v040221 v q ≠ 0 := w513829.ne_zero ⟨a, haJ⟩
  have w094685 : v.val q = 1 := w249236 v (w217983 v w190203) hqr
  have w469301 : q ≠ 0 := fun h => by rw [h, map_zero] at w094685; exact zero_ne_one w094685
  have hπ : v.w961495 v.w405995 0 := v.w520643.2 (Or.inr (by simp))
  obtain ⟨s, hs1, -, w699383⟩ := w160464 (T.w785456 u) w573381.1 hπ
  set x : T.w284578 u := s * v.w405995 with w099048
  have hs0 : s ≠ 0 := fun h => by rw [h, map_zero] at hs1; exact zero_ne_one hs1
  have w716336 : v.v121985 x = 1 := by
    rw [w099048, w877358.v232594 _ hs0 v.w366030, w877358.w732602]; simp [w877358.v121985, hs1]
  have hx0 : x ≠ 0 := mul_ne_zero hs0 v.w366030
  have hxi : T.Int u x := T.w504803 w699383
  obtain ⟨c, hcx, hc⟩ := T.w769798 x.2 hxi
  have hS0 : T.s u 0 ≠ 0 := (T.v469795 u).1.ne_zero 0
  have w594813 : ∀ e : ℕ, c e / T.s u 0 ^ e ∈ T.Φ u := fun e => by
    have := (hc e).2
    simpa [w830580, zpow_natCast] using this
  have w395796 : ∀ e, c e ∈ T.w284578 u := fun e => by
    have h1 : c e = (c e / T.s u 0 ^ e) * T.s u 0 ^ e := by rw [div_mul_cancel₀ _ (pow_ne_zero _ hS0)]
    rw [h1]; exact mul_mem (T.w243623 u (w594813 e)) (pow_mem (T.w250482 u 0) _)
  let c' : ℕ → T.w284578 u := fun e => ⟨c e, w395796 e⟩
  have w112245 : ∀ e, v.w961495 (c' e) 0 := fun e => T.w846232 w573381.1 (hc e).1
  by_contra hno
  have w713276 : ∀ e, v.v121985 (c' e) ≠ 1 := fun e h => hno ⟨c' e, e, h, (hc e).1, (hc e).2⟩
  have w691744 : x = ∑ e ∈ c.support, c' e := by
    apply Subtype.ext
    rw [hcx, Finsupp.sum]
    change _ = (T.w284578 u).val _
    rw [map_sum]; rfl
  set w465394 := c.support.filter (fun e => ¬ v.w961495 (c' e) 1) with w829579
  set w926895 := c.support.filter (fun e => v.w961495 (c' e) 1) with w832463
  have h2 : v.w961495 (∑ e ∈ w926895, c' e) 2 := w877358.w961495.v078602 fun e he => by
    have h1 := (Finset.mem_filter.1 he).2
    rcases v.w520643.1 h1 with h0 | h0
    · rw [h0]; exact v.w874764 2
    · exact v.w520643.2 (Or.inr (by have := w713276 e; omega))
  have hsplit : ∑ e ∈ w926895, c' e + ∑ e ∈ w465394, c' e = x := by
    rw [w691744]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hx1 : v.w961495 x 1 := v.w520643.2 (Or.inr w716336.ge)
  have hy : v.w961495 (∑ e ∈ w465394, c' e) 1 := by
    have : ∑ e ∈ w465394, c' e = x - ∑ e ∈ w926895, c' e := by rw [← hsplit]; ring
    rw [this]; exact hx1.v121055 (h2.mono (by norm_num))
  have w076856 : w465394.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.1 h0, Finset.sum_empty, add_zero] at hsplit
    have h3 := hsplit ▸ h2
    rw [v.v364476 hx0] at h3; omega
  obtain ⟨e0, he0⟩ := w076856
  have w091140 : (q : Ω) / T.s u 0 ∈ T.Φ u := by
    have := T.w216789 (u := u) a
    show T.s u a / T.s u 0 ∈ T.Φ u
    simpa [w830580] using this
  let d : ℕ → T.w284578 u := fun e => c' e / q ^ e
  have w302217 : ∀ e, ((d e : T.w284578 u) : Ω) ∈ T.Φ u := fun e => by
    have hq' : (q : Ω) ≠ 0 := fun h => w469301 (Subtype.ext h)
    have h1 : ((d e : T.w284578 u) : Ω) = (c e / T.s u 0 ^ e) / ((q : Ω) / T.s u 0) ^ e := by
      simp only [d, c', IntermediateField.coe_div, IntermediateField.coe_pow]
      rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero _ hS0)]
    rw [h1]; exact div_mem (w594813 e) (pow_mem w091140 e)
  have w496932 : ∀ e, v.w961495 (d e) 0 := fun e => by
    have := w112245 e
    rw [w877358.w000389] at this ⊢
    simpa [d, map_div₀, map_pow, w094685] using this
  have hcd : ∀ e, c' e = d e * q ^ e := fun e => by
    simp only [d]; rw [div_mul_cancel₀ _ (pow_ne_zero _ w469301)]
  let w246440 : Fin (T.t + 1) → T.w284578 u := fun b => T.w785456 u b / q
  have w202545 : ∀ b, ((w246440 b : T.w284578 u) : Ω) ∈ T.Φ u := fun b => by
    have hq' : (q : Ω) ≠ 0 := fun h => w469301 (Subtype.ext h)
    have hb : (T.s u b) / T.s u 0 ∈ T.Φ u := by
      have := T.w216789 (u := u) b
      simpa [w830580] using this
    have h1 : ((w246440 b : T.w284578 u) : Ω) = (T.s u b / T.s u 0) / ((q : Ω) / T.s u 0) := by
      simp only [w246440, IntermediateField.coe_div]
      field_simp
      rfl
    rw [h1]; exact div_mem hb w091140
  have w112079 : ∀ b, v.w961495 (w246440 b) 0 := fun b => by
    have := w573381.1.1 b
    rw [w877358.w000389] at this ⊢
    simpa [w246440, map_div₀, w094685] using this
  have w278278 : ∀ b, T.w785456 u b = w246440 b * q := fun b => by
    simp only [w246440]; rw [div_mul_cancel₀ _ w469301]
  let F : (↥c.support ⊕ Fin (T.t + 1)) → T.w284578 u := Sum.elim (fun e => d e.1) w246440
  let G : (↥c.support ⊕ Fin (T.t + 1)) → v949032 v := fun i => v040221 v (F i)
  have w623109 : ∀ i, ((F i : T.w284578 u) : Ω) ∈ T.Φ u := by
    rintro (e | b)
    · exact w302217 e.1
    · exact w202545 b
  have w989624 : ∀ i, v.w961495 (F i) 0 := by
    rintro (e | b)
    · exact w496932 e.1
    · exact w112079 b
  let w068082 : ℕ → Algebra.adjoin w687479 (Set.range G) := fun e =>
    if h : e ∈ c.support then ⟨v040221 v (d e), Algebra.subset_adjoin ⟨Sum.inl ⟨e, h⟩, rfl⟩⟩ else 0
  let P : Polynomial (Algebra.adjoin w687479 (Set.range G)) := ∑ e ∈ w465394, Polynomial.monomial e (w068082 e)
  have w991918 : e0 ∈ c.support := (Finset.mem_filter.1 he0).1
  have hP0 : P ≠ 0 := by
    intro hP
    have h1 : P.coeff e0 = w068082 e0 := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' w465394 e0 (fun e => w068082 e), if_pos he0]
    rw [hP, Polynomial.coeff_zero] at h1
    have h2 : v040221 v (d e0) = 0 := by
      rw [show w068082 e0 = ⟨v040221 v (d e0), Algebra.subset_adjoin ⟨Sum.inl ⟨e0, w991918⟩, rfl⟩⟩ from dif_pos w991918] at h1
      exact congrArg Subtype.val h1.symm
    rw [w474516 v (w496932 e0)] at h2
    have h3 : v.w961495 (c' e0) 1 := by
      rw [hcd e0]; simpa using h2.mul (w190203.pow e0)
    exact (Finset.mem_filter.1 he0).2 h3
  have w706983 : Polynomial.aeval (v040221 v q) P = 0 := by
    simp only [P, map_sum, Polynomial.aeval_monomial]
    have h1 : ∀ e ∈ w465394, (algebraMap (Algebra.adjoin w687479 (Set.range G)) (v949032 v) (w068082 e)) * v040221 v q ^ e =
        v040221 v (c' e) := fun e he => by
      have w162504 : e ∈ c.support := (Finset.mem_filter.1 he).1
      rw [hcd e, w615539 v (w496932 e) (w190203.pow e |>.mono (by simp)), w972954 v w190203,
        show w068082 e = ⟨v040221 v (d e), Algebra.subset_adjoin ⟨Sum.inl ⟨e, w162504⟩, rfl⟩⟩ from dif_pos w162504]
      rfl
    rw [Finset.sum_congr rfl h1, ← w751132 v w465394 _ (fun e _ => w112245 e)]
    exact (w474516 v (w877358.w961495.v078602 fun e _ => w112245 e)).2 hy
  have hρ : IsAlgebraic (Algebra.adjoin w687479 (Set.range G)) (v040221 v q) := ⟨P, hP0, w706983⟩
  have hR : ∀ b : J, v040221 v (T.w785456 u b) ∈ Algebra.adjoin w687479 (insert (v040221 v q) (Set.range G)) := fun b => by
    rw [w278278 b, w615539 v (w112079 b) w190203]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨Sum.inr b.1, rfl⟩))
      (Algebra.subset_adjoin (Set.mem_insert _ _))
  obtain ⟨J', hJ', hcard⟩ := w827152 G (v040221 v q) hρ (fun b : J => v040221 v (T.w785456 u b)) hR w513829
  have := T.w905009 w573381 (fun j : J' => F j) (fun j => w623109 j) (fun j => w989624 j) hJ'
  omega

theorem w598686 {v} (w573381 : T.w841992 u v) : ∃ (s : T.w284578 u) (e : ℕ), v.v121985 s = 1 ∧ T.Int u s ∧ T.w830580 u s e := T.w418087 w573381
theorem w000438 {k K σ' : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) (x : σ' → K)
    (hx : ∀ i, v.w961495 (x i) 0) (P : MvPolynomial σ' k) :
    v040221 v (aeval x P) = aeval (fun i => v040221 v (x i)) P := by
  have w418967 : ∀ a (h : a ∈ w770264 v), v040221 v a = IsLocalRing.residue _ ⟨a, h⟩ := fun a h => by simp only [v040221, h, ↓reduceDIte]
  have hmem : ∀ Q : MvPolynomial σ' k, aeval x Q ∈ w770264 v := fun Q =>
    (Valuation.mem_valuationSubring_iff _ _).2 (v.w000389.1 (w877358.w961495.aeval hx Q))
  have hxm : ∀ i, x i ∈ w770264 v := fun i => (Valuation.mem_valuationSubring_iff _ _).2 (v.w000389.1 (hx i))
  have w492924 : ∀ a b, a ∈ w770264 v → b ∈ w770264 v → v040221 v (a + b) = v040221 v a + v040221 v b := by
    intro a b ha hb
    rw [w418967 _ (add_mem ha hb), w418967 a ha, w418967 b hb, ← map_add]
    rfl
  have w353355 : ∀ a b, a ∈ w770264 v → b ∈ w770264 v → v040221 v (a * b) = v040221 v a * v040221 v b := by
    intro a b ha hb
    rw [w418967 _ (mul_mem ha hb), w418967 a ha, w418967 b hb, ← map_mul]
    rfl
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, aeval_C, w418967 _ (w509576 v c)]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, w492924 _ _ (hmem p) (hmem q), hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, w353355 _ _ (hmem p) (hxm i), hp]

theorem w133239 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) (n : ℕ) (z : Fin n → K)
    (hz : ∀ i, v.w961495 (z i) 0) (hr : AlgebraicIndependent k fun i => v040221 v (z i)) (a : K) (ha : v.v121985 a ≠ 0) :
    AlgebraicIndependent k (Fin.cons a z : Fin (n + 1) → K) := by
  have w418967 : ∀ b (h : b ∈ w770264 v), v040221 v b = IsLocalRing.residue _ ⟨b, h⟩ := fun b h => by simp only [v040221, h, ↓reduceDIte]
  have w313712 : ∀ b, v.w961495 b 0 → v040221 v b ≠ 0 → v.val b = 1 := by
    intro b hb w055743
    have w367314 : b ∈ w770264 v := (Valuation.mem_valuationSubring_iff _ _).2 (v.w000389.1 hb)
    refine le_antisymm (v.w000389.1 hb) (not_lt.1 fun hlt => w055743 ?_)
    rw [w418967 b w367314, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨w, hw⟩
    have hmul : (⟨b, w367314⟩ : w770264 v) * ((w⁻¹ : (w770264 v)ˣ) : w770264 v) = 1 := by rw [← hw]; exact w.mul_inv
    have h1 := congrArg (fun y : w770264 v => v.val (y : K)) hmul
    simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at h1
    have h2 : v.val (((w⁻¹ : (w770264 v)ˣ) : w770264 v) : K) ≤ 1 :=
      (Valuation.mem_valuationSubring_iff _ _).1 (((w⁻¹ : (w770264 v)ˣ) : w770264 v)).2
    have h3 : v.val b * v.val (((w⁻¹ : (w770264 v)ˣ) : w770264 v) : K) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
    exact absurd h1 (ne_of_lt h3)
  have hzi : AlgebraicIndependent k z := by
    rw [algebraicIndependent_iff] at hr ⊢
    intro P hP
    apply hr P
    rw [← w000438 v z hz P, hP, w418967 0 (zero_mem _)]
    exact map_zero _
  have hunit : ∀ q : Algebra.adjoin k (Set.range z), q ≠ 0 → v.val (q : K) = 1 := by
    intro q hq
    obtain ⟨P, hP⟩ : ∃ P, aeval z P = (q : K) := by
      have : (q : K) ∈ (MvPolynomial.aeval (R := k) z).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]; exact q.2
      obtain ⟨P, hP⟩ := this
      exact ⟨P, hP⟩
    have hq' : (q : K) ≠ 0 := fun h => hq (Subtype.ext h)
    have hP0 : P ≠ 0 := by rintro rfl; simp at hP; exact hq' hP.symm
    have w112245 : v.w961495 (q : K) 0 := hP ▸ w877358.w961495.aeval hz P
    refine w313712 _ w112245 ?_
    rw [← hP, w000438 v z hz P]
    exact fun h0 => hP0 ((algebraicIndependent_iff.1 hr) P h0)
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have w592256 : Transcendental (Algebra.adjoin k (Set.range z)) a := by
    rw [transcendental_iff]
    intro p hp
    by_contra hp0
    have w713276 : p.support.Nonempty := Polynomial.support_nonempty.2 hp0
    set d := v.v121985 a with hd
    let j := if 0 < d then p.support.min' w713276 else p.support.max' w713276
    have hj : j ∈ p.support := by
      simp only [j]; split_ifs
      · exact p.support.min'_mem w713276
      · exact p.support.max'_mem w713276
    have w220495 : ∀ i ∈ p.support, v.val (algebraMap (Algebra.adjoin k (Set.range z)) K (p.coeff i) * a ^ i) =
        WithZero.exp (-((i : ℤ) * d)) := by
      intro i hi
      have hc : p.coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
      have hc1 : v.val ((p.coeff i : Algebra.adjoin k (Set.range z)) : K) = 1 := hunit _ hc
      have w982931 : ((p.coeff i : Algebra.adjoin k (Set.range z)) : K) ≠ 0 := fun h => hc (Subtype.ext h)
      rw [map_mul, map_pow, v.v994837 ha0, ← hd]
      change v.val ((p.coeff i : Algebra.adjoin k (Set.range z)) : K) * _ = _
      rw [hc1, one_mul, ← WithZero.exp_nsmul]
      congr 1
      simp [nsmul_eq_mul]
    have hsum : Polynomial.aeval a p = ∑ i ∈ p.support, algebraMap (Algebra.adjoin k (Set.range z)) K (p.coeff i) * a ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    have w107972 : v.val (Polynomial.aeval a p) = WithZero.exp (-((j : ℤ) * d)) := by
      classical
      rw [hsum, Valuation.map_sum_eq_of_lt _ hj, w220495 j hj]
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      rw [w220495 i hi.1, w220495 j hj, WithZero.exp_lt_exp]
      have hij : i ≠ j := hi.2
      by_cases w579870 : 0 < d
      · have hle : j ≤ i := by
          simp only [j, w579870, ↓reduceIte]; exact p.support.min'_le i hi.1
        have hlt : (j : ℤ) < i := by exact_mod_cast lt_of_le_of_ne hle (Ne.symm hij)
        nlinarith
      · have hdn : d < 0 := lt_of_le_of_ne (not_lt.1 w579870) ha
        have hle : i ≤ j := by
          simp only [j, w579870, ↓reduceIte]; exact p.support.le_max' i hi.1
        have hlt : (i : ℤ) < j := by exact_mod_cast lt_of_le_of_ne hle hij
        nlinarith
    rw [hp, map_zero] at w107972
    exact WithZero.exp_ne_zero w107972.symm
  have w808703 := (hzi.option_iff_transcendental a).2 w592256
  refine (algebraicIndependent_equiv' (finSuccEquiv n) ?_).2 w808703
  funext i
  cases i using Fin.cases <;> simp

theorem w788933 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) {x : K}
    (hx : x ∈ w770264 v) : v040221 v x = IsLocalRing.residue (w770264 v) ⟨x, hx⟩ := by
  simp [v040221, hx]

theorem w782045 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) {x : K}
    (hx : v.val x ≤ 1) : v040221 v x = 0 ↔ v.val x < 1 := by
  have hx' : x ∈ w770264 v := (Valuation.mem_valuationSubring_iff _ _).2 hx
  rw [w788933 v hx', IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  constructor
  · intro h
    refine lt_of_le_of_ne hx fun h1 => h ?_
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    exact isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, (Valuation.mem_valuationSubring_iff _ _).2 (by rw [map_inv₀, h1, inv_one])⟩,
      Subtype.ext (mul_inv_cancel₀ hx0)⟩
  · intro h hu
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    have h2 : v.val (x * (w : K)) = 1 := by
      have := congrArg (fun z : w770264 v => v.val (z : K)) hw
      simpa using this
    have hw1 : v.val (w : K) ≤ 1 := w.2
    rw [map_mul] at h2
    have : v.val x * v.val (w : K) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' hw1) h
    rw [h2] at this
    exact lt_irrefl _ this

theorem w568104 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) {x y : K}
    (hx : v.val x ≤ 1) (hy : v.val y ≤ 1) :
    v040221 v (x + y) = v040221 v x + v040221 v y ∧ v040221 v (x * y) = v040221 v x * v040221 v y := by
  have hx' : x ∈ w770264 v := (Valuation.mem_valuationSubring_iff _ _).2 hx
  have hy' : y ∈ w770264 v := (Valuation.mem_valuationSubring_iff _ _).2 hy
  refine ⟨?_, ?_⟩
  · rw [w788933 v (add_mem hx' hy'), w788933 v hx', w788933 v hy', ← map_add]
    rfl
  · rw [w788933 v (mul_mem hx' hy'), w788933 v hx', w788933 v hy', ← map_mul]
    rfl

theorem w396434 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) (s : Finset ℕ)
    (g : ℕ → K) (hg : ∀ e ∈ s, v.val (g e) ≤ 1) : v040221 v (∑ e ∈ s, g e) = ∑ e ∈ s, v040221 v (g e) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (w782045 v (x := 0) (by simp)).2 (by simp)
  | insert e s he ih =>
    rw [Finset.sum_insert he, Finset.sum_insert he]
    have hs : v.val (∑ i ∈ s, g i) ≤ 1 := Valuation.map_sum_le _ fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [(w568104 v (hg e (Finset.mem_insert_self e s)) hs).1,
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

theorem w099163 {k K ι' : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) (p : K → Prop) (n : ℕ)
    (hp : ∀ f : Fin (n + 1) → K, (∀ i, p (f i)) → ¬ AlgebraicIndependent k f) (a : K) (ha : p a) (hao : v.v121985 a ≠ 0)
    (r : ι' → K) (hr : ∀ i, v.w961495 (r i) 0) (w592256 : (n : Cardinal) ≤ v159054 k (Set.range fun i => v040221 v (r i)))
    (σ : K) (hσ : v.val σ = 1) (hy : ∀ i, p (r i / σ)) (E : Finset ℕ) (hE : E.Nonempty) (ψ : ℕ → K)
    (hψ : ∀ e ∈ E, p (ψ e) ∧ v.val (ψ e) = 1) (hs : v.val (∑ e ∈ E, ψ e * σ ^ e) < 1) : False := by
  classical
  have hyv : ∀ i, v.val (r i / σ) ≤ 1 := fun i => by
    rw [map_div₀, hσ, div_one]; exact v.w000389.1 (hr i)
  have w732630 : σ ≠ 0 := by
    intro h
    rw [h, map_zero] at hσ
    exact zero_ne_one hσ
  have w462571 : ∀ e : ℕ, v.val (σ ^ e) = 1 := fun e => by rw [map_pow, hσ, one_pow]
  have w184620 : ∀ e : ℕ, v040221 v (σ ^ e) = v040221 v σ ^ e := by
    intro e
    induction e with
    | zero =>
      have h1 := (w568104 v (x := 1) (y := 1) (by simp) (by simp)).2
      simp only [mul_one, pow_zero] at h1 ⊢
      have h0 : v040221 v (1 : K) ≠ 0 := by
        rw [Ne, w782045 v (by simp)]; simp
      exact (mul_eq_left₀ h0).mp h1.symm
    | succ e ih => rw [pow_succ, (w568104 v (w462571 e).le hσ.le).2, ih, pow_succ]
  set G : Set (v949032 v) := Set.range (fun i => v040221 v (r i / σ)) ∪ (fun e => v040221 v (ψ e)) '' (E : Set ℕ) with hG
  set ρ := v040221 v σ with w782590
  have w179710 : ∀ e ∈ E, v040221 v (ψ e) ∈ Algebra.adjoin k G := fun e he =>
    Algebra.subset_adjoin (Set.mem_union_right _ ⟨e, he, rfl⟩)
  have hρ : IsAlgebraic (Algebra.adjoin k G) ρ := by
    obtain ⟨e0, he0⟩ := hE
    let c : ℕ → Algebra.adjoin k G := fun e => if h : e ∈ E then ⟨v040221 v (ψ e), w179710 e h⟩ else 0
    refine ⟨∑ e ∈ E, Polynomial.C (c e) * Polynomial.X ^ e, ?_, ?_⟩
    · intro hQ
      have h1 := congrArg (fun q => Polynomial.coeff q e0) hQ
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h1
      simp only [Finset.sum_ite_eq, he0, ↓reduceIte] at h1
      have h2 : v040221 v (ψ e0) = 0 := by
        have := congrArg Subtype.val h1
        simpa [c, he0] using this
      rw [w782045 v (hψ e0 he0).2.le, (hψ e0 he0).2] at h2
      exact lt_irrefl _ h2
    · have hsum : v040221 v (∑ e ∈ E, ψ e * σ ^ e) = 0 :=
        (w782045 v hs.le).2 hs
      rw [w396434 v E _ (fun e he => by rw [map_mul, (hψ e he).2, w462571, one_mul])] at hsum
      rw [← hsum, map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        (w568104 v (hψ e he).2.le (w462571 e).le).2, w184620]
      simp [c, he, ρ]
  set w669257 : Set (v949032 v) := Set.range fun i => v040221 v (r i) with w918735
  have w221876 : ∀ x ∈ w669257, IsAlgebraic (Algebra.adjoin k G) x := by
    rintro _ ⟨i, rfl⟩
    have hri : v040221 v (r i) = v040221 v (r i / σ) * ρ := by
      rw [w782590, ← (w568104 v (hyv i) hσ.le).2, div_mul_cancel₀ _ w732630]
    have w660186 : v040221 v (r i) ∈ Algebra.adjoin k (insert ρ G) := by
      rw [hri]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_union_left _ ⟨i, rfl⟩)))
        (Algebra.subset_adjoin (Set.mem_insert _ _))
    have h1 : IsAlgebraic (Algebra.adjoin k (insert ρ G)) (v040221 v (r i)) :=
      isAlgebraic_algebraMap (⟨_, w660186⟩ : Algebra.adjoin k (insert ρ G))
    refine h1.adjoin_of_forall_isAlgebraic ?_
    rintro x ⟨hx, w895189⟩
    rcases hx with rfl | hx
    · exact hρ
    · exact absurd hx w895189
  have hfR : FaithfulSMul k (v949032 v) := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k (v949032 v)).injective
  have w524057 : FaithfulSMul k (IntermediateField.adjoin k w669257) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k (IntermediateField.adjoin k w669257)).injective
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis k (IntermediateField.adjoin k w669257)
  have w872332 : Cardinal.mk (Fin n) ≤ Cardinal.mk b := by
    rw [hb.cardinalMk_eq_trdeg, Cardinal.mk_fin]
    exact w592256
  obtain ⟨emb⟩ := w872332
  let z : Fin n → v949032 v := fun i => ((emb i : b) : IntermediateField.adjoin k w669257)
  have w752738 : AlgebraicIndependent k z :=
    (hb.1.comp emb emb.injective).map' (f := (IntermediateField.adjoin k w669257).val) (IntermediateField.adjoin k w669257).val.injective
  have w902491 : ∀ i, IsAlgebraic (Algebra.adjoin k G) (z i) := by
    intro i
    have h1 : IsAlgebraic (IntermediateField.adjoin k w669257) (z i) :=
      isAlgebraic_algebraMap ((emb i : b) : IntermediateField.adjoin k w669257)
    rw [IntermediateField.isAlgebraic_adjoin_iff] at h1
    exact h1.adjoin_of_forall_isAlgebraic fun x hx => w221876 x hx.1
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid k (v949032 v)).exists_isBasis G
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hB
  have w347809 : (AlgebraicIndependent.matroid k (v949032 v)).IsBasis B (G ∪ Set.range z) := by
    refine AlgebraicIndependent.matroid_isBasis_iff.2 ⟨hB.1, hB.2.1.trans Set.subset_union_left, ?_⟩
    rintro x (hx | ⟨i, rfl⟩)
    · exact hB.2.2 x hx
    · exact (w902491 i).adjoin_of_forall_isAlgebraic fun x hx => hB.2.2 x hx.1
  have w512847 : (AlgebraicIndependent.matroid k (v949032 v)).Indep (Set.range z) :=
    AlgebraicIndependent.matroid_indep_iff.2 w752738.to_subtype_range
  have hcard := w512847.cardinalMk_le_isBasis w347809 Set.subset_union_right
  rw [Cardinal.mk_range_eq z w752738.injective] at hcard
  obtain ⟨w576080⟩ := hcard
  have hlift : ∀ g ∈ G, ∃ w, p w ∧ v.w961495 w 0 ∧ v040221 v w = g := by
    rintro g (⟨i, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨_, hy i, v.w000389.2 (hyv i), rfl⟩
    · exact ⟨_, (hψ e he).1, v.w000389.2 (hψ e he).2.le, rfl⟩
  choose w hwp w416062 w360461 using fun i : Fin n => hlift _ (hB.2.1 (w576080 i).2)
  have hres : AlgebraicIndependent k fun i => v040221 v (w i) := by
    have : (fun i => v040221 v (w i)) = (fun x : B => (x : v949032 v)) ∘ w576080 := funext fun i => w360461 i
    rw [this]
    exact hB.1.comp w576080 w576080.injective
  refine hp _ ?_ (w133239 v n w w416062 hres a hao)
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using ha
  · simpa using hwp j

theorem w924246 {g : Ω} {e : ℤ} (h : T.w830580 u g e) : g ∈ T.w284578 u := by
  have h0 : T.s u 0 ≠ 0 := (T.v469795 u).1.ne_zero 0
  have h1 : g / T.s u 0 ^ e ∈ T.w284578 u := T.w243623 u h
  have h2 : T.s u 0 ^ e ∈ T.w284578 u := zpow_mem (T.w250482 u 0) e
  have h3 : g = g / T.s u 0 ^ e * T.s u 0 ^ e := by
    rw [div_mul_cancel₀]
    exact zpow_ne_zero e h0
  rw [h3]
  exact mul_mem h1 h2

theorem w837766 (x : T.w284578 u) (hx : IsIntegral (Algebra.adjoin w687479 (Set.range (T.w785456 u))) x) :
    T.Int u (x : Ω) := by
  have w428092 : (Algebra.adjoin w687479 (Set.range (T.w785456 u))).map (T.w284578 u).val =
      Algebra.adjoin w687479 (Set.range (T.s u)) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  have hmem : ∀ y : Algebra.adjoin w687479 (Set.range (T.w785456 u)),
      ((y : T.w284578 u) : Ω) ∈ Algebra.adjoin w687479 (Set.range (T.s u)) := fun y =>
    w428092 ▸ Subalgebra.mem_map.2 ⟨y, y.2, rfl⟩
  let φ : Algebra.adjoin w687479 (Set.range (T.w785456 u)) →+* Algebra.adjoin w687479 (Set.range (T.s u)) :=
    { toFun := fun y => ⟨_, hmem y⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ (T.w284578 u).val.toRingHom rfl hx

theorem w725107 (a : Fin (T.t + 1)) : T.s u a ≠ 0 := (T.v469795 u).1.ne_zero a

theorem w795189 (a : Fin (T.t + 1)) : T.w830580 u (T.s u a) 1 := by
  have key : ∀ g ∈ Submodule.span w687479 (Set.range (T.w u)), g / T.s u 0 ∈ T.Φ u := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have := (T.w032591 (u := u) (isHomogeneous_X w687479 i)).1
      simpa [w830580] using this
    | zero => simp
    | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
    | smul c x _ hx =>
      rw [Algebra.smul_def, mul_div_assoc]
      exact mul_mem (IntermediateField.algebraMap_mem _ c) hx
  have := key _ (T.w973594 u a)
  simpa [w830580] using this

theorem w312222 {g : Ω} {e : ℤ} (h : T.w830580 u g e) (a : Fin (T.t + 1)) : g / T.s u a ^ e ∈ T.Φ u := by
  have h0 := T.w725107 (u := u) 0
  have ha := T.w725107 (u := u) a
  have h1 : T.s u a / T.s u 0 ∈ T.Φ u := by simpa [w830580] using T.w795189 (u := u) a
  have : g / T.s u a ^ e = (g / T.s u 0 ^ e) / (T.s u a / T.s u 0) ^ e := by
    rw [div_zpow]
    field_simp
  rw [this]
  exact div_mem h (zpow_mem h1 e)

theorem w479068 (f : Fin (T.t + 1) → T.w284578 u) (hf : ∀ i, (f i : Ω) ∈ T.Φ u) :
    ¬ AlgebraicIndependent w687479 f := by
  intro hind
  let g : Fin (T.t + 1) → T.Φ u := fun i => ⟨f i, hf i⟩
  have hg : AlgebraicIndependent w687479 g :=
    AlgebraicIndependent.of_comp (IntermediateField.inclusion (T.w243623 u)) (by exact hind)
  have := hg.cardinalMk_le_trdeg
  rw [T.w339920 u, Cardinal.mk_fin] at this
  norm_cast at this
  omega

theorem w681921 : ((T.t + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg w687479 (T.w284578 u) := by
  have hind : AlgebraicIndependent w687479 (T.w785456 u) :=
    AlgebraicIndependent.of_comp (T.w284578 u).val (by exact (T.v469795 u).1)
  simpa using hind.cardinalMk_le_trdeg

theorem w234659 {v : w877358 w687479 (T.w284578 u)} (w573381 : w764325 (T.w785456 u) v) :
    (T.t : Cardinal) ≤ v159054 w687479 (Set.range fun a => v040221 v (T.w785456 u a)) := by
  have h := w573381.2
  have h2 := T.w681921 (u := u)
  rw [← h] at h2
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (hlt.trans (Cardinal.natCast_lt_aleph0))
  rw [hm] at hlt h2
  norm_cast at hlt h2
  omega

theorem w455447 {v : w877358 w687479 (T.w284578 u)} (w573381 : w764325 (T.w785456 u) v) : ∃ a, v.val (T.w785456 u a) = 1 := by
  by_contra hno
  push Not at hno
  have hz : ∀ a, v040221 v (T.w785456 u a) = 0 := by
    intro a
    have hle : v.val (T.w785456 u a) ≤ 1 := v.w000389.1 (w573381.1 a)
    have hlt : v.val (T.w785456 u a) < 1 := lt_of_le_of_ne hle (hno a)
    have hmem : (T.w785456 u a) ∈ w770264 v := hle
    rw [v040221, dif_pos hmem]
    exact (IsLocalRing.residue_eq_zero_iff _).2 ((Valuation.mem_maximalIdeal_iff (v := v.val)).2 hlt)
  have w592256 := T.w234659 w573381
  have hbot : IntermediateField.adjoin w687479 (Set.range fun a => v040221 v (T.w785456 u a)) = ⊥ := by
    rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    show v040221 v (T.w785456 u a) ∈ ((⊥ : IntermediateField w687479 (v949032 v)) : Set (v949032 v))
    rw [hz a]
    exact zero_mem _
  have h0 : v159054 w687479 (Set.range fun a => v040221 v (T.w785456 u a)) = 0 := by
    unfold v159054
    rw [hbot]
    exact le_antisymm ((trdeg_le_of_injective (IntermediateField.botEquiv w687479 (v949032 v)).toAlgHom
      (IntermediateField.botEquiv w687479 (v949032 v)).injective).trans_eq trdeg_eq_zero) zero_le
  rw [h0] at w592256
  have := T.w162176
  norm_cast at w592256
  omega

theorem w271035 {v} (w573381 : T.w841992 u v) (c : ℕ →₀ Ω) (hc : ∀ e, T.w830580 u (c e) e) (x : T.w284578 u)
    (hx : (x : Ω) = c.sum (fun _ y => y)) (e : ℕ) : v.val ⟨c e, T.w924246 (hc e)⟩ ≤ v.val x := by
  classical
  by_contra hlt
  push Not at hlt
  let f : ℕ → T.w284578 u := fun e => ⟨c e, T.w924246 (hc e)⟩
  have hfe : ∀ e, ((f e : T.w284578 u) : Ω) = c e := fun e => rfl
  have hxs : x = ∑ e ∈ c.support, f e := by
    apply Subtype.ext
    rw [hx, Finsupp.sum]
    push_cast
    rfl
  change v.val x < v.val (f e) at hlt
  have w430718 : e ∈ c.support := by
    rw [Finsupp.mem_support_iff]
    intro h0
    have : f e = 0 := Subtype.ext (by simp [hfe, h0])
    rw [this, map_zero] at hlt
    exact not_lt_zero hlt
  obtain ⟨e0, he0, hmax⟩ := c.support.exists_max_image (fun e => v.val (f e)) ⟨e, w430718⟩
  have hxm : v.val x < v.val (f e0) := lt_of_lt_of_le hlt (hmax e w430718)
  have hm0 : v.val (f e0) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hxm)
  obtain ⟨a, ha⟩ := T.w455447 w573381.1
  have w732630 : T.w785456 u a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ha
    exact zero_ne_one ha
  have w029106 : f e0 ≠ 0 := by
    intro h0
    apply hm0
    rw [h0, map_zero]
  have w740422 : f e0 / T.w785456 u a ^ e0 ≠ 0 := div_ne_zero w029106 (pow_ne_zero _ w732630)
  have w419104 : v.val (f e0 / T.w785456 u a ^ e0) = v.val (f e0) := by
    rw [map_div₀, map_pow, ha, one_pow, div_one]
  obtain ⟨b, w942868, w476445⟩ := w573381.2
  refine w099163 v (fun y : T.w284578 u => (y : Ω) ∈ T.Φ u) T.t T.w479068 b w942868 w476445 (T.w785456 u)
    w573381.1.1 (T.w234659 w573381.1) (T.w785456 u a) ha ?_ (c.support.filter fun e' => v.val (f e') = v.val (f e0))
    ⟨e0, Finset.mem_filter.2 ⟨he0, rfl⟩⟩ (fun e' => f e' / (T.w785456 u a ^ e' * (f e0 / T.w785456 u a ^ e0))) ?_ ?_
  · intro i
    have q := T.w312222 (T.w795189 (u := u) i) a
    simpa [w785456] using q
  · intro e' w681963
    constructor
    · have w087246 := T.w312222 (hc e') a
      have w105579 := T.w312222 (hc e0) a
      rw [zpow_natCast] at w087246 w105579
      have : (((f e' / (T.w785456 u a ^ e' * (f e0 / T.w785456 u a ^ e0))) : T.w284578 u) : Ω) =
          (c e' / T.s u a ^ e') / (c e0 / T.s u a ^ e0) := by
        simp only [IntermediateField.coe_div, IntermediateField.coe_mul, IntermediateField.coe_pow, hfe, w785456]
        ring
      show _ ∈ T.Φ u
      rw [this]
      exact div_mem w087246 w105579
    · rw [map_div₀, map_mul, map_pow, ha, one_pow, one_mul, w419104, (Finset.mem_filter.1 w681963).2, div_self hm0]
  · have w220495 : ∀ e', f e' / (T.w785456 u a ^ e' * (f e0 / T.w785456 u a ^ e0)) * T.w785456 u a ^ e' =
        f e' / (f e0 / T.w785456 u a ^ e0) := by
      intro e'
      field_simp
    simp_rw [w220495]
    rw [← Finset.sum_div, map_div₀, w419104]
    have hsplit : ∑ e' ∈ c.support.filter (fun e' => v.val (f e') = v.val (f e0)), f e' =
        x - ∑ e' ∈ c.support.filter (fun e' => ¬ v.val (f e') = v.val (f e0)), f e' := by
      rw [hxs, ← Finset.sum_filter_add_sum_filter_not c.support (fun e' => v.val (f e') = v.val (f e0))]
      ring
    have w220781 : v.val (∑ e' ∈ c.support.filter (fun e' => ¬ v.val (f e') = v.val (f e0)), f e') < v.val (f e0) :=
      Valuation.map_sum_lt _ hm0 (fun e' w681963 => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 w681963
        exact lt_of_le_of_ne (hmax e' h1) h2)
    have w501449 : v.val (∑ e' ∈ c.support.filter (fun e' => v.val (f e') = v.val (f e0)), f e') < v.val (f e0) := by
      rw [hsplit]
      exact Valuation.map_sub_lt _ hxm w220781
    exact (div_lt_one₀ (zero_lt_iff.2 hm0)).2 w501449

theorem w346829 {v v'} (w573381 : T.w841992 u v) (hv' : T.w841992 u v') (h : v ≠ v') : ∃ (s : T.w284578 u) (e : ℕ), v.val s = 1 ∧
    v'.val s < 1 ∧ T.Int u s ∧ T.w830580 u s e := by
  have := T.w044436 u
  obtain ⟨x, hxi, hv1, w876626⟩ := w268319 (T.w785456 u) w573381.1 hv'.1 h
  obtain ⟨c, hcx, hc⟩ := T.w769798 x.2 (T.w837766 x hxi)
  have key : ∃ e, 1 ≤ v.val ⟨c e, T.w924246 (hc e).2⟩ := by
    by_contra w713276
    push Not at w713276
    have hsum : (x : T.w284578 u) = ∑ e ∈ c.support, (⟨c e, T.w924246 (hc e).2⟩ : T.w284578 u) := by
      apply Subtype.ext
      rw [hcx]
      simp [Finsupp.sum]
    have : v.val x < 1 := by
      rw [hsum]
      exact Valuation.map_sum_lt _ one_ne_zero (fun e _ => w713276 e)
    rw [hv1] at this
    exact lt_irrefl _ this
  obtain ⟨e, he⟩ := key
  refine ⟨⟨c e, T.w924246 (hc e).2⟩, e, le_antisymm ?_ he,
    lt_of_le_of_lt (T.w271035 hv' c (fun e => (hc e).2) x hcx e) w876626, (hc e).1, (hc e).2⟩
  rw [← hv1]
  exact T.w271035 w573381 c (fun e => (hc e).2) x hcx e
theorem w300470 (x y : Ω) (hx : x ∈ Submodule.span w687479 (Set.range (T.w u)))
    (hy : y ∈ Submodule.span w687479 (Set.range (T.w u))) (hy0 : y ≠ 0) : x / y ∈ T.Φ u := by
  have hw : ∃ j, T.w u j ≠ 0 := by
    by_contra h
    push Not at h
    apply hy0
    have h' : Set.range (T.w u) ⊆ ((⊥ : Submodule w687479 Ω) : Set Ω) := by
      rintro _ ⟨j, rfl⟩
      simp [h j]
    simpa using Submodule.span_le.2 h' hy
  obtain ⟨j, hj⟩ := hw
  have key : ∀ z ∈ Submodule.span w687479 (Set.range (T.w u)), z / T.w u j ∈ T.Φ u := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact subset_adjoin w687479 _ (Or.inl ⟨i, j, rfl⟩)
    | zero => simp
    | add a b _ _ ha hb => rw [add_div]; exact add_mem ha hb
    | smul c a _ ha => rw [Algebra.smul_def, mul_div_assoc]; exact mul_mem (IntermediateField.algebraMap_mem _ c) ha
  have e : x / y = (x / T.w u j) / (y / T.w u j) := by field_simp
  rw [e]
  exact div_mem (key x hx) (key y hy)

theorem w851741 {k K L Γ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [LinearOrderedCommGroupWithZero Γ] (φ : K →ₐ[k] L) (v : w877358 k K) (ν : Valuation L Γ)
    (h1 : ∀ c, ν (φ c) ≤ 1 ↔ v.val c ≤ 1) (h2 : ∀ a, ∃ c, ν a = ν (φ c)) :
    ∃ w : w877358 k L, (∀ a b, w.val a ≤ w.val b ↔ ν a ≤ ν b) ∧ ∀ c, w.val (φ c) = v.val c := by
  have hK : ∀ c c', ν (φ c) ≤ ν (φ c') ↔ v.val c ≤ v.val c' := by
    intro c c'
    by_cases hc' : c' = 0
    · subst hc'
      simp
    · have h0 : v.val c' ≠ 0 := by simpa using hc'
      have w918091 : ν (φ c') ≠ 0 := by simpa using hc'
      rw [← div_le_one₀ (zero_lt_iff.2 w918091), ← map_div₀ ν, ← map_div₀ φ, h1, map_div₀,
        div_le_one₀ (zero_lt_iff.2 h0)]
  obtain ⟨ch, hch⟩ : ∃ ch : L → K, ∀ a, ν a = ν (φ (ch a)) :=
    ⟨fun a => (h2 a).choose, fun a => (h2 a).choose_spec⟩
  have w472461 : ∀ a b, v.val (ch a) ≤ v.val (ch b) ↔ ν a ≤ ν b := by
    intro a b
    rw [hch a, hch b, hK]
  have heq : ∀ a b, ν a = ν b → v.val (ch a) = v.val (ch b) :=
    fun a b h => le_antisymm ((w472461 a b).2 h.le) ((w472461 b a).2 h.ge)
  have hφ : ∀ c, v.val (ch (φ c)) = v.val c :=
    fun c => le_antisymm ((hK _ _).1 (hch (φ c)).ge) ((hK _ _).1 (hch (φ c)).le)
  let val : Valuation L (WithZero (Multiplicative ℤ)) :=
    { toFun := fun a => v.val (ch a)
      map_zero' := by simpa using hφ 0
      map_one' := by simpa using hφ 1
      map_mul' := fun a b => by
        show v.val (ch (a * b)) = v.val (ch a) * v.val (ch b)
        rw [← map_mul v.val, ← hφ (ch a * ch b)]
        apply heq
        rw [map_mul φ, map_mul ν, map_mul ν, ← hch a, ← hch b]
      map_add_le_max' := fun a b => by
        show v.val (ch (a + b)) ≤ max (v.val (ch a)) (v.val (ch b))
        rcases le_total (ν a) (ν b) with h | h
        · rw [max_eq_right ((w472461 a b).2 h)]
          exact (w472461 _ _).2 ((ν.map_add a b).trans (max_eq_right h).le)
        · rw [max_eq_left ((w472461 b a).2 h)]
          exact (w472461 _ _).2 ((ν.map_add a b).trans (max_eq_left h).le) }
  refine ⟨⟨val, ?_, ?_⟩, fun a b => w472461 a b, fun c => hφ c⟩
  · intro n
    obtain ⟨c, rfl⟩ := v.surj n
    exact ⟨φ c, hφ c⟩
  · intro c hc
    show v.val (ch (algebraMap k L c)) = 1
    rw [← φ.commutes c, hφ]
    exact v.const c hc

theorem w242772 (v : w877358 w687479 (T.Φ u)) : ∃ w : w877358 w687479 (T.w284578 u), w070328 (inclusion (T.w243623 u)) w v 1 ∧
    (∀ a, w.w961495 (T.w785456 u a) 0) ∧ ∃ a, w.v121985 (T.w785456 u a) = 0 := by
  classical
  obtain ⟨w592256, hsup⟩ := T.w855353 u
  have hs0 : T.s u 0 ≠ 0 := w592256.ne_zero
  have hr : ∀ a, T.s u a / T.s u 0 ∈ T.Φ u :=
    fun a => T.w300470 _ _ (T.w973594 u a) (T.w973594 u 0) hs0
  let r : Fin (T.t + 1) → T.Φ u := fun a => ⟨_, hr a⟩
  have e1 : ∀ a, T.s u a = (r a : Ω) * T.s u 0 := fun a => by
    show T.s u a = T.s u a / T.s u 0 * T.s u 0
    rw [div_mul_cancel₀ _ hs0]
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun a => v.val (r a)) Finset.univ_nonempty
  have w877478 : r b ≠ 0 := by
    intro h
    have h1 := hb 0 (Finset.mem_univ _)
    have hr0 : r 0 = 1 := Subtype.ext (div_self hs0)
    simp [h, hr0] at h1
  have w816850 : (r b : Ω) ≠ 0 := fun h => w877478 (Subtype.ext h)
  have hsa : ∀ a, T.s u a = algebraMap (T.Φ u) Ω (r a / r b) * T.s u b := by
    intro a
    rw [e1 a, e1 b, map_div₀]
    show _ = (r a : Ω) / (r b : Ω) * ((r b : Ω) * T.s u 0)
    field_simp
  have w802162 : Transcendental (T.Φ u) (T.s u b) := by
    intro halg
    apply w592256
    rw [e1 b] at halg
    exact IsAlgebraic.of_mul (y := algebraMap (T.Φ u) Ω (r b))
      (mem_nonZeroDivisors_of_ne_zero w816850) (isAlgebraic_algebraMap _) halg
  have hind : AlgebraicIndependent (T.Φ u) (fun _ : Unit => T.s u b) :=
    algebraicIndependent_unique_type_iff.2 w802162
  obtain ⟨O, hO, hG⟩ := w776436 (w770264 v) (fun _ : Unit => T.s u b) hind
  have hmem : ∀ c : T.Φ u, O.valuation (algebraMap (T.Φ u) Ω c) ≤ 1 ↔ v.val c ≤ 1 := by
    intro c
    rw [ValuationSubring.valuation_le_one_iff, ← ValuationSubring.mem_comap, hO]
    exact Iff.rfl
  have w920755 : ∀ P : MvPolynomial Unit (T.Φ u), ∃ c : T.Φ u,
      O.valuation (aeval (fun _ : Unit => T.s u b) P) = O.valuation (algebraMap (T.Φ u) Ω c) := by
    intro P
    rcases P.support.eq_empty_or_nonempty with h | h
    · refine ⟨0, ?_⟩
      rw [MvPolynomial.support_eq_empty.1 h]
      simp
    · obtain ⟨α, -, hα⟩ := Finset.exists_mem_eq_sup _ h
        (fun α => O.valuation (algebraMap (T.Φ u) Ω (P.coeff α)))
      exact ⟨P.coeff α, by rw [hG, hα]⟩
  have hx1 : O.valuation (T.s u b) = 1 := by
    have := hG (MvPolynomial.X ())
    rw [MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X] at this
    simpa using this
  have w107972 : ∀ a : T.w284578 u, ∃ c : T.Φ u, O.valuation (a : Ω) = O.valuation (algebraMap (T.Φ u) Ω c) := by
    intro a
    have hF : T.w284578 u ≤ (adjoin (T.Φ u) (Set.range fun _ : Unit => T.s u b)).restrictScalars w687479 := by
      rw [← hsup]
      refine sup_le (fun z hz => ?_) ?_
      · exact (IntermediateField.mem_restrictScalars w687479).2
          ((adjoin (T.Φ u) (Set.range fun _ : Unit => T.s u b)).algebraMap_mem ⟨z, hz⟩)
      · rw [adjoin_simple_le_iff, IntermediateField.mem_restrictScalars]
        have e : T.s u 0 = algebraMap (T.Φ u) Ω (r b)⁻¹ * T.s u b := by
          rw [e1 b, map_inv₀, ← mul_assoc]
          show T.s u 0 = ((r b : Ω))⁻¹ * (r b : Ω) * T.s u 0
          rw [inv_mul_cancel₀ w816850, one_mul]
        rw [e]
        exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ ⟨(), rfl⟩)
    have ha := hF a.2
    rw [IntermediateField.mem_restrictScalars, mem_adjoin_iff_div,
      Algebra.adjoin_range_eq_range_aeval] at ha
    simp only [AlgHom.mem_range] at ha
    obtain ⟨_, ⟨P, rfl⟩, _, ⟨Q, rfl⟩, hpq⟩ := ha
    obtain ⟨cp, hp⟩ := w920755 P
    obtain ⟨w729349, hq⟩ := w920755 Q
    refine ⟨cp / w729349, ?_⟩
    rw [hpq, map_div₀, hp, hq, map_div₀ (algebraMap (T.Φ u) Ω), map_div₀ O.valuation]
  obtain ⟨w, hw, w667744⟩ := w851741 (inclusion (T.w243623 u)) v
    (O.valuation.comap (algebraMap (T.w284578 u) Ω)) (fun c => hmem c) (fun a => w107972 a)
  refine ⟨w, ⟨Nat.one_pos, fun c => ?_⟩, fun a => ?_, b, ?_⟩
  · simp [w877358.v121985, w667744]
  · rw [w877358.w000389, ← map_one w.val, hw]
    show O.valuation (T.s u a) ≤ O.valuation 1
    rw [hsa a, map_mul, hx1, mul_one, map_one, hmem, map_div₀,
      div_le_one₀ (zero_lt_iff.2 (by simpa using w877478))]
    exact hb a (Finset.mem_univ _)
  · have hν : (O.valuation.comap (algebraMap (T.w284578 u) Ω)) (T.w785456 u b) =
        (O.valuation.comap (algebraMap (T.w284578 u) Ω)) 1 := by
      show O.valuation (T.s u b) = O.valuation 1
      rw [hx1, map_one]
    have h : w.val (T.w785456 u b) = 1 := by
      rw [← map_one w.val]
      exact le_antisymm ((hw _ _).2 hν.le) ((hw _ _).2 hν.ge)
    simp [w877358.v121985, h]
theorem w994176 {σ : Type} [Fintype σ] (Ω : Type) [Field Ω] [Algebra w687479 Ω] (D : Derivation w687479 Ω Ω)
    (y : σ → Ω) (P : MvPolynomial σ w687479) : D (aeval y P) = ∑ j, aeval y (pderiv j P) * D (y j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_algebraMap]
  | add p q hp hq => simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add, aeval_X, pderiv_X, add_mul,
      Finset.sum_add_distrib, Pi.single_apply]
    simp [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc, add_comm]

theorem w931399 {σ : Type} [Fintype σ] (Ω : Type) [Field Ω] [Algebra w687479 Ω] (D : Derivation w687479 Ω Ω)
    (y : σ → Ω) (t : Ω) (q : Polynomial (MvPolynomial σ w687479)) :
    D ((q.map (aeval y).toRingHom).eval t) = (q.derivative.map (aeval y).toRingHom).eval t * D t +
      ∑ j, (∑ k ∈ Finset.range (q.natDegree + 1), aeval y (pderiv j (q.coeff k)) * t ^ k) * D (y j) := by
  classical
  have hN : (q.map (aeval y).toRingHom).natDegree < q.natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_map_le)
  rw [← Polynomial.derivative_map, Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) _ hN,
    Polynomial.eval_eq_sum_range' hN, map_sum]
  simp only [Derivation.leibniz, Derivation.leibniz_pow, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    w994176, smul_eq_mul, nsmul_eq_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring

theorem w740476 (S : w911996 w687479) (i : S.ι) (χ : Polynomial (MvPolynomial S.ι w687479))
    (hχ : ∀ j, (bind₁ S.F (χ.coeff j)).IsHomogeneous (χ.natDegree - j)) (k : ℕ) :
    (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) (Polynomial.derivative^[k] χ)).IsHomogeneous (χ.natDegree - k) := by
  classical
  rw [Polynomial.eval₂_eq_sum_range]
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  rw [Polynomial.coeff_iterate_derivative]
  by_cases hj : j + k ≤ χ.natDegree
  · have h1 : (bind₁ S.F ((j + k).descFactorial k • χ.coeff (j + k))).IsHomogeneous (χ.natDegree - (j + k)) := by
      rw [map_nsmul]
      have := (mem_homogeneousSubmodule _ _).mpr (hχ (j + k))
      exact (mem_homogeneousSubmodule _ _).mp (nsmul_mem this _)
    have h2 := h1.mul (isHomogeneous_X_pow i j)
    have h3 : χ.natDegree - (j + k) + j = χ.natDegree - k := by omega
    rw [h3] at h2
    simpa using h2
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [isHomogeneous_zero]

theorem w884415 (Ω : Type) [Field Ω] [Algebra w687479 Ω] (O : ValuationSubring Ω)
    (E : IntermediateField w687479 Ω) (v : w877358 w687479 E) (w573381 : O.comap (algebraMap E Ω) = w770264 v) (x y : E) :
    O.valuation (x : Ω) ≤ O.valuation (y : Ω) ↔ v.val x ≤ v.val y := by
  have h1 : (O.valuation.comap (algebraMap E Ω)).IsEquiv v.val := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro z
    have : z ∈ O.comap (algebraMap E Ω) ↔ z ∈ w770264 v := by rw [w573381]
    rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]
    exact this
  exact h1 x y

theorem w260884 (Ω : Type) [Field Ω] [Algebra w687479 Ω] (O : ValuationSubring Ω)
    (E : IntermediateField w687479 Ω) (v : w877358 w687479 E) (w573381 : O.comap (algebraMap E Ω) = w770264 v) (x y : E)
    (h : O.valuation (x : Ω) = O.valuation (y : Ω)) : v.val x = v.val y :=
  le_antisymm ((w884415 Ω O E v w573381 x y).1 h.le) ((w884415 Ω O E v w573381 y x).1 h.ge)

theorem w267891 (Ω : Type) [Field Ω] [Algebra w687479 Ω] (O : ValuationSubring Ω) (E E' : IntermediateField w687479 Ω)
    (hle : E ≤ E') (v : w877358 w687479 E) (w573381 : O.comap (algebraMap E Ω) = w770264 v) (h : w972657 O E' E) :
    ∃ v' : w877358 w687479 E', O.comap (algebraMap E' Ω) = w770264 v' := by
  have hb : ∀ a : E', ∃ b : E, O.valuation (a : Ω) = O.valuation (b : Ω) := by
    intro a
    obtain ⟨b, w639603, hb⟩ := h a a.2
    exact ⟨⟨b, w639603⟩, hb⟩
  choose b hb using hb
  have K := w884415 Ω O E v w573381
  have K' := w260884 Ω O E v w573381
  let val' : Valuation E' (WithZero (Multiplicative ℤ)) :=
    { toFun := fun a => v.val (b a)
      map_zero' := by
        show v.val (b 0) = 0
        rw [K' (b 0) 0 (by rw [← hb]; simp)]; simp
      map_one' := by
        show v.val (b 1) = 1
        rw [K' (b 1) 1 (by rw [← hb]; simp)]; simp
      map_mul' := by
        intro x y
        show v.val (b (x * y)) = v.val (b x) * v.val (b y)
        rw [← map_mul]
        apply K'
        rw [← hb]
        push_cast
        rw [map_mul, map_mul, hb, hb]
      map_add_le_max' := by
        intro x y
        show v.val (b (x + y)) ≤ max (v.val (b x)) (v.val (b y))
        have hxy : O.valuation ((b (x + y) : E) : Ω) ≤ max (O.valuation ((b x : E) : Ω)) (O.valuation ((b y : E) : Ω)) := by
          rw [← hb, ← hb, ← hb]
          push_cast
          exact O.valuation.map_add _ _
        rcases le_total (O.valuation ((b x : E) : Ω)) (O.valuation ((b y : E) : Ω)) with hl | hl
        · rw [max_eq_right hl] at hxy
          exact ((K _ _).1 hxy).trans (le_max_right _ _)
        · rw [max_eq_left hl] at hxy
          exact ((K _ _).1 hxy).trans (le_max_left _ _) }
  refine ⟨⟨val', ?_, ?_⟩, ?_⟩
  · intro z
    obtain ⟨c, hc⟩ := v.surj z
    refine ⟨⟨c, hle c.2⟩, ?_⟩
    show v.val (b ⟨c, hle c.2⟩) = z
    rw [← hc]
    apply K'
    rw [← hb]
  · intro c hc
    show v.val (b (algebraMap w687479 E' c)) = 1
    rw [K' _ (algebraMap w687479 E c) (by rw [← hb]; rfl)]
    exact v.const c hc
  · ext a
    rw [ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff]
    show O.valuation (a : Ω) ≤ 1 ↔ v.val (b a) ≤ 1
    rw [hb, ← map_one v.val, ← K]
    simp

theorem w843412 (Ω : Type) [Field Ω] (V : ValuationSubring Ω) (g : Ω) (hg : IsIntegral V g) : g ∈ V := by
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp hg
  rw [← hx]; exact x.2

theorem w360531 (Ω : Type) [Field Ω] (R : Type) [CommRing R] [Algebra R Ω] (g : Ω)
    (hg : g ∈ Algebra.adjoin R {g⁻¹}) : IsIntegral R g := by
  by_cases h0 : g = 0
  · rw [h0]; exact isIntegral_zero
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
  obtain ⟨p, hp⟩ := hg
  let _ : Invertible g⁻¹ := invertibleOfNonzero (inv_ne_zero h0)
  have key := Polynomial.eval₂_reflect_mul_pow (algebraMap R Ω) g⁻¹ p.natDegree p le_rfl
  have hinv : (⅟ g⁻¹ : Ω) = g := by rw [invOf_eq_inv, inv_inv]
  rw [hinv] at key
  refine ⟨Polynomial.X ^ (p.natDegree + 1) - p.reflect p.natDegree, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    calc (p.reflect p.natDegree).degree ≤ ((p.reflect p.natDegree).natDegree : WithBot ℕ) :=
          Polynomial.degree_le_natDegree
      _ < ((p.natDegree + 1 : ℕ) : WithBot ℕ) := by
          have := (Polynomial.natDegree_reflect_le (N := p.natDegree) (p := p))
          exact_mod_cast (by omega)
  · have hp' : Polynomial.eval₂ (algebraMap R Ω) g⁻¹ p = g := by
      simpa [Polynomial.aeval_def] using hp
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, sub_eq_zero]
    have h2 : Polynomial.eval₂ (algebraMap R Ω) g (p.reflect p.natDegree) = g * g ^ p.natDegree := by
      rw [hp'] at key
      calc Polynomial.eval₂ (algebraMap R Ω) g (p.reflect p.natDegree)
          = Polynomial.eval₂ (algebraMap R Ω) g (p.reflect p.natDegree) * (g⁻¹ ^ p.natDegree * g ^ p.natDegree) := by
            rw [← mul_pow, inv_mul_cancel₀ h0, one_pow, mul_one]
        _ = (Polynomial.eval₂ (algebraMap R Ω) g (p.reflect p.natDegree) * g⁻¹ ^ p.natDegree) * g ^ p.natDegree := by
            ring
        _ = g * g ^ p.natDegree := by rw [key]
    rw [h2, pow_succ, mul_comm]

theorem w240641 (S : w911996 w687479) (Ω : Type) [Field Ω] [Algebra w687479 Ω] (y : S.ι → Ω) (hy : S.w662836 y)
    (O : ValuationSubring Ω) (hO : Over w687479 O) (hinl : ∀ i, y (Sum.inl i) ∈ O) (j : Fin S.M) :
    y (Sum.inr j) ∈ O := by
  obtain ⟨χ, hm, hχ⟩ := S.integral j
  have h0 := hy hχ
  rw [w001567, RingHom.mem_ker] at h0
  let ψ : MvPolynomial (Fin S.n) w687479 →+* O :=
    MvPolynomial.eval₂Hom ((algebraMap w687479 Ω).codRestrict O hO) (fun i => ⟨y (Sum.inl i), hinl i⟩)
  have hcomp : (algebraMap O Ω).comp ψ =
      ((aeval y).toRingHom.comp (rename Sum.inl : MvPolynomial (Fin S.n) w687479 →ₐ[w687479] S.R).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ψ]
      rfl
    · intro i; simp [ψ]
  apply w843412 Ω O
  refine ⟨χ.map ψ, hm.map ψ, ?_⟩
  rw [Polynomial.eval₂_map, hcomp]
  have h1 := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) w687479 →ₐ[w687479] S.R).toRingHom
    (aeval y).toRingHom (X (Sum.inr j))
  have h2 : (aeval (R := w687479) y).toRingHom (X (Sum.inr j)) = y (Sum.inr j) := by simp
  rw [← h2]
  exact h1.symm.trans h0

theorem w539182 (S : w911996 w687479) (Ω : Type) [Field Ω] [Algebra w687479 Ω] (y : S.ι → Ω) (hy : S.w662836 y) (j : S.ι) :
    IsIntegral (Algebra.adjoin w687479 (Set.range (S.v987712 y))) (y j) := by
  set R := Algebra.adjoin w687479 (Set.range (S.v987712 y)) with hR
  by_contra hg
  have w586492 : y j ≠ 0 := fun h => hg (by rw [h]; exact isIntegral_zero)
  set B := Algebra.adjoin R {(y j)⁻¹} with hB
  have hgB : y j ∉ B := fun h => hg (w360531 Ω R (y j) h)
  let w053045 : Subring Ω := B.toSubring
  let gi : w053045 := ⟨(y j)⁻¹, Algebra.subset_adjoin rfl⟩
  have w247376 : ¬ IsUnit gi := by
    intro hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    apply hgB
    have hb' : (y j)⁻¹ * (b : Ω) = 1 := congrArg Subtype.val hb
    have : (b : Ω) = y j := by
      field_simp at hb'
      exact hb'
    rw [← this]; exact b.2
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {gi}) (by rwa [Ne, Ideal.span_singleton_eq_top])
  let _ := Ideal.Quotient.field M
  let ξ : w053045 →+* AlgebraicClosure (w053045 ⧸ M) := (algebraMap (w053045 ⧸ M) (AlgebraicClosure (w053045 ⧸ M))).comp (Ideal.Quotient.mk M)
  obtain ⟨O, w868228, w005195, w474137, hz⟩ := w593874 w053045 ξ
  have w858256 : O.valuation (y j)⁻¹ < 1 := by
    have := (hz ⟨(y j)⁻¹, w868228 gi.2⟩).1 (by
      rw [w474137 gi]
      show algebraMap _ _ (Ideal.Quotient.mk M gi) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span rfl)), map_zero])
    exact this
  have w298347 : ∀ r ∈ R, r ∈ O := fun r hr => w868228 (Subalgebra.algebraMap_mem B (⟨r, hr⟩ : R))
  have hO : Over w687479 O := fun c => w298347 _ (Subalgebra.algebraMap_mem R c)
  have happ : ∀ i, S.v987712 y i ∈ O := fun i => w298347 _ (Algebra.subset_adjoin ⟨i, rfl⟩)
  have w937357 := S.pole Ω y O hO hy
  have hL : max 1 (w874281 O fun i => aeval y (S.F (Sum.inl i))) = 1 := by
    apply max_eq_left
    apply Finset.sup_le
    intro i _
    exact (O.valuation_le_one_iff _).2 (happ _)
  rw [hL] at w937357
  have hinl : ∀ i, y (Sum.inl i) ∈ O := by
    intro i
    have hmax : max 1 (w874281 O fun i => y (Sum.inl i)) ≤ 1 := by
      by_contra hc
      push Not at hc
      have h2 := one_lt_pow' hc (k := S.d) (by have := S.two_le; omega)
      rw [← w937357] at h2
      exact lt_irrefl _ h2
    have : O.valuation (y (Sum.inl i)) ≤ 1 :=
      le_trans (Finset.le_sup (f := fun i => O.valuation (y (Sum.inl i))) (Finset.mem_univ i))
        (le_trans (le_max_right _ _) hmax)
    exact (O.valuation_le_one_iff _).1 this
  have w264725 : ∀ k, y k ∈ O := by
    rintro (i | i)
    · exact hinl i
    · exact w240641 S Ω y hy O hO hinl i
  have w964395 : O.valuation (y j) ≤ 1 := (O.valuation_le_one_iff _).2 (w264725 j)
  have hmul : O.valuation (y j) * O.valuation (y j)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ w586492, map_one]
  have : O.valuation (y j) * O.valuation (y j)⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left' w964395) w858256
  rw [hmul] at this
  exact lt_irrefl _ this


theorem w777947 (S : w911996 w687479) (i : S.ι) : ∃ χ : Polynomial (MvPolynomial S.ι w687479), χ.Monic ∧
    Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ ∈ S.I := by
  have := S.prime
  let y₀ : S.ι → FractionRing (S.R ⧸ S.I) :=
    fun j => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X j))
  have w000881 : ∀ P : S.R, aeval y₀ P =
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I P) := by
    intro P
    have : (aeval y₀ : S.R →ₐ[w687479] FractionRing (S.R ⧸ S.I)) =
        (IsScalarTower.toAlgHom w687479 (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp
          (Ideal.Quotient.mkₐ w687479 S.I) := by
      ext j; simp [y₀]
    rw [this]; rfl
  have w441061 : ∀ P : S.R, aeval y₀ P = 0 ↔ P ∈ S.I := by
    intro P
    rw [w000881, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hon : S.w662836 y₀ := by
    intro P hP
    exact (w441061 P).2 hP
  obtain ⟨p, w527694, hp⟩ := w539182 S (FractionRing (S.R ⧸ S.I)) y₀ hon i
  set f : MvPolynomial S.ι w687479 →+* FractionRing (S.R ⧸ S.I) := (aeval (S.v987712 y₀)).toRingHom
  have hl : p.map (algebraMap (Algebra.adjoin w687479 (Set.range (S.v987712 y₀))) (FractionRing (S.R ⧸ S.I))) ∈
      Polynomial.lifts f := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    have h2 : ((p.coeff n : Algebra.adjoin w687479 (Set.range (S.v987712 y₀))) : FractionRing (S.R ⧸ S.I)) ∈
        (aeval (R := w687479) (S.v987712 y₀)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (p.coeff n).2
    obtain ⟨P, hP⟩ := h2
    exact ⟨P, by simpa [f] using hP⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (w527694.map _)
  refine ⟨q, hqm, (w441061 _).1 ?_⟩
  have hcomp : (aeval y₀).toRingHom.comp (bind₁ S.F).toRingHom = f := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [f]
    · intro j; simp [f, aeval_bind₁, w593071.v987712]
  have := Polynomial.hom_eval₂ q (bind₁ S.F).toRingHom (aeval y₀).toRingHom (X i)
  rw [hcomp] at this
  change (aeval y₀).toRingHom (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) q) = 0
  rw [this, ← Polynomial.eval_map, hq, Polynomial.eval_map]
  simpa [y₀] using hp

theorem w605427 {σ β : Type} (s : Finset β) (q : β → MvPolynomial σ w687479) (e : β → ℕ)
    (hq : ∀ b ∈ s, (q b).IsHomogeneous (e b)) (n : ℕ) :
    homogeneousComponent n (∑ b ∈ s, q b) = ∑ b ∈ s with e b = n, q b := by
  classical
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [homogeneousComponent_of_mem (hq b hb)]
  by_cases h : e b = n
  · simp [h]
  · simp [h, Ne.symm h]

theorem w560887 (S : w911996 w687479) (i : S.ι) (χ : Polynomial (MvPolynomial S.ι w687479)) (hm : χ.Monic)
    (hI : Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ ∈ S.I) : ∃ χ' : Polynomial (MvPolynomial S.ι w687479), χ'.Monic ∧
    (∀ j, (bind₁ S.F (χ'.coeff j)).IsHomogeneous (χ'.natDegree - j)) ∧
    Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ' ∈ S.I := by
  classical
  set m := χ.natDegree with w358442
  let c' : ℕ → MvPolynomial S.ι w687479 := fun k => ∑ b ∈ Finset.range ((χ.coeff k).totalDegree + 1) with S.d * b = m - k,
    homogeneousComponent b (χ.coeff k)
  let χ' : Polynomial (MvPolynomial S.ι w687479) := ∑ k ∈ Finset.range (m + 1), Polynomial.C (c' k) * Polynomial.X ^ k
  have hcoeff : ∀ j, χ'.coeff j = if j ≤ m then c' j else 0 := by
    intro j
    simp only [χ', Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range, Nat.lt_succ_iff]
  have w186593 : c' m = 1 := by
    have h1 : χ.coeff m = 1 := hm.coeff_natDegree
    simp only [c', h1]
    simp
    rw [Finset.filter_true_of_mem (by simp)]
    simp
  have hle : χ'.natDegree ≤ m :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.2 (fun N hN => by rw [hcoeff, if_neg (by omega)])
  have w672386 : χ'.coeff m = 1 := by rw [hcoeff, if_pos le_rfl, w186593]
  have w083233 : χ'.natDegree = m :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [w672386]; exact one_ne_zero)
  refine ⟨χ', Polynomial.monic_of_natDegree_le_of_coeff_eq_one m hle w672386, ?_, ?_⟩
  · intro j
    rw [w083233, hcoeff]
    split_ifs with hj
    · simp only [c', map_sum]
      apply IsHomogeneous.sum
      intro b hb
      rw [Finset.mem_filter] at hb
      rw [← hb.2]
      exact (homogeneousComponent_isHomogeneous b (χ.coeff j)).aeval S.F S.w169362
    · rw [map_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  · have key : Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ' =
        homogeneousComponent m (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ) := by
      rw [Polynomial.eval₂_eq_sum_range (p := χ)]
      simp only [χ', Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow, map_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have w815056 : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      conv_rhs => rw [← sum_homogeneousComponent (χ.coeff k), map_sum, Finset.sum_mul]
      rw [w605427 _ _ (fun b => S.d * b + k)]
      · simp only [c', map_sum, Finset.sum_mul]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext b
        simp only [Finset.mem_filter, Finset.mem_range]
        generalize S.d * b = z
        omega
      · intro b _
        exact ((homogeneousComponent_isHomogeneous b _).aeval S.F S.w169362).mul (isHomogeneous_X_pow i k)
    rw [key]
    exact S.hom _ hI m

theorem w925512 (S : w911996 w687479) (Ω : Type) [Field Ω] [Algebra w687479 Ω] (w : S.ι → Ω) (i : S.ι)
    (q : Polynomial (MvPolynomial S.ι w687479)) : aeval w (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) q) =
      (q.map (aeval (S.v987712 w)).toRingHom).eval (w i) := by
  simp [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, aeval_bind₁, w593071.v987712]
  rfl

theorem w425771 (Ω : Type) [Field Ω] [CharZero Ω] (p : Polynomial Ω) (hp : p.Monic) (θ : Ω)
    (h0 : p.eval θ = 0) : ∃ r, 1 ≤ r ∧ r ≤ p.natDegree ∧ (Polynomial.derivative^[r - 1] p).eval θ = 0 ∧
      (Polynomial.derivative^[r] p).eval θ ≠ 0 := by
  classical
  have hn : (Polynomial.derivative^[p.natDegree] p).eval θ ≠ 0 := by
    have hd : Polynomial.derivative^[p.natDegree] p = Polynomial.C ((p.natDegree.factorial : Ω)) := by
      rw [Polynomial.eq_C_of_natDegree_le_zero (p := Polynomial.derivative^[p.natDegree] p)
        (by simpa using Polynomial.natDegree_iterate_derivative p p.natDegree)]
      congr 1
      rw [Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, hp.coeff_natDegree,
        nsmul_eq_mul, mul_one]
    rw [hd, Polynomial.eval_C]
    exact_mod_cast Nat.factorial_ne_zero _
  have hex : ∃ k, (Polynomial.derivative^[k] p).eval θ ≠ 0 := ⟨_, hn⟩
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    exact this h0
  refine ⟨Nat.find hex, Nat.one_le_iff_ne_zero.2 hpos, Nat.find_le hn, ?_, Nat.find_spec hex⟩
  have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  simpa using this

theorem w625444 (Ω : Type) [Field Ω] [CharZero Ω] (p : Polynomial Ω) (hp : p.Monic) (k : ℕ)
    (hk : k ≤ p.natDegree) :
    (Polynomial.C ((p.natDegree.descFactorial k : Ω)⁻¹) * Polynomial.derivative^[k] p).Monic := by
  apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one (p.natDegree - k)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_iterate_derivative p k)
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel hk,
      hp.coeff_natDegree, nsmul_eq_mul, mul_one]
    have : (p.natDegree.descFactorial k : Ω) ≠ 0 := by
      have : p.natDegree.descFactorial k ≠ 0 := by
        rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
      exact_mod_cast this
    exact inv_mul_cancel₀ this

theorem w797425 (Ω : Type) [Field Ω] [Algebra w687479 Ω] (O : ValuationSubring Ω) {σ : Type} (w : σ → Ω)
    (hO : Over w687479 O) (hw : ∀ i, w i ∈ O) (P : MvPolynomial σ w687479) : aeval w P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using O.add_mem _ _ hp hq
  | mul_X p i hp => simpa using O.mul_mem _ _ hp (hw i)

theorem w972129 (Ω : Type) [Field Ω] [Algebra w687479 Ω] (O : ValuationSubring Ω) (hO : Over w687479 O) (c : w687479)
    (hc : c ≠ 0) : O.valuation (algebraMap w687479 Ω c) = 1 := by
  have h1 : O.valuation (algebraMap w687479 Ω c) ≤ 1 := (O.valuation_le_one_iff _).2 (hO c)
  have h2 : O.valuation (algebraMap w687479 Ω c⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (hO c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have w713276 : O.valuation (algebraMap w687479 Ω c) ≠ 0 := by simp [hc]
  refine le_antisymm h1 ?_
  calc (1 : O.ValueGroup) = O.valuation (algebraMap w687479 Ω c) * (O.valuation (algebraMap w687479 Ω c))⁻¹ :=
        (mul_inv_cancel₀ w713276).symm
    _ ≤ O.valuation (algebraMap w687479 Ω c) * 1 := mul_le_mul' le_rfl h2
    _ = _ := mul_one _

theorem w752430 (Ω : Type) [Field Ω] [Algebra w687479 Ω] {σ : Type} (y : σ → Ω) (c : MvPolynomial σ w687479) :
    aeval y c ∈ adjoin w687479 (Set.range y) := by
  apply IntermediateField.algebra_adjoin_le_adjoin w687479 (Set.range y)
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨c, rfl⟩

theorem w301203 (Ω : Type) [Field Ω] (O : ValuationSubring Ω) (A B C : Set Ω) (h₁ : w972657 O A B)
    (h₂ : w972657 O B C) : w972657 O A C := by
  intro a ha
  obtain ⟨b, hb, hab⟩ := h₁ a ha
  obtain ⟨c, hc, hbc⟩ := h₂ b hb
  exact ⟨c, hc, hab.trans hbc⟩

theorem w633194 (Ω : Type) [Field Ω] (O : ValuationSubring Ω) (A B C : Set Ω) (h : A ⊆ B)
    (h₂ : w972657 O B C) : w972657 O A C := fun a ha => h₂ a (h ha)

theorem w609639 (Ω : Type) [Field Ω] [Algebra w687479 Ω] (O : ValuationSubring Ω) (E : IntermediateField w687479 Ω)
    (v : w877358 w687479 E) (w573381 : O.comap (algebraMap E Ω) = w770264 v) {σ : Type} (w : σ → Ω)
    (w585416 : ∀ i, ∀ E' : IntermediateField w687479 Ω, E ≤ E' → ∀ v' : w877358 w687479 E',
      O.comap (algebraMap E' Ω) = w770264 v' → w972657 O (E' ⊔ w687479⟮w i⟯ : IntermediateField w687479 Ω) E')
    (s : Finset σ) : w972657 O (E ⊔ adjoin w687479 (w '' (s : Set σ)) : IntermediateField w687479 Ω) E := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine w633194 Ω O _ E E ?_ (fun a ha => ⟨a, ha, rfl⟩)
    exact sup_le le_rfl (adjoin_le_iff.2 (by simp))
  | insert i s hi ih =>
    obtain ⟨v', hv'⟩ := w267891 Ω O E (E ⊔ adjoin w687479 (w '' (s : Set σ))) le_sup_left v w573381 ih
    have h2 := w585416 i _ le_sup_left v' hv'
    refine w633194 Ω O _ _ E ?_ (w301203 Ω O _ _ _ h2 ih)
    refine sup_le (le_sup_left.trans le_sup_left) (adjoin_le_iff.2 ?_)
    rintro _ ⟨j, hj, rfl⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hj
    rcases hj with rfl | hj'
    · exact (le_sup_right : w687479⟮w j⟯ ≤ _) (mem_adjoin_simple_self w687479 (w j))
    · exact (le_sup_left : E ⊔ adjoin w687479 (w '' (s : Set σ)) ≤ _)
        ((le_sup_right : adjoin w687479 (w '' (s : Set σ)) ≤ _) (subset_adjoin w687479 _ ⟨j, hj', rfl⟩))

theorem w583567 (S : w911996 w687479) (χ : S.ι → Polynomial (MvPolynomial S.ι w687479)) (w295639 : ∀ i, (χ i).Monic)
    (hhom : ∀ i j, (bind₁ S.F ((χ i).coeff j)).IsHomogeneous ((χ i).natDegree - j))
    (hI : ∀ i, Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) (χ i) ∈ S.I)
    (Ω : Type) [Field Ω] [Algebra w687479 Ω] (w : S.ι → Ω) (hw : S.w662836 w) :
    ∃ (h : S.R) (e : ℕ) (N : Matrix S.ι S.ι S.R), e ≤ ∑ i, (χ i).natDegree ∧ h.IsHomogeneous e ∧ aeval w h ≠ 0 ∧
      (∀ (D : Derivation w687479 Ω Ω) (i), aeval w h * D (w i) = ∑ j, aeval w (N i j) * D (S.v987712 w j)) ∧
      ∀ (O : ValuationSubring Ω) (P) (E : IntermediateField w687479 Ω) (v : w877358 w687479 E),
        O.comap (algebraMap E Ω) = w770264 v → w082618 O w P → h ∉ P → S.w397363 (S.v987712 w) ≤ E →
        w972657 O (E ⊔ S.w397363 w : IntermediateField w687479 Ω) E := by
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap w687479 Ω).injective
  have hb : ∀ c : S.R, aeval w (bind₁ S.F c) = aeval (S.v987712 w) c := fun c => by
    rw [aeval_bind₁]; rfl
  have hp0 : ∀ i, ((χ i).map (aeval (S.v987712 w)).toRingHom).eval (w i) = 0 := by
    intro i
    rw [← w925512]
    exact RingHom.mem_ker.1 (hw (hI i))
  choose r hr1 w858070 hr0 w421475 using fun i => w425771 Ω _ ((w295639 i).map (aeval (S.v987712 w)).toRingHom) (w i) (hp0 i)
  have hH : ∀ i, aeval w (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) (Polynomial.derivative^[r i] (χ i))) =
      (Polynomial.derivative^[r i] ((χ i).map (aeval (S.v987712 w)).toRingHom)).eval (w i) := by
    intro i; rw [w925512, Polynomial.iterate_derivative_map]
  refine ⟨∏ i, Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) (Polynomial.derivative^[r i] (χ i)),
    ∑ i, ((χ i).natDegree - r i),
    fun i j => -(∏ l ∈ Finset.univ.erase i, Polynomial.eval₂ (bind₁ S.F).toRingHom (X l) (Polynomial.derivative^[r l] (χ l))) *
      ∑ k ∈ Finset.range ((Polynomial.derivative^[r i - 1] (χ i)).natDegree + 1),
        bind₁ S.F (pderiv j ((Polynomial.derivative^[r i - 1] (χ i)).coeff k)) * X i ^ k, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.sum_le_sum fun i _ => Nat.sub_le _ _
  · exact IsHomogeneous.prod _ _ _ fun i _ => w740476 S i (χ i) (hhom i) (r i)
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [hH]; exact w421475 i
  · intro D i
    have key := w931399 Ω D (S.v987712 w) (w i) (Polynomial.derivative^[r i - 1] (χ i))
    have w736210 : ((Polynomial.derivative^[r i - 1] (χ i)).map (aeval (S.v987712 w)).toRingHom).eval (w i) = 0 := by
      rw [← Polynomial.iterate_derivative_map]; exact hr0 i
    have hd : Polynomial.derivative (Polynomial.derivative^[r i - 1] (χ i)) = Polynomial.derivative^[r i] (χ i) := by
      rw [← Function.iterate_succ_apply' Polynomial.derivative, Nat.succ_eq_add_one, Nat.sub_add_cancel (hr1 i)]
    rw [w736210, map_zero, hd, ← w925512] at key
    rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [map_mul, map_neg, map_prod, map_sum, map_pow, aeval_X, hb]
    simp only [neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    linear_combination (-(∏ l ∈ Finset.univ.erase i, aeval w
      (Polynomial.eval₂ (bind₁ S.F).toRingHom (X l) (Polynomial.derivative^[r l] (χ l))))) * key
  · intro O P E v w573381 w829029 hP hE
    obtain ⟨hO, w322930, hPc⟩ := w829029
    have hmem : ∀ Q : S.R, aeval w Q ∈ O := w797425 Ω O w hO w322930
    have w573277 : ∀ i, O.valuation (aeval w
        (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) (Polynomial.derivative^[r i] (χ i)))) = 1 := by
      intro i
      have w446516 : O.valuation (aeval w (∏ l, Polynomial.eval₂ (bind₁ S.F).toRingHom (X l)
          (Polynomial.derivative^[r l] (χ l)))) = 1 :=
        le_antisymm ((O.valuation_le_one_iff _).2 (hmem _)) (not_lt.1 fun hlt => hP ((hPc _).2 hlt))
      rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul] at w446516
      have h1 := (O.valuation_le_one_iff _).2 (hmem (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i)
        (Polynomial.derivative^[r i] (χ i))))
      have h2 : O.valuation (∏ l ∈ Finset.univ.erase i, aeval w (Polynomial.eval₂ (bind₁ S.F).toRingHom (X l)
          (Polynomial.derivative^[r l] (χ l)))) ≤ 1 := by
        rw [← map_prod]; exact (O.valuation_le_one_iff _).2 (hmem _)
      refine le_antisymm h1 ?_
      calc (1 : O.ValueGroup) = _ := w446516.symm
        _ ≤ _ := mul_le_of_le_one_right' h2
    have w585416 : ∀ i, ∀ E' : IntermediateField w687479 Ω, E ≤ E' → ∀ v' : w877358 w687479 E',
        O.comap (algebraMap E' Ω) = w770264 v' → w972657 O (E' ⊔ w687479⟮w i⟯ : IntermediateField w687479 Ω) E' := by
      intro i E' w711157 v' hv'
      have w527694 : ((χ i).map (aeval (S.v987712 w)).toRingHom).Monic := (w295639 i).map _
      have hk : r i - 1 ≤ ((χ i).map (aeval (S.v987712 w)).toRingHom).natDegree := (Nat.sub_le _ _).trans (w858070 i)
      have hnz : ((((χ i).map (aeval (S.v987712 w)).toRingHom).natDegree.descFactorial (r i - 1) : ℕ) : w687479) ≠ 0 := by
        have : ((χ i).map (aeval (S.v987712 w)).toRingHom).natDegree.descFactorial (r i - 1) ≠ 0 := by
          rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
        exact_mod_cast this
      have hcast : ((((χ i).map (aeval (S.v987712 w)).toRingHom).natDegree.descFactorial (r i - 1) : Ω))⁻¹ =
          algebraMap w687479 Ω ((((χ i).map (aeval (S.v987712 w)).toRingHom).natDegree.descFactorial (r i - 1) : w687479))⁻¹ := by
        simp
      refine w565147 O E' v' hv' _ (w625444 Ω _ w527694 _ hk) ?_ ?_ ?_
      · intro n
        rw [Polynomial.coeff_C_mul, Polynomial.iterate_derivative_map, Polynomial.coeff_map]
        constructor
        · refine E'.mul_mem (E'.inv_mem (E'.natCast_mem _)) (w711157 (hE ?_))
          exact w752430 Ω (S.v987712 w) _
        · refine O.mul_mem _ _ ?_ ?_
          · rw [hcast]; exact hO _
          · have := hmem (bind₁ S.F ((Polynomial.derivative^[r i - 1] (χ i)).coeff n))
            rw [hb] at this; exact this
      · rw [Polynomial.eval_mul, Polynomial.eval_C, hr0 i, mul_zero]
      · rw [Polynomial.derivative_C_mul, ← Function.iterate_succ_apply' Polynomial.derivative, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (hr1 i), Polynomial.eval_mul, Polynomial.eval_C, map_mul, ← hH, w573277 i, mul_one, hcast]
        exact w972129 Ω O hO _ (inv_ne_zero hnz)
    refine w633194 Ω O _ _ E ?_ (w609639 Ω O E v w573381 w w585416 Finset.univ)
    intro a ha
    simpa [w593071.w397363, Set.image_univ] using ha

theorem w142762 (S : w911996 w687479) : ∃ c₀, ∀ (Ω : Type) [Field Ω] [Algebra w687479 Ω] (w : S.ι → Ω), S.w662836 w → w ≠ 0 →
    Hom (w001567 w687479 w) → ∃ (h : S.R) (e : ℕ) (N : Matrix S.ι S.ι S.R), e ≤ c₀ ∧ h.IsHomogeneous e ∧ aeval w h ≠ 0 ∧
      (∀ (D : Derivation w687479 Ω Ω) (i), aeval w h * D (w i) = ∑ j, aeval w (N i j) * D (S.v987712 w j)) ∧
      ∀ (O : ValuationSubring Ω) (P) (E : IntermediateField w687479 Ω) (v : w877358 w687479 E),
        O.comap (algebraMap E Ω) = w770264 v → w082618 O w P → h ∉ P → S.w397363 (S.v987712 w) ≤ E →
        w972657 O (E ⊔ S.w397363 w : IntermediateField w687479 Ω) E := by
  have hχ : ∀ i : S.ι, ∃ χ : Polynomial (MvPolynomial S.ι w687479), χ.Monic ∧
      (∀ j, (bind₁ S.F (χ.coeff j)).IsHomogeneous (χ.natDegree - j)) ∧
      Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ ∈ S.I := fun i => by
    obtain ⟨χ, hm, hI⟩ := w777947 S i
    exact w560887 S i χ hm hI
  choose χ w295639 hhom hI using hχ
  exact ⟨∑ i, (χ i).natDegree, fun Ω _ _ w hw _ _ => w583567 S χ w295639 hhom hI Ω w hw⟩

theorem v873229 (S : w911996 w687479) : ∃ c₀, ∀ (Ω : Type) [Field Ω] [Algebra w687479 Ω] (w : S.ι → Ω), S.w662836 w → w ≠ 0 →
    Hom (w001567 w687479 w) → ∃ (h : S.R) (e : ℕ) (N : Matrix S.ι S.ι S.R), e ≤ c₀ ∧ h.IsHomogeneous e ∧ aeval w h ≠ 0 ∧
      (∀ (D : Derivation w687479 Ω Ω) (i), aeval w h * D (w i) = ∑ j, aeval w (N i j) * D (S.v987712 w j)) ∧
      ∀ (O : ValuationSubring Ω) (P) (E : IntermediateField w687479 Ω) (v : w877358 w687479 E),
        O.comap (algebraMap E Ω) = w770264 v → w082618 O w P → h ∉ P → S.w397363 (S.v987712 w) ≤ E →
        w972657 O (E ⊔ S.w397363 w : IntermediateField w687479 Ω) E := w142762 S
end w436027
end
end w955610
