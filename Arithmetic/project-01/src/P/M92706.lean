import Mathlib
import P.M40362

set_option autoImplicit false
noncomputable section
namespace w675311.w992334
open Set TensorProduct

theorem w783857 {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] (a : K) (h : IsAlgebraic k a) :
    a ∈ (⊥ : IntermediateField k K) := by
  rw [IntermediateField.mem_bot]
  exact minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))

theorem v202846 (k F K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra k K] :
    IsDomain (F ⊗[k] K) := by
  obtain ⟨s, hz⟩ := exists_isTranscendenceBasis k K
  obtain ⟨M, _, _, _, y, hy⟩ : ∃ (M : Type) (_ : Field M) (_ : Algebra F M) (_ : IsAlgClosed M) (y : s → M),
      AlgebraicIndependent F y :=
    ⟨AlgebraicClosure (FractionRing (MvPolynomial s F)), inferInstance, inferInstance, inferInstance, _,
      (MvPolynomial.algebraicIndependent_X s F).map'
      (f := (IsScalarTower.toAlgHom F (FractionRing (MvPolynomial s F)) _).comp (IsScalarTower.toAlgHom F (MvPolynomial s F) _))
      ((algebraMap (FractionRing (MvPolynomial s F)) _).injective.comp (IsFractionRing.injective (MvPolynomial s F) _))⟩
  let _i : Algebra k M := ((algebraMap F M).comp (algebraMap k F)).toAlgebra
  have _i : IsScalarTower k F M := .of_algebraMap_eq fun _ => rfl
  have hy' : AlgebraicIndependent k y := hy.restrictScalars (algebraMap k F).injective
  let A := Algebra.adjoin k (range ((↑) : s → K))
  have _i : Algebra.IsAlgebraic A K := hz.isAlgebraic
  let g : A →ₐ[k] M := (MvPolynomial.aeval y).comp hz.1.aevalEquiv.symm.toAlgHom
  have gi : Function.Injective g := (algebraicIndependent_iff_injective_aeval.1 hy').comp hz.1.aevalEquiv.symm.injective
  let _i : Algebra A M := g.toRingHom.toAlgebra
  have _i : FaithfulSMul A M := (faithfulSMul_iff_algebraMap_injective A M).2 gi
  let w630743 : K →ₐ[A] M := IsAlgClosed.lift
  let j : K →ₐ[k] M := ⟨w630743.toRingHom, fun c => (w630743.commutes (algebraMap k A c)).trans (g.commutes c)⟩
  have e : j ∘ ((↑) : s → K) = y := funext fun i => by
    have h1 : (hz.1.aevalEquiv (MvPolynomial.X i) : K) = i := MvPolynomial.aeval_X _ _
    have h2 := w630743.commutes (hz.1.aevalEquiv (MvPolynomial.X i))
    have h3 : g (hz.1.aevalEquiv (MvPolynomial.X i)) = y i :=
      (congrArg (MvPolynomial.aeval y) (hz.1.aevalEquiv.symm_apply_apply _)).trans (MvPolynomial.aeval_X _ _)
    exact (congrArg w630743 h1.symm).trans (h2.trans h3)
  exact (w803620.w897264.w353679 (F := F) w783857 j hz (e ▸ hy)).isDomain (w803620.w897264.v665522 F j).toRingHom

open Polynomial in
theorem w225675 {R K E L : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Field E] [Field L] [CharZero K]
    [Algebra K E] [FiniteDimensional K E] [Algebra R L] [FaithfulSMul R L] (φ : K →+* R) (j : E →+* L)
    (hc : (algebraMap R L).comp φ = j.comp (algebraMap K E))
    (top : ∀ S : Subfield L, (∀ r, algebraMap R L r ∈ S) → (∀ e, j e ∈ S) → S = ⊤) (x : L) (hx : IsIntegral R x) :
    x ∈ Algebra.adjoin R (range j) := by
  obtain ⟨t, ht⟩ := Field.exists_primitive_element K E
  have w109547 : IsIntegral K t := .of_finite K t
  have w846300 : IsIntegral R (j t) := w109547.map_of_comp_eq φ j hc
  let F := FractionRing R
  let _i : Algebra F L := FractionRing.liftAlgebra R L
  have _i : IsScalarTower R F L := FractionRing.isScalarTower_liftAlgebra R L
  have w589363 : IsIntegral F (j t) := w846300.tower_top
  have hr : ∀ r, algebraMap R L r ∈ IntermediateField.adjoin F {j t} := fun r => by
    rw [IsScalarTower.algebraMap_apply R F L]; exact IntermediateField.algebraMap_mem _ _
  have h1 : IntermediateField.adjoin F {j t} = ⊤ := by
    apply IntermediateField.toSubfield_injective
    refine top _ hr fun e => ?_
    have he : e ∈ IntermediateField.adjoin K {t} := ht ▸ trivial
    refine IntermediateField.adjoin_induction K (p := fun e _ => j e ∈ IntermediateField.adjoin F {j t}) ?_ (fun c => ?_)
      (fun _ _ _ _ a b => by rw [map_add]; exact add_mem a b) (fun _ _ a => by rw [map_inv₀]; exact inv_mem a)
      (fun _ _ _ _ a b => by rw [map_mul]; exact mul_mem a b) he
    · rintro _ rfl; exact IntermediateField.subset_adjoin _ _ rfl
    · rw [show j (algebraMap K E c) = algebraMap R L (φ c) from (RingHom.congr_fun hc c).symm]; exact hr _
  have h2 : Algebra.adjoin F {j t} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic w589363.isAlgebraic, h1]; rfl
  have em := minpoly.isIntegrallyClosed_eq_field_fractions' F w846300
  obtain ⟨g, hg, gi⟩ := exists_derivative_mul_eq_and_isIntegral_coeff (R := R) (S := F) (B := L)
    (φ := (aeval (j t) : F[X] →ₐ[F] L).restrictScalars R) (f := minpoly F (j t)) (y := x)
    (fun y => by
      have : y ∈ Algebra.adjoin F {j t} := h2 ▸ trivial
      rw [Algebra.adjoin_singleton_eq_range_aeval] at this
      exact this)
    (minpoly.monic w589363) (fun i => by rw [em, coeff_map]; exact isIntegral_algebraMap)
    (minpoly.ker_aeval_eq_span_minpoly F (j t)) hx
  have w636601 : j t ∈ Algebra.adjoin R (range j) := Algebra.subset_adjoin ⟨t, rfl⟩
  have pm : ∀ h : R[X], aeval (j t) h ∈ Algebra.adjoin R (range j) := fun h =>
    Algebra.adjoin_mono (singleton_subset_iff.2 (mem_range_self t)) (aeval_mem_adjoin_singleton R (j t))
  have w656176 : aeval (j t) g ∈ Algebra.adjoin R (range j) := by
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (gi i)
    rw [← hr, algebraMap_smul]
    exact Subalgebra.smul_mem _ (pow_mem w636601 _) _
  have hG : aeval (j t) ((minpoly K t).map φ) = 0 := by
    rw [← map_aeval_eq_aeval_map hc, minpoly.aeval, map_zero]
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd w846300 hG
  have ne : aeval t (derivative (minpoly K t)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K t).aeval_derivative_ne_zero (minpoly.aeval K t)
  have e1 : j (aeval t (derivative (minpoly K t))) = aeval (j t) (derivative (minpoly F (j t))) * aeval (j t) h := by
    rw [map_aeval_eq_aeval_map hc, ← derivative_map, hh, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul,
      add_zero, em, derivative_map, aeval_map_algebraMap]
  have hg' : aeval (j t) (derivative (minpoly F (j t))) * x = aeval (j t) g := hg
  have e2 : x = j (aeval t (derivative (minpoly K t)))⁻¹ * (aeval (j t) h * aeval (j t) g) := by
    rw [← hg', ← mul_assoc (aeval (j t) h), mul_comm (aeval (j t) h), ← e1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ne, map_one,
      one_mul]
  rw [e2]
  exact mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (mul_mem (pm h) w656176)

variable {k F E L σ : Type} [Field k] [Field F] [Field E] [Field L] [Algebra k F] [Algebra k E] [Algebra F L] [Algebra k L]
  [IsScalarTower k F L]

theorem v704198 (j : E →ₐ[k] L) (h : (⊤ : IntermediateField k E).FG) (top : IntermediateField.adjoin F (range j) = ⊤) :
    (⊤ : IntermediateField F L).FG := by
  obtain ⟨T, hT⟩ := h
  have : IntermediateField.adjoin F (j '' T) = ⊤ := by
    refine top_unique (top ▸ IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨e, rfl⟩
    have he : e ∈ IntermediateField.adjoin k (T : Set E) := hT ▸ trivial
    refine IntermediateField.adjoin_induction k (p := fun e _ => j e ∈ IntermediateField.adjoin F (j '' T)) ?_ (fun c => ?_)
      (fun _ _ _ _ a b => by rw [map_add]; exact add_mem a b) (fun _ _ a => by rw [map_inv₀]; exact inv_mem a)
      (fun _ _ _ _ a b => by rw [map_mul]; exact mul_mem a b) he
    · exact fun x hx => IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
    · rw [j.commutes, IsScalarTower.algebraMap_apply k F L]; exact IntermediateField.algebraMap_mem _ _
  exact this ▸ IntermediateField.fg_adjoin_of_finite (T.finite_toSet.image _)

theorem fin {τ : σ → E} (h : (⊤ : IntermediateField k E).FG) (hz : IsTranscendenceBasis k τ) :
    FiniteDimensional (IntermediateField.adjoin k (range τ)) E := by
  obtain ⟨T, hT⟩ := h
  have _i := hz.isAlgebraic_field
  have h1 := IntermediateField.finiteDimensional_adjoin (K := IntermediateField.adjoin k (range τ)) (S := (T : Set E))
    fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  rw [IntermediateField.adjoin_eq_top_of_adjoin_eq_top k hT] at h1
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

open MvPolynomial nonZeroDivisors in
theorem v666667 [CharZero k] [Finite σ] (j : E →ₐ[k] L) {τ : σ → E} (h : (⊤ : IntermediateField k E).FG)
    (hz : IsTranscendenceBasis k τ) (w465623 : AlgebraicIndependent F (j ∘ τ)) (top : IntermediateField.adjoin F (range j) = ⊤)
    (x : L) (hx : ∀ O : ValuationSubring L, (∀ c, algebraMap F L c ∈ O) → range j ⊆ O → x ∈ O) :
    x ∈ Submodule.span F (range j) := by
  let m : MvPolynomial σ k →+* MvPolynomial σ F := map (algebraMap k F)
  have m768693 : Function.Injective m := map_injective _ (algebraMap k F).injective
  let M : Submonoid (MvPolynomial σ F) := (MvPolynomial σ k)⁰.map m
  have hM : M ≤ (MvPolynomial σ F)⁰ := map_le_nonZeroDivisors_of_injective m m768693 le_rfl
  let R := Localization M
  have _i : IsDomain R := IsLocalization.isDomain_localization hM
  have _i : IsIntegrallyClosed R := isIntegrallyClosed_of_isLocalization R M hM
  let g : MvPolynomial σ F →+* L := (aeval (j ∘ τ) : MvPolynomial σ F →ₐ[F] L).toRingHom
  have gi : Function.Injective g := algebraicIndependent_iff_injective_aeval.1 w465623
  have w656176 : ∀ a, g (m a) = j (aeval τ a) := fun a => by
    show aeval (j ∘ τ) (map (algebraMap k F) a) = _
    rw [aeval_map_algebraMap, comp_aeval_apply]; rfl
  have hu : ∀ y : M, IsUnit (g y) := fun y =>
    ((map_ne_zero_iff g gi).2 (nonZeroDivisors.ne_zero (hM y.2))).isUnit
  let _i : Algebra R L := (IsLocalization.lift (S := R) hu).toAlgebra
  have am : ∀ a, algebraMap R L (algebraMap (MvPolynomial σ F) R a) = g a := fun a => IsLocalization.lift_eq hu a
  have _i : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2
    ((IsLocalization.lift_injective_iff hu).2 fun a b => by rw [gi.eq_iff, (IsLocalization.injective R hM).eq_iff])
  let K := IntermediateField.adjoin k (range τ)
  have _i : FiniteDimensional K E := fin h hz
  have _i : CharZero K := algebraRat.charZero K
  let ψ : FractionRing (MvPolynomial σ k) →+* R := IsLocalization.map R m (M := (MvPolynomial σ k)⁰) (T := M) (Submonoid.le_comap_map _)
  let φ : K →+* R := ψ.comp hz.1.aevalEquivField.symm.toAlgHom.toRingHom
  have hc : (algebraMap R L).comp φ = j.toRingHom.comp (algebraMap K E) := by
    have : (algebraMap R L).comp ψ = (j.toRingHom.comp (algebraMap K E)).comp hz.1.aevalEquivField.toAlgHom.toRingHom :=
      IsLocalization.ringHom_ext (MvPolynomial σ k)⁰ (RingHom.ext fun a => by
        show algebraMap R L (ψ (algebraMap _ _ a)) = j (hz.1.aevalEquivField (algebraMap _ _ a) : E)
        rw [IsLocalization.map_eq, am, w656176, hz.1.aevalEquivField_algebraMap_apply_coe])
    refine RingHom.ext fun c => (RingHom.congr_fun this (hz.1.aevalEquivField.symm c)).trans ?_
    exact congrArg (fun y : K => j (y : E)) (hz.1.aevalEquivField.apply_symm_apply c)
  have cF : ∀ c, algebraMap F L c = algebraMap R L (algebraMap (MvPolynomial σ F) R (C c)) := fun c => by
    rw [am]; exact (aeval_C _ _).symm
  have w596062 : IsIntegral R x := by
    by_contra n
    have _i : IsIntegrallyClosedIn (integralClosure R L).toSubring L :=
      inferInstanceAs (IsIntegrallyClosedIn (integralClosure R L) L)
    obtain ⟨V, hV, hn⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure R L).toSubring)
      (x := x) n
    refine hn (hx V (fun c => hV ?_) ?_)
    · rw [cF]; exact isIntegral_algebraMap
    · rintro _ ⟨e, rfl⟩
      exact hV ((IsIntegral.of_finite K e).map_of_comp_eq φ j.toRingHom hc)
  have h1 := w225675 φ j.toRingHom hc (fun S a b => by
    have : IntermediateField.adjoin F (range j) ≤ S.toIntermediateField fun c => cF c ▸ a _ :=
      IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 b)
    exact top_unique fun y _ => this (top ▸ trivial)) x w596062
  have h2 : x ∈ Algebra.adjoin F (range j) := by
    refine Algebra.adjoin_induction (p := fun y _ => y ∈ Algebra.adjoin F (range j)) (fun y hy => Algebra.subset_adjoin hy)
      (fun r => ?_) (fun _ _ _ _ a b => add_mem a b) (fun _ _ _ _ a b => mul_mem a b) h1
    obtain ⟨⟨a, y, b, hb, rfl⟩, e⟩ := IsLocalization.surj M r
    have e1 := congrArg (algebraMap R L) e
    rw [map_mul, am, am] at e1
    have e2 : algebraMap R L r = g a * j (aeval τ b)⁻¹ := by
      rw [map_inv₀, ← w656176, ← e1]
      exact (mul_inv_cancel_right₀ (hu ⟨m b, b, hb, rfl⟩).ne_zero _).symm
    rw [e2]
    refine mul_mem (Algebra.adjoin_mono (range_comp_subset_range τ j) ?_) (Algebra.subset_adjoin ⟨_, rfl⟩)
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨a, rfl⟩
  have h3 : x ∈ Subalgebra.toSubmodule (Algebra.adjoin F (range j)) := h2
  rw [Algebra.adjoin_eq_span] at h3
  refine Submodule.span_mono ?_ h3
  exact (Submonoid.closure_le (S := MonoidHom.mrange j.toRingHom.toMonoidHom)).2 fun _ hy => hy

theorem w290733 [IsAlgClosed k] [CharZero k] (j : E →ₐ[k] L) (hi : Function.Injective (w803620.w897264.v665522 F j)) (O : ValuationSubring E)
    (hO : ∀ a : k, algebraMap k E a ∈ O) : ∃ O' : ValuationSubring L, (∀ c : F, algebraMap F L c ∈ O') ∧ (∀ x ∈ O, j x ∈ O') ∧
      ∀ (q : ℕ) (c : Fin q → F) (x : Fin q → E), LinearIndependent k c → ∑ i, c i • j (x i) ∈ O' → ∀ i, x i ∈ O := by
  let _i : Algebra k O := ((algebraMap k E).codRestrict O hO).toAlgebra
  have _i : IsScalarTower k O E := .of_algebraMap_eq fun _ => rfl
  let κ := IsLocalRing.ResidueField O
  have _i := v202846 k F κ
  let ρ : F ⊗[k] O →ₐ[F] F ⊗[k] κ := Algebra.TensorProduct.map (AlgHom.id F F) (IsScalarTower.toAlgHom k O κ)
  let ι : F ⊗[k] O →ₐ[F] F ⊗[k] E := Algebra.TensorProduct.map (AlgHom.id F F) (IsScalarTower.toAlgHom k O E)
  have w800453 : Function.Injective ι :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := F) (IsScalarTower.toAlgHom k O E).toLinearMap Subtype.val_injective
  let g : F ⊗[k] O →+* L := (w803620.w897264.v665522 F j).toRingHom.comp ι.toRingHom
  have gi : Function.Injective g := hi.comp w800453
  have gt : ∀ (c : F) (a : O), g (c ⊗ₜ a) = algebraMap F L c * j a := fun _ _ => rfl
  have w022064 : ∀ (c : F) (a : O), ρ (c ⊗ₜ a) = c ⊗ₜ IsLocalRing.residue O a := fun _ _ => rfl
  let P := RingHom.ker ρ.toRingHom
  have _i : P.IsPrime := RingHom.ker_isPrime _
  have hu : ∀ y : P.primeCompl, IsUnit (g y) := fun y =>
    ((map_ne_zero_iff g gi).2 fun (e : (y : F ⊗[k] O) = 0) => y.2 (by rw [e]; exact P.zero_mem)).isUnit
  obtain ⟨O', h, hl⟩ := IsLocalRing.exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime P) hu)
  have mem : ∀ s, g s ∈ O' := fun s => IsLocalization.lift_eq (S := Localization.AtPrime P) hu s ▸ h (algebraMap _ _ s)
  have un : ∀ s, IsUnit (⟨g s, mem s⟩ : O'.toSubring) ↔ s ∈ P.primeCompl := fun s => by
    rw [← IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P s,
      ← isUnit_map_iff ((IsLocalization.lift (S := Localization.AtPrime P) hu).codRestrict O'.toSubring h)]
    exact iff_of_eq (congrArg IsUnit (Subtype.ext (IsLocalization.lift_eq (S := Localization.AtPrime P) hu s).symm))
  refine ⟨O', fun c => ?_, fun x hx => ?_, fun q c x hc hs i => ?_⟩
  · have := mem (c ⊗ₜ 1)
    rwa [gt, OneMemClass.coe_one, map_one, mul_one] at this
  · have := mem (1 ⊗ₜ ⟨x, hx⟩)
    rwa [gt, map_one, one_mul] at this
  by_contra n
  have _i : Nonempty (Fin q) := ⟨i⟩
  obtain ⟨l, hm⟩ := Finite.exists_max fun i => O.valuation (x i)
  have h1 : 1 < O.valuation (x l) := (not_le.1 fun e => n ((O.valuation_le_one_iff _).1 e)).trans_le (hm i)
  have h0 : 0 < O.valuation (x l) := zero_lt_one.trans h1
  have x0 : x l ≠ 0 := fun e => by rw [e, map_zero] at h0; exact lt_irrefl _ h0
  have w573381 : O.valuation (x l)⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  let u : O := ⟨(x l)⁻¹, (O.valuation_le_one_iff _).1 w573381.le⟩
  let w : Fin q → O := fun i => ⟨x i * (x l)⁻¹, (O.valuation_le_one_iff _).1 (by
    rw [map_mul, map_inv₀]; exact (mul_inv_le_iff₀ h0).2 (by rw [one_mul]; exact hm i))⟩
  have wl : w l = 1 := Subtype.ext (mul_inv_cancel₀ x0)
  have w131407 : (∑ i, c i ⊗ₜ[k] w i) ∈ P.primeCompl := fun e => by
    have e1 : ρ (∑ i, c i ⊗ₜ[k] w i) = 0 := e
    obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : κ) ≠ 0)
    have e2 := congrArg (fun y => TensorProduct.rid k F (LinearMap.lTensor F μ y)) e1
    simp only [map_sum, w022064, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero] at e2
    have := Fintype.linearIndependent_iff.1 hc _ e2 l
    rw [wl, map_one, hμ] at this
    exact one_ne_zero this
  have w694113 : (⟨g (∑ i, c i ⊗ₜ[k] w i), mem _⟩ : O'.toSubring) = ⟨_, hs⟩ * ⟨g (1 ⊗ₜ u), mem _⟩ := Subtype.ext (by
    show g (∑ i, c i ⊗ₜ[k] w i) = (∑ i, c i • j (x i)) * g (1 ⊗ₜ u)
    rw [map_sum, Finset.sum_mul, gt, map_one, one_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gt, Algebra.smul_def, mul_assoc, ← map_mul])
  have h4 := (un _).1 (isUnit_of_mul_isUnit_right (w694113 ▸ (un _).2 w131407))
  refine h4 (show ρ (1 ⊗ₜ u) = 0 from ?_)
  rw [w022064, (IsLocalRing.residue_eq_zero_iff u).2 ((O.valuation_lt_one_iff u).2 w573381), tmul_zero]

end w675311.w992334
