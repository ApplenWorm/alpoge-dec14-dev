import P.M98524

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.w934757
open MvPolynomial Set Function
open Algebra (adjoin subset_adjoin adjoin_le)
variable {k A R κ : Type} [Field k] [CommRing A] [CommRing R]

theorem w128737 [CharZero k] {P : MvPolynomial κ k} (h : P ≠ 0) : ∃ c : κ → ℤ, eval (fun i => (c i : k)) P ≠ 0 :=
  by_contra fun n => h (funext_set (fun _ => range Int.cast) (fun _ => infinite_range_of_injective Int.cast_injective)
    fun x u => by
      choose c hc using fun i => u i trivial
      rw [← _root_.funext hc, map_zero]
      exact by_contra fun w => n ⟨c, w⟩)
theorem v418731 [IsDomain A] [IsIntegrallyClosed A] [CharZero A] [IsDomain R] [Algebra A R] [FaithfulSMul A R] [Fintype κ]
    (z : κ → R) (h : ∀ i, IsIntegral A (z i)) : ∃ c : κ → ℤ, ∀ i,
      Polynomial.aeval (∑ i, c i • z i) (minpoly A (∑ i, c i • z i)).derivative * z i ∈ adjoin A {∑ i, c i • z i} := by
  classical
  let E := FractionRing A
  let Ω := FractionRing R
  let := FractionRing.liftAlgebra A Ω
  have := FractionRing.isScalarTower_liftAlgebra A Ω
  have := charZero_of_injective_algebraMap (IsFractionRing.injective A E)
  let L := IntermediateField.adjoin E (range fun i => algebraMap R Ω (z i))
  have : FiniteDimensional E L := IntermediateField.finiteDimensional_adjoin
    (forall_mem_range.2 fun i => (h i).algebraMap.tower_top)
  let ζ : κ → L := fun i => ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  obtain ⟨c, hc⟩ := w128737 (P := ∏ q ∈ (Finset.univ : Finset (L →ₐ[E] AlgebraicClosure E)).offDiag,
    ∑ i, C (q.1 (ζ i) - q.2 (ζ i)) * X i) (Finset.prod_ne_zero_iff.2 fun q u e => (Finset.mem_offDiag.1 u).2.2
      (IntermediateField.adjoin_algHom_ext E (by
        rintro _ ⟨i, rfl⟩
        simpa [Pi.single_apply, sub_eq_zero] using congrArg (eval (Pi.single i 1)) e)))
  have t := Algebra.adjoin_eq_top_of_primitive_element (.of_finite E _)
    ((Field.primitive_element_iff_algHom_eq_of_eval' E (AlgebraicClosure E) (fun _ => IsAlgClosed.splits _)
      (∑ i, c i • ζ i)).2 fun f g e => by_contra fun n => hc (by
        rw [map_prod]
        refine Finset.prod_eq_zero (i := (f, g)) (by simpa using n) ?_
        simpa [mul_sub, sub_eq_zero, mul_comm] using e))
  refine ⟨c, fun i => ?_⟩
  have s : IsIntegral A (∑ i, c i • z i) := IsIntegral.sum _ fun i _ => (h i).zsmul _
  have e : L.val (∑ i, c i • ζ i) = algebraMap R Ω (∑ i, c i • z i) := by
    simp only [map_sum, map_zsmul]
    rfl
  generalize ∑ i, c i • ζ i = σ at t e
  generalize ∑ i, c i • z i = y at s e ⊢
  have m : minpoly E σ = (minpoly A y).map (algebraMap A E) := by
    rw [← minpoly.algHom_eq L.val L.val.injective, e, minpoly.isIntegrallyClosed_eq_field_fractions E Ω s]
  obtain ⟨g, g1, g2⟩ := exists_derivative_mul_eq_and_isIntegral_coeff (φ := (Polynomial.aeval (R := E) σ).restrictScalars A)
    (fun a => (Algebra.adjoin_singleton_eq_range_aeval E σ).le (t.ge trivial)) (minpoly.monic (.of_finite E σ))
    (fun j => by rw [m, Polynomial.coeff_map]; exact isIntegral_algebraMap) (minpoly.ker_aeval_eq_span_minpoly E σ)
    ((isIntegral_algHom_iff (L.val.restrictScalars A) L.val.injective (x := ζ i)).1 (h i).algebraMap)
  obtain ⟨g, rfl⟩ := (Polynomial.lifts_iff_coeff_lifts (f := algebraMap A E) g).2 fun j =>
    IsIntegrallyClosed.isIntegral_iff.1 (g2 j)
  have q : ∀ P : Polynomial A, L.val (Polynomial.aeval σ (P.map (algebraMap A E))) = algebraMap R Ω (Polynomial.aeval y P) :=
    fun P => by rw [← Polynomial.aeval_algHom_apply, e, Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply]
  refine (Algebra.adjoin_singleton_eq_range_aeval A y).ge ⟨g, IsFractionRing.injective R Ω ?_⟩
  rw [m, Polynomial.derivative_map] at g1
  rw [map_mul, ← q]
  exact (q g).symm.trans ((congrArg L.val g1).symm.trans (map_mul _ _ _))
theorem w420516 (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] : ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    ∀ V : ValuationSubring ℂ, V.valuation p < 1 → ∀ a ∈ K, V.valuation a < 1 → a / p ∈ V := by
  have : NumberField K := ⟨⟩
  refine ⟨(NumberField.discr K).natAbs, Int.natAbs_pos.2 (NumberField.discr_ne_zero K), fun p hp n V v a u w => ?_⟩
  obtain ⟨j, hj⟩ := v236714 (α := algebraMap V ℂ) Subtype.val_injective
    ((algebraMap K ℂ).comp (algebraMap (NumberField.RingOfIntegers K) K)) fun b =>
      IsIntegrallyClosed.isIntegral_iff.1 (b.isIntegral_coe.algebraMap (B := ℂ)).tower_top
  let P := (IsLocalRing.maximalIdeal V).comap j
  have pp := Nat.prime_iff_prime_int.1 hp
  have m : ((p : ℤ) : NumberField.RingOfIntegers K) ∈ P := (V.valuation_lt_one_iff _).2 (by simpa using v)
  have := (Ideal.span_singleton_prime pp.ne_zero).2 pp
  have := (Ideal.liesOver_span_iff (P := P) (Ideal.IsPrime.ne_top inferInstance) pp).2 m
  let := Localization.AtPrime.algebraOfLiesOver (Ideal.span {(p : ℤ)}) P
  have e := ((Algebra.isUnramifiedAt_iff_map_eq ℤ (Ideal.span {(p : ℤ)}) P).1 ((NumberField.not_dvd_discr_iff_forall_mem K _
    pp).1 (fun d => n (Int.natCast_dvd.1 d)) P inferInstance m)).2
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ (P := P)
    (fun z => pp.ne_zero (Int.cast_eq_zero.1 (z.le m))) (Localization.AtPrime P)
  have un : ∀ y : P.primeCompl, IsUnit (j y) := fun y => not_not.1 y.2
  obtain ⟨b, c, c0, e'⟩ := IsFractionRing.div_surjective (NumberField.RingOfIntegers K) (⟨a, u⟩ : K)
  have c1 : (j c : ℂ) ≠ 0 := (hj c).trans_ne (by simpa using nonZeroDivisors.ne_zero c0)
  have a1 : a * j c = j b := (eq_div_iff c1).1 (((congrArg (algebraMap K ℂ) e').symm.trans (map_div₀ _ _ _)).trans
    (congrArg₂ (· / ·) (hj b).symm (hj c).symm))
  have l : ∀ {x y t}, algebraMap _ (Localization.AtPrime P) x = algebraMap _ _ y * t →
      (j x : ℂ) = j y * IsLocalization.lift un t := fun h => by
    simpa using congrArg (fun t => (IsLocalization.lift un t : ℂ)) h
  have o : ∀ t : V, a * t ≠ 1 := fun t z => w.not_ge (by
    simpa [← map_mul, z] using mul_le_mul' (le_refl (V.valuation a)) (V.valuation_le_one t))
  obtain ⟨t, h⟩ | ⟨t, h⟩ := ValuationRing.dvd_total (algebraMap _ (Localization.AtPrime P) b) (algebraMap _ _ c)
  · exact (o _ (mul_right_cancel₀ c1 (by rw [mul_right_comm, a1, ← l h, one_mul]))).elim
  have a2 : a = IsLocalization.lift un t := mul_right_cancel₀ c1 (by rw [a1, l h, mul_comm])
  have : t ∈ IsLocalRing.maximalIdeal _ := fun z => z.exists_right_inv.elim fun s y => o (IsLocalization.lift un s) (by
    rw [a2, ← MulMemClass.coe_mul, ← map_mul, y, map_one]; rfl)
  rw [← e, Ideal.map_span, image_singleton, Ideal.mem_span_singleton'] at this
  obtain ⟨s, rfl⟩ := this
  rw [div_eq_of_eq_mul (Nat.cast_ne_zero.2 hp.ne_zero) (show a = IsLocalization.lift un s * p by simpa using a2)]
  exact Subtype.property _

variable [Algebra k R]
theorem w947351 {S S' : Subalgebra k R} (h : ∀ a ∈ S, IsIntegral S' a) {f : R} (u : IsIntegral S f) : IsIntegral S' f :=
  isIntegral_trans (A := integralClosure S' R) f (u.map_of_comp_eq (S.val.toRingHom.codRestrict _ fun a => h a.1 a.2)
    (RingHom.id R) (RingHom.ext fun _ => rfl))
theorem v728609 [IsDomain R] {r r' : ℕ} {x : Fin r → R} {x' : Fin r' → R} (h : AlgebraicIndependent k x')
    (a : ∀ i, IsAlgebraic (adjoin k (range x)) (x' i)) : r' ≤ r := by
  have a1 : (range x').encard ≤ _ := ((AlgebraicIndependent.matroid_indep_iff (s := range x')).2
    h.to_subtype_range).encard_le_eRk_of_subset (range_subset_iff.2 fun i =>
      (AlgebraicIndependent.matroid_closure_eq (s := range x)).ge (a i))
  have a2 : (range x').encard = r' := by rw [← image_univ, h.injective.encard_image]; simp
  have a3 : (range x).encard ≤ r := by rw [← image_univ]; exact (encard_image_le x univ).trans_eq (by simp)
  exact_mod_cast a2.ge.trans (a1.trans ((Matroid.eRk_closure_eq _ _).trans_le ((Matroid.eRk_le_encard _ _).trans a3)))
theorem top [Fintype κ] (l : κ → Polynomial R) (c : κ → k) (h : ∀ i, (l i).natDegree ≤ 1 ∧ (l i).coeff 1 = algebraMap k R (c i))
    (f : MvPolynomial κ k) : (aeval l f).natDegree ≤ f.totalDegree ∧
      (aeval l f).coeff f.totalDegree = algebraMap k R (eval c (homogeneousComponent f.totalDegree f)) := by
  classical
  have m : ∀ (d : κ →₀ ℕ) (s : Finset κ), (∏ i ∈ s, l i ^ d i).natDegree ≤ ∑ i ∈ s, d i ∧
      (∏ i ∈ s, l i ^ d i).coeff (∑ i ∈ s, d i) = algebraMap k R (∏ i ∈ s, c i ^ d i) := fun d s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s n ih =>
      have a := (Polynomial.natDegree_pow_le_of_le (d i) (h i).1).trans_eq (mul_one _)
      have b := Polynomial.coeff_pow_of_natDegree_le (m := d i) (h i).1
      rw [mul_one] at b
      rw [Finset.prod_insert n, Finset.prod_insert n, Finset.sum_insert n,
        Polynomial.coeff_mul_add_eq_of_natDegree_le a ih.1, ih.2, b, (h i).2, map_mul, map_pow]
      exact ⟨Polynomial.natDegree_mul_le.trans (add_le_add a ih.1), rfl⟩
  rw [aeval_def, eval₂_eq, homogeneousComponent_apply, map_sum, map_sum, Finset.sum_filter, Polynomial.finsetSum_coeff]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun d u => (Polynomial.natDegree_C_mul_le _ _).trans
    ((m d _).1.trans (le_totalDegree u)), Finset.sum_congr rfl fun d u => ?_⟩
  rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul]
  split_ifs with e
  · rw [← e, eval_monomial, map_mul]
    exact congrArg _ (m d _).2
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((m d _).1.trans_lt (lt_of_le_of_ne (le_totalDegree u) e)), mul_zero]
variable [CharZero k] [Nontrivial R]
theorem v791119 {r : ℕ} (x : Fin (r + 1) → R) (h : ¬ AlgebraicIndependent k x) : ∃ c : Fin (r + 1) → ℤ,
    ∀ i, IsIntegral (adjoin k (range fun i : Fin r => c 0 • x i.succ - c i.succ • x 0)) (x i) := by
  obtain ⟨f, f1, w085608⟩ : ∃ f : MvPolynomial _ k, aeval x f = 0 ∧ f ≠ 0 :=
    by_contra fun n => h (algebraicIndependent_iff.2 fun f u => by_contra fun v => n ⟨f, u, v⟩)
  obtain ⟨d, d1, d2⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 w085608) fun s => s.sum fun _ e => e
  obtain ⟨c, hc⟩ := w128737 (mul_ne_zero (X_ne_zero 0) (show homogeneousComponent f.totalDegree f ≠ 0 from fun e =>
    mem_support_iff.1 d1 (((if_pos d2.symm).symm.trans (coeff_homogeneousComponent f.totalDegree f d).symm).trans
      (by rw [e, v925346]))))
  rw [map_mul, eval_X, mul_ne_zero_iff] at hc
  refine ⟨c, ?_⟩
  have y : ∀ i, c 0 • x i - c i • x 0 ∈ adjoin k (range fun i : Fin r => c 0 • x i.succ - c i.succ • x 0) :=
    Fin.cases (by rw [sub_self]; exact zero_mem _) fun i => subset_adjoin (mem_range_self i)
  generalize adjoin k (range fun i : Fin r => c 0 • x i.succ - c i.succ • x 0) = S at y ⊢
  let l := fun i => Polynomial.C (algebraMap k S (c i)) * .X + .C ((c 0 : k)⁻¹ • ⟨_, y i⟩)
  have e : ∀ i, Polynomial.aeval ((c 0 : k)⁻¹ • x 0) (l i) = x i := fun i => by
    simp only [l, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_intCast]
    show _ + (c 0 : k)⁻¹ • (c 0 • x i - c i • x 0) = _
    rw [mul_smul_comm, ← smul_add, ← zsmul_eq_mul, add_sub_cancel, ← Int.cast_smul_eq_zsmul k, inv_smul_smul₀ hc.1]
  obtain ⟨t1, t2⟩ := top l (fun i => (c i : k)) (fun i => ⟨Polynomial.natDegree_linear_le, by simp [l, -map_intCast]⟩) f
  have t := isIntegral_leadingCoeff_smul (aeval l f) ((c 0 : k)⁻¹ • x 0)
    ((comp_aeval_apply l ((Polynomial.aeval _).restrictScalars k) f).trans ((congrArg (aeval · f) (_root_.funext e)).trans f1))
  rw [Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero t1 (t2.trans_ne ((map_ne_zero _).2 hc.2)), t2,
    algebraMap_smul] at t
  replace t := t.smul (eval (fun i => (c i : k)) (homogeneousComponent f.totalDegree f))⁻¹
  rw [inv_smul_smul₀ hc.2] at t
  exact fun i => e i ▸ adjoin_le_integralClosure t (Polynomial.aeval_mem_adjoin_singleton S _)
theorem w011672 [Fintype κ] (z : κ → R) : ∃ (r : ℕ) (x : Fin r → R), (∀ i, x i ∈ Submodule.span ℤ (range z)) ∧
    AlgebraicIndependent k x ∧ ∀ i, IsIntegral (adjoin k (range x)) (z i) := by
  suffices h : ∀ (r : ℕ) (x : Fin r → R), (∀ i, x i ∈ Submodule.span ℤ (range z)) →
      (∀ i, IsIntegral (adjoin k (range x)) (z i)) → _ from h _ (z ∘ (Fintype.equivFin κ).symm)
    (fun i => Submodule.subset_span ⟨_, rfl⟩) fun i => isIntegral_algebraMap
      (x := (⟨z i, subset_adjoin ⟨Fintype.equivFin κ i, by simp⟩⟩ : adjoin k (range (z ∘ (Fintype.equivFin κ).symm))))
  intro r x a b
  induction r with
  | zero => exact ⟨0, x, a, algebraicIndependent_empty_type, b⟩
  | succ r ih =>
    by_cases h : AlgebraicIndependent k x
    · exact ⟨_, x, a, h, b⟩
    obtain ⟨c, hc⟩ := v791119 x h
    exact ih _ (fun i => sub_mem (Submodule.smul_mem _ _ (a _)) (Submodule.smul_mem _ _ (a _))) fun i => w947351
      (fun _ u => adjoin_le (S := (integralClosure _ R).restrictScalars k) (range_subset_iff.2 hc) u) (b i)

end w581521.w934757
