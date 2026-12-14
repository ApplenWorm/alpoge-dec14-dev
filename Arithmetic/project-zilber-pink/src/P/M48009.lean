import P.M04941

set_option autoImplicit false

namespace w581521.v974137.T
open Polynomial

theorem w620105 {O A : Type*} [CommRing O] [IsNoetherianRing O] [CommRing A] [IsDomain A] [Algebra O A]
    [Algebra.FiniteType O A] {π : O} (w837908 : algebraMap O A π ≠ 0) (m : Ideal A) [hm : m.IsMaximal] (w424056 : algebraMap O A π ∈ m)
    (H : ∀ P : Ideal A, P.IsPrime → P ≤ m → P ≠ ⊥ → algebraMap O A π ∈ P) : Algebra.ZariskisMainProperty O m := by
  classical
  have := Algebra.FiniteType.isNoetherianRing O A
  set I := Ideal.span {algebraMap O A π}
  have fin := Ideal.finite_minimalPrimes_of_isNoetherianRing A I
  have le : ∀ {P : Ideal A}, algebraMap O A π ∈ P → I ≤ P := fun h => (Ideal.span_singleton_le_iff_mem _).mpr h
  have mm : m ∈ I.minimalPrimes := by
    obtain ⟨P, hP, l⟩ := (Ideal.subset_union_prime (s := fin.toFinset) (f := id) (I := m) m m
      fun P hP _ _ => (fin.mem_toFinset.mp hP).1.1).mp fun x hx => by
        simp only [Set.mem_iUnion, Finset.mem_coe, fin.mem_toFinset]
        by_cases x0 : x = 0
        · obtain ⟨P, hP, -⟩ := Ideal.exists_minimalPrimes_le (le w424056)
          exact ⟨P, hP, x0 ▸ P.zero_mem⟩
        obtain ⟨P, hP, l⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem m).mpr hx)
        have w130748 : x ∈ P := hP.1.2 (Ideal.mem_span_singleton_self x)
        have := hP.1.1
        obtain ⟨Q, hQ, l'⟩ := Ideal.exists_minimalPrimes_le (le (H P this l fun e => x0 (by simpa [e] using w130748)))
        have := hQ.1.1
        refine ⟨P, l'.eq_or_lt.elim (· ▸ hQ) fun lt => ?_, w130748⟩
        have h := (Ideal.height_strict_mono_of_isPrime_of_isPrime lt).trans_le
          (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP)
        rw [Order.lt_one_iff, Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot] at h
        exact (w837908 ((h : Q = ⊥).le (hQ.1.2 (Ideal.mem_span_singleton_self _)))).elim
    have hP := fin.mem_toFinset.mp hP
    exact (hm.eq_of_le hP.1.1.ne_top l : m = P) ▸ hP
  obtain ⟨f, hf, w357546⟩ : ∃ f ∈ (fin.toFinset.erase m).inf id, f ∉ m := Set.not_subset.mp fun l => by
    obtain ⟨P, hP, l⟩ := hm.isPrime.inf_le'.mp l
    obtain ⟨ne, hP⟩ := Finset.mem_erase.mp hP
    exact ne (le_antisymm l (mm.2 (fin.mem_toFinset.mp hP).1 l))
  have := Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber (R := O) ⟨m, hm.isPrime⟩
    ⟨_, (PrimeSpectrum.basicOpen f).isOpen, Set.ext fun ⟨P, hP⟩ => ⟨fun h => by
      have : algebraMap O A π ∈ P.asIdeal := (congrArg PrimeSpectrum.asIdeal hP).ge (show π ∈ m.comap _ from w424056)
      obtain ⟨Q, hQ, l⟩ := Ideal.exists_minimalPrimes_le (le this)
      by_cases e : Q = m
      · exact Subtype.ext (PrimeSpectrum.ext (hm.eq_of_le P.2.ne_top (e ▸ l)).symm)
      · exact (h (l (Finset.inf_le (f := id) (Finset.mem_erase.mpr ⟨e, fin.mem_toFinset.mpr hQ⟩) hf))).elim,
      fun h => by cases h; exact w357546⟩⟩
  exact .of_finiteType m

variable {O Ω : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Ω] [IsAlgClosed Ω] [Algebra O Ω]
  [FaithfulSMul O Ω] (V : ValuationSubring Ω) (hO : ∀ a, algebraMap O Ω a ∈ V)
  (hV : ∀ a ∈ IsLocalRing.maximalIdeal O, V.valuation (algebraMap O Ω a) < 1)
include hO hV

theorem w574019 (K L B : Type*) [Field K] [Field L] [Algebra O K] [IsFractionRing O K] [Algebra K L] [Algebra K Ω]
    [IsScalarTower O K Ω] [Finite (L →ₐ[K] Ω)] [Algebra.IsAlgebraic K L] [Algebra O L] [IsScalarTower O K L] [CommRing B]
    [Algebra O B] [Algebra.IsIntegral O B] (g : B →ₐ[O] L) (inj : Function.Injective g) (m : Ideal B) [hm : m.IsMaximal] :
    ∃ φ : L →ₐ[K] Ω, ∀ b, φ (g b) ∈ V ∧ (V.valuation (φ (g b)) < 1 ↔ b ∈ m) := by
  classical
  have := Fintype.ofFinite (L →ₐ[K] Ω)
  have gi : ∀ b, IsIntegral O (g b) := fun b => (Algebra.IsIntegral.isIntegral b).map g
  have mem : ∀ (φ : L →ₐ[K] Ω) b, φ (g b) ∈ V := fun φ b => w090660 ((gi b).map (φ.restrictScalars O)) V hO
  let P : (L →ₐ[K] Ω) → Ideal B := fun φ => (IsLocalRing.maximalIdeal V).comap
    ((φ.toRingHom.comp g.toRingHom).codRestrict V.toSubring (mem φ) : B →+* V)
  have hP : ∀ φ b, V.valuation (φ (g b)) < 1 ↔ b ∈ P φ := fun φ b => (V.valuation_lt_one_iff ⟨_, mem φ b⟩).symm
  have pr : ∀ φ, (P φ).IsPrime := fun φ => Ideal.comap_isPrime _ _
  obtain ⟨φ, -, l⟩ := (Ideal.subset_union_prime (s := Finset.univ) (f := P) (I := m) IsAlgClosed.lift IsAlgClosed.lift
    fun φ _ _ _ => pr φ).mp fun a ha => by
      by_contra hn
      simp only [Set.mem_iUnion, SetLike.mem_coe, ← hP, not_exists, Finset.coe_univ, Set.mem_univ, forall_true_left] at hn
      have e := minpoly.isIntegrallyClosed_eq_field_fractions' K (gi a)
      have z : aeval a (minpoly O (g a)) = 0 := inj (by rw [← aeval_algHom_apply, minpoly.aeval, map_zero])
      have c0 : algebraMap O B ((minpoly O (g a)).coeff 0) ∈ m := by
        rw [← X_mul_divX_add (minpoly O (g a)), map_add, map_mul, aeval_X, aeval_C] at z
        rw [eq_neg_of_add_eq_zero_right z]; exact neg_mem (m.mul_mem_right _ ha)
      have lt := hV _ (IsLocalRing.le_maximalIdeal (Ideal.comap_ne_top (algebraMap O B) hm.ne_top) c0)
      have w097175 := (minpoly.monic (gi a).tower_top (A := K)).map (algebraMap K Ω)
      rw [IsScalarTower.algebraMap_apply O K Ω, ← coeff_map, ← e, ← coeff_map,
        (IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic w097175, map_mul, map_pow, Valuation.map_neg, map_one, one_pow,
        one_mul, map_multiset_prod, Multiset.prod_eq_one] at lt
      · exact lt.false
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      obtain ⟨φ, rfl⟩ := (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := K) Ω (g a)).ge
        (show x ∈ (minpoly K (g a)).rootSet Ω from Multiset.mem_toFinset.mpr hx)
      exact le_antisymm ((V.valuation_le_one_iff _).mpr (mem φ a)) (not_lt.mp (hn φ))
  exact ⟨φ, fun b => ⟨mem φ b, hm.eq_of_le (pr φ).ne_top l ▸ hP φ b⟩⟩

theorem w706469 {A : Type*} [CommRing A] [IsDomain A] [Algebra O A] [Algebra.FiniteType O A] [FaithfulSMul O A]
    (m : Ideal A) [hm : m.IsPrime] (h : (m.comap (algebraMap O A)).IsMaximal) (Z : Algebra.ZariskisMainProperty O m) :
    ∃ x : A →ₐ[O] Ω, ∀ a, x a ∈ V ∧ IsAlgebraic O (x a) ∧ (V.valuation (x a) < 1 ↔ a ∈ m) := by
  obtain ⟨r, w517237, w344810, hr⟩ := Algebra.zariskisMainProperty_iff.mp Z
  have w575353 : r ≠ 0 := fun e => w517237 (e ▸ m.zero_mem)
  have alg : Algebra.IsAlgebraic O A := ⟨fun a => (hr a).elim fun j hj =>
    IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero j w575353)) (w344810.pow j).isAlgebraic hj.isAlgebraic⟩
  let _ := FractionRing.liftAlgebra O (FractionRing A)
  let _ := FractionRing.liftAlgebra O Ω
  have : Algebra.EssFiniteType (FractionRing O) (FractionRing A) := by
    have : Algebra.EssFiniteType O (FractionRing A) := .comp O A _
    exact .of_comp O _ _
  have : Module.Finite (FractionRing O) (FractionRing A) := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : (m.comap (integralClosure O A).val).IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := O) _ h
  obtain ⟨φ, hφ⟩ := w574019 V hO hV (FractionRing O) (FractionRing A) (integralClosure O A)
    ((IsScalarTower.toAlgHom O A _).comp (integralClosure O A).val)
    ((IsFractionRing.injective A _).comp Subtype.val_injective) (m.comap (integralClosure O A).val)
  set x := (φ.restrictScalars O).comp (IsScalarTower.toAlgHom O A (FractionRing A))
  have hx : ∀ a, IsIntegral O a → V.valuation (x a) ≤ 1 ∧ (V.valuation (x a) < 1 ↔ a ∈ m) := fun a ha =>
    ⟨(V.valuation_le_one_iff _).mpr (hφ ⟨a, ha⟩).1, (hφ ⟨a, ha⟩).2⟩
  have r1 : V.valuation (x r) = 1 := le_antisymm (hx r w344810).1 (not_lt.mp fun l => w517237 ((hx r w344810).2.mp l))
  refine ⟨x, fun a => ?_⟩
  obtain ⟨j, hj⟩ := hr a
  have := hx _ hj
  rw [map_mul, map_mul, map_pow, map_pow, r1, one_pow, one_mul] at this
  exact ⟨(V.valuation_le_one_iff _).mp this.1, (alg.isAlgebraic a).algHom x, this.2.trans
    ⟨fun l => (hm.mem_or_mem l).resolve_left fun k => w517237 (hm.mem_of_pow_mem j k), m.mul_mem_left _⟩⟩

theorem lift {A : Type*} [CommRing A] [Algebra O A] [Algebra.FiniteType O A] {π : O} (hπ : Irreducible π)
    (m : Ideal A) [hm : m.IsMaximal] (w424056 : algebraMap O A π ∈ m) (q₀ : Ideal A) [h₀ : q₀.IsPrime] (l₀ : q₀ ≤ m)
    (n₀ : algebraMap O A π ∉ q₀) :
    ∃ x : A →ₐ[O] Ω, (∀ a ∈ q₀, x a = 0) ∧ ∀ a, x a ∈ V ∧ IsAlgebraic O (x a) ∧ (V.valuation (x a) < 1 ↔ a ∈ m) := by
  have := Algebra.FiniteType.isNoetherianRing O A
  obtain ⟨q, ⟨hq, l', l, n⟩, w382937⟩ := set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian A A)
    {q : Ideal A | q.IsPrime ∧ q₀ ≤ q ∧ q ≤ m ∧ algebraMap O A π ∉ q} ⟨q₀, h₀, le_rfl, l₀, n₀⟩
  have cm : (m.map (Ideal.Quotient.mk q)).comap (Ideal.Quotient.mk q) = m := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr l]
  have hm' : (m.map (Ideal.Quotient.mk q)).IsMaximal :=
    (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective hm).resolve_left fun e =>
      hm.ne_top (by rw [← cm, e, Ideal.comap_top])
  have w837908 : algebraMap O (A ⧸ q) π ≠ 0 := fun e => n (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have w775920 : algebraMap O (A ⧸ q) π ∈ m.map (Ideal.Quotient.mk q) := Ideal.mem_map_of_mem _ w424056
  have : FaithfulSMul O (A ⧸ q) := (faithfulSMul_iff_algebraMap_injective ..).mpr <| (injective_iff_map_eq_zero _).mpr
    fun a ha => by_contra fun a0 => by
      obtain ⟨j, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible a0 hπ
      rw [map_mul, map_pow] at ha
      exact mul_ne_zero (u.isUnit.map _).ne_zero (pow_ne_zero j w837908) ha
  obtain ⟨x, hx⟩ := w706469 V hO hV (m.map (Ideal.Quotient.mk q))
    (Ring.DimensionLEOne.maximalOfPrime (fun e => hπ.ne_zero (e.le w775920)) inferInstance)
    (w620105 w837908 _ w775920 fun P hP w794754 P0 => by_contra fun w716020 => by
      have lq : q ≤ P.comap (Ideal.Quotient.mk q) := fun a ha => by
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact P.zero_mem
      refine w382937 _ ⟨Ideal.comap_isPrime _ P, l'.trans lq, cm ▸ Ideal.comap_mono w794754, w716020⟩ (lq.lt_of_ne fun e => P0 ?_)
      rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P, ← e, Ideal.map_quotient_self])
  refine ⟨x.comp (Ideal.Quotient.mkₐ O q), fun a ha => ?_, fun a => ⟨(hx _).1, (hx _).2.1, (hx _).2.2.trans ?_⟩⟩
  · exact (congrArg x (Ideal.Quotient.eq_zero_iff_mem.mpr (l' ha))).trans (map_zero x)
  · exact SetLike.ext_iff.mp cm a

omit hO hV

theorem w680777 {K L ι : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] [Field L] [Algebra K L] [Finite ι]
    (W : ValuationSubring L) {p : ℕ} (p0 : p ≠ 0) (hp : W.valuation p < 1) (w : ι → L) (hw : ∀ i, w i ∈ W) :
    ∃ w' : ι → K, (∀ P : MvPolynomial ι K, MvPolynomial.aeval w P = 0 → MvPolynomial.aeval w' P = 0) ∧
      ∀ i, algebraMap K L (w' i) ∈ W ∧ (W.valuation (algebraMap K L (w' i)) < 1 ↔ W.valuation (w i) < 1) := by
  classical
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (RingHom.ker (MvPolynomial.aeval (R := K) w))
  set K₀ := IntermediateField.adjoin ℚ (S.biUnion MvPolynomial.coeffs : Set K)
  have : FiniteDimensional ℚ K₀ := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField K₀ := {}
  set V := W.comap (algebraMap K L)
  set O := V.comap (algebraMap K₀ K)
  have := w630540 O fun e => by
    have h : O.valuation (p : K₀) < 1 := (w075560 V _ _).mpr ((w075560 W _ _).mpr (by simpa using hp))
    exact (O.mem_nonunits_iff_or.mp h).elim (Nat.cast_ne_zero.mpr p0) (· (e.ge trivial))
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let _ : Algebra O K := ((algebraMap K₀ K).comp O.subtype).toAlgebra
  have : FaithfulSMul O K := (faithfulSMul_iff_algebraMap_injective ..).mpr
    ((algebraMap K₀ K).injective.comp Subtype.val_injective)
  let g : O →+* W := ((algebraMap K L).comp (algebraMap O K)).codRestrict W.toSubring fun a => a.2
  let y : ι ⊕ ι → W := Sum.elim (fun i => ⟨w i, hw i⟩) fun i => Ring.inverse ⟨w i, hw i⟩
  set x₀ := MvPolynomial.eval₂Hom g y with e₀
  obtain ⟨m, hm, lm⟩ := Ideal.exists_le_maximal _ (Ideal.comap_ne_top x₀ (IsLocalRing.maximalIdeal.isMaximal W).ne_top)
  have w656176 : ∀ a ∈ IsLocalRing.maximalIdeal O, V.valuation (algebraMap O K a) < 1 := fun a ha =>
    (w075560 V _ a.1).mp ((O.valuation_lt_one_iff a).mp ha)
  have xC : ∀ a, x₀ (algebraMap O _ a) = g a := fun a => MvPolynomial.eval₂Hom_C g y a
  have l₀ : RingHom.ker x₀ ≤ m := le_trans (Ideal.comap_mono bot_le) lm
  have := RingHom.ker_isPrime x₀
  obtain ⟨x, z, hx⟩ := lift V (fun a => a.2) w656176 hπ m
    (lm (by rw [Ideal.mem_comap, xC, W.valuation_lt_one_iff]; exact (w075560 W _ _).mp (w656176 π hπ.not_isUnit))) (RingHom.ker x₀) l₀
    fun h => hπ.ne_zero ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective O K)).mp ((map_eq_zero (algebraMap K L)).mp
      (congrArg Subtype.val ((xC π).symm.trans h))))
  refine ⟨fun i => x (.X (.inl i)), fun P hP => ?_, fun i => ⟨(hx _).1, (w075560 W _ _).symm.trans ((hx _).2.2.trans ⟨fun h => ?_, fun h => lm ?_⟩)⟩⟩
  · refine (Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval fun i => x (.X (.inl i))))).mpr (fun P hP => ?_) (hS.ge hP)
    have mem : ∀ d, P.coeff d ∈ K₀ := fun d => (eq_or_ne (P.coeff d) 0).elim (· ▸ zero_mem _) fun n =>
      IntermediateField.subset_adjoin _ _ (Finset.mem_biUnion.mpr ⟨P, hP, MvPolynomial.coeff_mem_coeffs d n⟩)
    obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors O) P.support fun d => (⟨_, mem d⟩ : K₀)
    choose! a ha using hc
    have e : MvPolynomial.map (algebraMap O K) (∑ d ∈ P.support, MvPolynomial.monomial d (a d)) = .C (algebraMap O K c) * P := by
      conv_rhs => rw [P.as_sum, Finset.mul_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial]
      exact congrArg _ (congrArg (algebraMap K₀ K) (ha d hd))
    generalize ∑ d ∈ P.support, MvPolynomial.monomial d (a d) = Q at e
    have h1 : (x₀ (MvPolynomial.rename .inl Q) : L) = MvPolynomial.aeval w (Q.map (algebraMap O K)) :=
      RingHom.congr_fun (f := W.subtype.comp (x₀.comp (MvPolynomial.rename Sum.inl).toRingHom))
        (g := (MvPolynomial.aeval w).toRingHom.comp (MvPolynomial.map (algebraMap O K)))
        (MvPolynomial.ringHom_ext (fun a => by simp [e₀]; rfl) fun i => by simp [e₀, y]) Q
    have h2 : x (MvPolynomial.rename .inl Q) = MvPolynomial.aeval (fun i => x (.X (.inl i))) (Q.map (algebraMap O K)) := by
      rw [MvPolynomial.aeval_map_algebraMap]
      exact AlgHom.congr_fun (φ₁ := x.comp (MvPolynomial.rename Sum.inl)) (MvPolynomial.algHom_ext fun i => by simp) Q
    rw [e, map_mul, show MvPolynomial.aeval w P = 0 from hS.le (Submodule.subset_span hP), mul_zero] at h1
    rw [z _ (Subtype.ext h1), e, map_mul, MvPolynomial.aeval_C] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left fun h =>
      nonZeroDivisors.ne_zero c.2 ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective O K)).mp h)
  · refine (W.valuation_lt_one_iff ⟨_, hw i⟩).mp fun u => hm.ne_top ((Ideal.eq_top_iff_one m).mpr ?_)
    have := sub_mem (m.mul_mem_right (.X (.inr i)) h) (l₀ (show x₀ (.X (.inl i) * .X (.inr i) - 1) = 0 by
      simp [e₀, y, Ring.mul_inverse_cancel _ u]))
    simpa using this
  · rw [Ideal.mem_comap, W.valuation_lt_one_iff]; simpa [e₀, y] using h

end w581521.v974137.T
