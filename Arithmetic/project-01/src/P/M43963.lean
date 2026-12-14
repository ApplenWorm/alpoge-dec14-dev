import Mathlib
set_option autoImplicit false

open MvPolynomial

namespace w803620.w281866
variable {k K σ : Type} [Field k] [Field K]

theorem v485645 {S : Type} [CommRing S] (ψ : S →+* K) (Q : Ideal S) [Q.IsPrime] (h : ∀ s, ψ s = 0 → s ∈ Q) :
    ∃ O : ValuationSubring K, ∀ s, ψ s ∈ O ∧ (O.valuation (ψ s) = 1 ↔ s ∉ Q) := by
  have u : ∀ s : Q.primeCompl, IsUnit (ψ s) := fun s => Ne.isUnit fun e => s.2 (h _ e)
  obtain ⟨O, m, l⟩ := IsLocalRing.exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime Q) u)
  refine ⟨O, fun s => ?_⟩
  rw [← IsLocalization.lift_eq (S := Localization.AtPrime Q) u s]
  exact ⟨m _, ((O.valuation_eq_one_iff ⟨_, m _⟩).symm.trans (@isUnit_map_iff _ _ _ _ _ _ _ _ l _)).trans
    (IsLocalization.AtPrime.isUnit_to_map_iff _ Q s)⟩

theorem v537254 [Finite σ] [Algebra (MvPolynomial σ k) K] [FaithfulSMul (MvPolynomial σ k) K] {a : K}
    (ia : IsIntegral (MvPolynomial σ k) a) (a0 : a ≠ 0) (h : a⁻¹ ∉ Algebra.adjoin (MvPolynomial σ k) {a}) :
    ∃ (O : ValuationSubring K) (i : σ), (∀ r, algebraMap (MvPolynomial σ k) K r ∈ O) ∧ O.valuation a < 1 ∧
      ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (algebraMap _ K P) = 1 := by
  have w085608 := (minpoly.monic ia).ne_zero
  have fd := fun p => minpoly.isIntegrallyClosed_dvd ia (p := p)
  have e := minpoly.aeval (MvPolynomial σ k) a
  generalize minpoly (MvPolynomial σ k) a = f at w085608 fd e
  rw [← Polynomial.X_mul_divX_add f, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at e
  have c0 : f.coeff 0 ≠ 0 := fun c => by
    rw [c, map_zero, add_zero] at e
    have := Polynomial.eq_zero_of_dvd_of_degree_lt (fd _ ((mul_eq_zero.1 e).resolve_left a0)) (Polynomial.degree_divX_lt w085608)
    exact w085608 (by rw [← Polynomial.X_mul_divX_add f, this, c, map_zero, mul_zero, add_zero])
  have w144888 : ¬ IsUnit (f.coeff 0) := fun c => by
    obtain ⟨d, hd⟩ := c.exists_right_inv
    have hd' := congrArg (algebraMap _ K) hd
    rw [map_mul, map_one] at hd'
    rw [inv_eq_of_mul_eq_one_right (b := -(Polynomial.aeval a f.divX * algebraMap _ K d))
      (by linear_combination hd' - algebraMap _ K d * e)] at h
    exact h (neg_mem (mul_mem (Polynomial.aeval_mem_adjoin_singleton _ _) (Subalgebra.algebraMap_mem _ _)))
  obtain ⟨P, w370917, w237790⟩ := WfDvdMonoid.exists_irreducible_factor w144888 c0
  have := (Ideal.span_singleton_prime w370917.ne_zero).2 w370917.prime
  obtain ⟨O, hO⟩ := v485645 (Polynomial.aeval a : Polynomial (MvPolynomial σ k) →ₐ[_] K).toRingHom
    ((Ideal.span {P}).comap Polynomial.constantCoeff) fun g hg =>
      Ideal.mem_span_singleton.2 (w237790.trans (map_dvd Polynomial.constantCoeff (fd g hg)))
  obtain ⟨i, hi⟩ : P.vars.Nonempty := Finset.nonempty_iff_ne_empty.2 fun v => by
    have q := vars_eq_empty_iff_eq_C.1 v
    refine w370917.not_isUnit (q ▸ (Ne.isUnit fun z => w370917.ne_zero ?_).map C)
    rw [q, z, map_zero]
  have hC : ∀ r, algebraMap _ K r ∈ O ∧ (O.valuation (algebraMap _ K r) = 1 ↔ ¬ P ∣ r) := fun r => by
    simpa [Ideal.mem_span_singleton] using hO (Polynomial.C r)
  have hX : a ∈ O ∧ O.valuation a ≠ 1 := by simpa using hO Polynomial.X
  refine ⟨O, i, fun r => (hC r).1, lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hX.1) hX.2, fun Q w828684 v => (hC Q).2.2 ?_⟩
  rintro ⟨T, rfl⟩
  rw [mem_vars_iff_degreeOf_ne_zero] at hi v
  rw [degreeOf_mul_eq w370917.ne_zero (right_ne_zero_of_mul w828684)] at v
  omega

variable [Algebra k K] [Finite σ] [DecidableEq σ]

theorem v469795 {y : σ → K} (hy : IsTranscendenceBasis k y) {O : ValuationSubring K} {i : σ} {a : K} (a0 : a ≠ 0)
    (va : O.valuation a < 1) (h : ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (aeval y P) = 1) :
    IsTranscendenceBasis k (Function.update y i a) ∧ O.valuation (Function.update y i a i) < 1 ∧
      ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (aeval (Function.update y i a) P) = 1 := by
  have h' : ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (aeval (Function.update y i a) P) = 1 := fun P P0 v => by
    rw [← h P P0 v, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
    exact congrArg _ (eval₂Hom_congr' rfl (fun j hj _ => Function.update_of_ne (fun e : j = i => v (e ▸ hj)) _ _) rfl)
  refine ⟨AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
    ((AlgebraicIndependent.iff_transcendental_adjoin_image i).2 ⟨?_, fun al => ?_⟩) hy.cardinalMk_eq_trdeg.ge,
    by rwa [Function.update_self], h'⟩
  · convert hy.1.comp (Subtype.val : {j // j ≠ i} → σ) Subtype.val_injective using 2 with j
    exact Function.update_of_ne j.2 _ _
  · have e : Algebra.adjoin k (Function.update y i a '' {i}ᶜ) = (supported k {i}ᶜ).map (aeval (Function.update y i a)) := by
      rw [supported, AlgHom.map_adjoin, Set.image_image]; simp only [aeval_X]
    have u : ∀ r ∈ Algebra.adjoin k (Function.update y i a '' {i}ᶜ), r ≠ 0 → O.valuation r = 1 := by
      rw [e]
      rintro _ ⟨P, m, rfl⟩ w575353
      exact h' P (fun z => w575353 (by rw [z, map_zero])) fun v => mem_supported.1 m v rfl
    rw [Function.update_self] at al
    obtain ⟨t, mt, r, w575353, e⟩ := al.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero a0)
    have w269608 : t ∈ O := by
      refine Algebra.adjoin_induction (fun x hx => ?_) (fun x => ?_) (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) mt
      · rw [Set.mem_singleton_iff.1 hx]; exact (O.valuation_le_one_iff _).1 va.le
      · by_cases x0 : (x : K) = 0
        · exact (x0 ▸ zero_mem O : (x : K) ∈ O)
        · exact (O.valuation_le_one_iff _).1 (u x x.2 x0).le
    have v1 : O.valuation (a * t) = 1 := e ▸ u r r.2 fun z => w575353 (Subtype.ext z)
    rw [map_mul] at v1
    exact ((mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 w269608)).trans_lt va).ne v1

theorem mid {B : Type} [CommRing B] [Algebra k B] [Algebra B K] [IsScalarTower k B K] [Algebra.FiniteType k B]
    [FaithfulSMul B K] [Algebra.IsAlgebraic B K] {z : σ → K} (hz : IsTranscendenceBasis k z) {a : K}
    (ha : a ∈ (algebraMap B K).range) (a0 : a ≠ 0) (hi : a⁻¹ ∉ (algebraMap B K).range) :
    ∃ (O : ValuationSubring K) (u : σ → K) (i : σ), (IsTranscendenceBasis k u ∧ O.valuation (u i) < 1 ∧
      ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (aeval u P) = 1) ∧ (∀ b, algebraMap B K b ∈ O) ∧
        O.valuation a < 1 := by
  have := (FaithfulSMul.algebraMap_injective B K).isDomain
  have tb : ∀ (τ : Type) (g : MvPolynomial τ k →ₐ[k] B), Function.Injective g → g.IsIntegral →
      IsTranscendenceBasis k fun j => algebraMap B K (g (X j)) := fun τ g inj int => by
    let _ := g.toRingHom.toAlgebra
    have : IsScalarTower k (MvPolynomial τ k) B := .of_algebraMap_eq fun c => (g.commutes c).symm
    have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial τ k) B).2 inj
    have : Algebra.IsIntegral (MvPolynomial τ k) B := ⟨int⟩
    exact ((IsTranscendenceBasis.mvPolynomial τ k).algebraMap_comp (A := B)).algebraMap_comp (A := K)
  obtain ⟨g, inj, int⟩ : ∃ g : MvPolynomial σ k →ₐ[k] B, Function.Injective g ∧ g.IsIntegral := by
    obtain ⟨s, g, inj, int⟩ := exists_integral_inj_algHom_of_fg k B
    obtain ⟨e⟩ := Cardinal.eq.1 (hz.cardinalMk_eq_trdeg.trans (tb _ g inj int).cardinalMk_eq_trdeg.symm)
    exact ⟨g.comp (renameEquiv k e), inj.comp (renameEquiv k e).injective,
      RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _ (renameEquiv k e).surjective) int⟩
  let _ := ((algebraMap B K).comp g.toRingHom).toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial σ k) K).2 ((FaithfulSMul.algebraMap_injective B K).comp inj)
  have I : ∀ b, IsIntegral (MvPolynomial σ k) (algebraMap B K b) := fun b => by
    obtain ⟨p, m, e⟩ := int b
    have := congrArg (algebraMap B K) e
    rw [Polynomial.hom_eval₂, map_zero] at this
    exact ⟨p, m, this⟩
  obtain ⟨O, i, hO, va, h⟩ := v537254 (k := k) (σ := σ) (ha.choose_spec ▸ I _) a0 fun m => hi
    (Algebra.adjoin_induction (fun x hx => Set.mem_singleton_iff.1 hx ▸ ha) (fun x => ⟨g x, rfl⟩) (fun _ _ _ _ => add_mem)
      (fun _ _ _ _ => mul_mem) m)
  refine ⟨O, _, i, v469795 (tb _ g inj int) a0 va fun P P0 v => ?_, fun b => ?_, va⟩
  · rw [← h P P0 v]
    exact congrArg _ (DFunLike.congr_fun (aeval_unique ((IsScalarTower.toAlgHom k B K).comp g)) P).symm
  · obtain ⟨p, m, e⟩ := I b
    obtain ⟨x, hx⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (x := algebraMap B K b)).1
      ⟨p.map ((algebraMap _ K).codRestrict O hO), m.map _, by rw [Polynomial.eval₂_map]; exact e⟩
    exact hx ▸ x.2

theorem v044035 {z : σ → K} (A : Subalgebra k K) {a : K} (hz : IsTranscendenceBasis k z) (fg : A.FG) (ha : a ∈ A) (a0 : a ≠ 0)
    (hi : a⁻¹ ∉ A) : ∃ (O : ValuationSubring K) (u : σ → K) (i : σ), (IsTranscendenceBasis k u ∧ O.valuation (u i) < 1 ∧
      ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (aeval u P) = 1) ∧ (A : Set K) ⊆ O ∧ O.valuation a < 1 := by
  obtain ⟨w, hw⟩ := exists_isTranscendenceBasis A K
  have : Finite w := Cardinal.lt_aleph0_iff_finite.1
    (((hw.1.restrictScalars (algebraMap k A).injective).cardinalMk_le_trdeg.trans hz.cardinalMk_eq_trdeg.ge).trans_lt
      (Cardinal.lt_aleph0_of_finite σ))
  have := hw.isAlgebraic
  have : Algebra.FiniteType k (Algebra.adjoin A (Set.range ((↑) : w → K))) :=
    Algebra.FiniteType.trans (S := A) (A.fg_iff_finiteType.1 fg) (Algebra.FiniteType.adjoin_of_finite (Set.finite_range _))
  obtain ⟨O, u, i, h, hO, va⟩ := mid (B := Algebra.adjoin A (Set.range ((↑) : w → K))) hz
    ⟨algebraMap A _ ⟨a, ha⟩, rfl⟩ a0 (by
      rintro ⟨⟨b, w841755⟩, hb⟩
      rw [Algebra.adjoin_range_eq_range_aeval] at w841755
      obtain ⟨p, rfl⟩ := w841755
      have hb' : aeval ((↑) : w → K) p = a⁻¹ := hb
      have e : C ⟨a, ha⟩ * p = 1 := hw.1 (by
        rw [map_mul, map_one, aeval_C, hb']; exact mul_inv_cancel₀ a0)
      have e' := congrArg (fun q => ((constantCoeff q : A) : K)) e
      simp only [map_mul, constantCoeff_C, map_one, MulMemClass.coe_mul, OneMemClass.coe_one] at e'
      exact hi (inv_eq_of_mul_eq_one_right e' ▸ (constantCoeff p).2))
  exact ⟨O, u, i, h, fun x hx => hO (algebraMap A _ ⟨x, hx⟩), va⟩

end w803620.w281866
