import P.M82706

noncomputable section
namespace w439130.w893729.w052580
open Module NumberField w285463 Polynomial IntermediateField

theorem w756273.v704198 {R E K ι : Type} [CommRing R] [IsNoetherianRing R] [Field E] [Algebra R E] [FaithfulSMul R E]
    [AddCommGroup K] [Module E K] [Module R K] [IsScalarTower R E K] {v : ι → K} (w573381 : LinearIndependent E v)
    {N : Submodule R K} (h : N ≤ Submodule.span R (.range v)) (h' : (Submodule.span E (N : Set K)).FG) : N.FG := by
  classical
  obtain ⟨T, hT, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 h'
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination E v).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 w573381)
  have g1 : ∀ i, g (v i) = Finsupp.single i 1 := fun i => by simpa using LinearMap.congr_fun hg (Finsupp.single i 1)
  refine (Submodule.fg_span ((T.biUnion fun x => (g x).support).finite_toSet.image v)).of_le fun x hx => ?_
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (h hx)
  refine sum_mem fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by_contra fun hn => ?_, rfl⟩)
  have h1 : Submodule.span E (T : Set K) ≤ LinearMap.ker (Finsupp.lapply i ∘ₗ g) := Submodule.span_le.2 fun y hy =>
    by_contra fun e => hn (Finset.mem_biUnion.2 ⟨y, hy, Finsupp.mem_support_iff.2 e⟩)
  have h2 : g (c.sum fun i a => a • v i) i = 0 := h1 (e ▸ Submodule.subset_span hx)
  simp only [Finsupp.sum, map_sum, LinearMap.map_smul_of_tower, g1, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq', hi, ite_true] at h2
  exact Finsupp.mem_support_iff.1 hi (FaithfulSMul.algebraMap_injective R E (by simpa [Algebra.smul_def] using h2))

theorem w756273 : w959243 := by
  rintro - E K _ _ _ _ ⟨⟨t, ht, _⟩, -⟩ M S T hS hT
  classical
  let x := AdjoinSimple.gen E t
  have hx : Transcendental E x := (transcendental_algebraMap_iff (algebraMap E⟮t⟯ K).injective).1 ht
  let _ : Algebra (𝓞 E)[X] E⟮t⟯ := (aeval x).toRingHom.toAlgebra
  let _ : Algebra (𝓞 E)[X] K := ((algebraMap E⟮t⟯ K).comp (aeval x).toRingHom).toAlgebra
  have : IsScalarTower (𝓞 E)[X] E⟮t⟯ K := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (𝓞 E) (𝓞 E)[X] K := .of_algebraMap_eq fun a =>
    (congrArg (algebraMap E⟮t⟯ K) ((aeval x).commutes a)).symm
  have : FaithfulSMul (𝓞 E)[X] E⟮t⟯ := (faithfulSMul_iff_algebraMap_injective _ _).2
    (transcendental_iff_injective.1 (hx.restrictScalars (IsFractionRing.injective (𝓞 E) E)))
  have h0 : ∀ p : E[X], ∃ a b : (𝓞 E)[X], aeval x p = aeval x a / aeval x b := fun p => by
    obtain ⟨b, hb, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (𝓞 E)) p
    refine ⟨IsLocalization.integerNormalization (nonZeroDivisors (𝓞 E)) p, C b, ?_⟩
    rw [← aeval_map_algebraMap E x (IsLocalization.integerNormalization _ p), e,
      aeval_C, ← algebraMap_smul E, map_smul, Algebra.smul_def]
    exact (mul_div_cancel_left₀ _ ((_root_.map_ne_zero _).2
      (RingOfIntegers.coe_ne_zero_iff.2 (nonZeroDivisors.ne_zero hb)))).symm
  have : IsFractionRing (𝓞 E)[X] E⟮t⟯ := .of_field _ _ fun z => by
    obtain ⟨r, s, e⟩ := (mem_adjoin_simple_iff E z.1).1 z.2
    obtain ⟨a, b, e1⟩ := h0 r
    obtain ⟨a', b', e2⟩ := h0 s
    refine ⟨a * b', b * a', ?_⟩
    change z = aeval x _ / aeval x _
    rw [map_mul, map_mul, ← div_div_div_eq, ← e1, ← e2]
    refine (algebraMap E⟮t⟯ K).injective (e.trans ?_)
    rw [map_div₀, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply]
    rfl
  obtain ⟨g, w586492, hg⟩ := exists_integral_multiples (𝓞 E)[X] E⟮t⟯ T
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral (𝓞 E)[X] E⟮t⟯ K
  let b' := (Algebra.traceForm E⟮t⟯ K).dualBasis (traceForm_nondegenerate E⟮t⟯ K) b
  have h1 := (LinearIndependent.iff_fractionRing (𝓞 E) E).1 (linearIndependent_smul
    (basisMonomials (𝓞 E)).linearIndependent (b'.linearIndependent.restrict_scalars' (𝓞 E)[X]))
  have g1 : algebraMap (𝓞 E)[X] K g ≠ 0 := (_root_.map_ne_zero (algebraMap E⟮t⟯ K)).2
    fun e => w586492 (IsFractionRing.injective (𝓞 E)[X] E⟮t⟯ (e.trans (map_zero _).symm))
  refine Submodule.fg_of_fg_map_injective (LinearMap.mulLeft (𝓞 E) (algebraMap (𝓞 E)[X] K g))
    (mul_right_injective₀ g1) (w756273.v704198 h1 ?_ ?_)
  · rintro _ ⟨φ, hφ, rfl⟩
    have h2 : IsIntegral (𝓞 E)[X] (algebraMap (𝓞 E)[X] K g * φ) := by
      have h3 : algebraMap (𝓞 E)[X] K g * φ ∈
          (integralClosure (Subring.closure (integralClosure (𝓞 E)[X] K : Set K)) K).toSubring := by
        rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
        rintro ⟨W, hW⟩
        obtain ⟨e, he, c, hc, rfl⟩ := hT φ hφ W fun a => hW (by
          rw [IsScalarTower.algebraMap_apply (𝓞 E) (𝓞 E)[X] K]; exact isIntegral_algebraMap)
        rw [mul_left_comm, ← Algebra.smul_def]
        exact mul_mem hc (hW (hg e he))
      rw [← Subalgebra.coe_toSubring, Subring.closure_eq] at h3
      exact isIntegral_trans (A := integralClosure (𝓞 E)[X] K) _ h3
    have h4 := IsIntegralClosure.range_le_span_dualBasis (integralClosure (𝓞 E)[X] K) b hb ⟨⟨_, h2⟩, rfl⟩
    have h5 := Submodule.span_smul_of_span_eq_top (basisMonomials (𝓞 E)).span_eq (Set.range b')
    rw [Set.range_smul_range] at h5
    exact h5.ge h4
  · refine ((Submodule.fg_span S.finite_toSet).map (LinearMap.mulLeft E (algebraMap (𝓞 E)[X] K g))).of_le
      (Submodule.span_le.2 ?_)
    rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨φ, hS hφ, rfl⟩

end w439130.w893729.w052580
