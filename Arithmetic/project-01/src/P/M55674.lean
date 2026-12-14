import P.M82773
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610.D
open MvPolynomial IntermediateField E291425
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem w219048 (y : ι → Ω) {P : Ideal (MvPolynomial ι k)} (hP : P.IsPrime) (h : w001567 k y ≤ P) :
    ∃ O : ValuationSubring Ω, w082618 O y P := by
  let φ : MvPolynomial ι k →+* Ω := (aeval y : MvPolynomial ι k →ₐ[k] Ω)
  let A : Subring Ω := φ.range
  let f : MvPolynomial ι k →+* A := φ.rangeRestrict
  have hf : Function.Surjective f := φ.rangeRestrict_surjective
  have w441061 : RingHom.ker f ≤ P := by
    rw [RingHom.ker_rangeRestrict]; exact h
  let p : Ideal A := P.map f
  have hp : p.IsPrime := Ideal.map_isPrime_of_surjective hf w441061
  have hmem : ∀ Q, Q ∈ P ↔ f Q ∈ p := by
    intro Q
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' f hf, sup_eq_left.mpr w441061]
  obtain ⟨V, hV1, hV2⟩ := (LocalSubring.ofPrime A p).exists_le_valuationSubring
  have w030833 : ∀ a : A, (a : Ω) ∈ V := fun a => hV1 (LocalSubring.le_ofPrime A p a.2)
  have hφ : ∀ Q, (f Q : Ω) = aeval y Q := fun Q => rfl
  refine ⟨V, ?_, ?_, ?_⟩
  · intro c
    have := w030833 (f (C c))
    rwa [hφ, aeval_C] at this
  · intro i
    have := w030833 (f (X i))
    rwa [hφ, aeval_X] at this
  · intro Q
    let L := (LocalSubring.ofPrime A p).toSubring
    let b : L := algebraMap A L (f Q)
    let c : V := ⟨aeval y Q, w030833 (f Q)⟩
    have hc : V.valuation (aeval y Q) < 1 ↔ ¬ IsUnit (Subring.inclusion hV1 b) := by
      rw [show V.valuation (aeval y Q) = V.valuation (c : Ω) from rfl,
        ← ValuationSubring.valuation_lt_one_iff V c]
      exact Iff.rfl
    rw [hmem, hc]
    constructor
    · intro hQ hu
      have h1 : IsUnit b := isUnit_of_map_unit (Subring.inclusion hV1) b hu
      have h2 : b ∈ IsLocalRing.maximalIdeal L :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff L p (f Q)).mpr hQ
      exact h2 h1
    · intro hm
      by_contra hQ
      have h1 : IsUnit b := IsLocalization.map_units (M := p.primeCompl) L ⟨f Q, hQ⟩
      exact hm (h1.map (Subring.inclusion hV1))
theorem v779970 {P : Ideal (MvPolynomial ι k)} (hP : P.IsPrime) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
    (_ : IsAlgClosed K) (z : ι → K), w001567 k z = P :=by
  have := hP
  let A := MvPolynomial ι k ⧸ P
  let F := FractionRing A
  let K := AlgebraicClosure F
  let f : A →ₐ[k] K := IsScalarTower.toAlgHom k A K
  have hf : Function.Injective f := by
    show Function.Injective (algebraMap A K)
    rw [IsScalarTower.algebraMap_eq A F K]
    exact (algebraMap F K).injective.comp (IsFractionRing.injective A F)
  refine ⟨K, inferInstance, inferInstance, inferInstance, fun i => f (Ideal.Quotient.mk P (X i)), ?_⟩
  have key : (aeval fun i => f (Ideal.Quotient.mk P (X i)) : MvPolynomial ι k →ₐ[k] K) =
      f.comp (Ideal.Quotient.mkₐ k P) := by
    ext i
    simp only [aeval_X, AlgHom.comp_apply]
    rfl
  ext p
  simp only [w001567, RingHom.mem_ker]
  rw [key]
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  rw [← map_zero f, hf.eq_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem w992359 (y : ι → Ω) :
    Algebra.trdeg k (MvPolynomial ι k ⧸ w001567 k y) = Algebra.trdeg k (Algebra.adjoin k (Set.range y)) := by
  let g : MvPolynomial ι k →ₐ[k] Algebra.adjoin k (Set.range y) := (aeval y).codRestrict _ (fun p => by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩)
  have hg : Function.Surjective g := by
    rintro ⟨a, ha⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨p, rfl⟩ := ha
    exact ⟨p, rfl⟩
  have hk : RingHom.ker g = w001567 k y := by
    ext p
    show g p = 0 ↔ aeval y p = 0
    exact Subtype.ext_iff
  exact ((Ideal.quotientEquivAlgOfEq k hk).symm.trans (Ideal.quotientKerAlgEquivOfSurjective hg)).trdeg_eq

open scoped algebraAdjoinAdjoin in
theorem w838666 (s : Set Ω) :
    Algebra.trdeg k (Algebra.adjoin k s) = Algebra.trdeg k (adjoin k s) := by
  obtain ⟨ι', x, hx⟩ := exists_isTranscendenceBasis' k (Algebra.adjoin k s)
  rw [← hx.cardinalMk_eq_trdeg, (hx.algebraMap_comp (A := adjoin k s)).cardinalMk_eq_trdeg]
theorem w911380 (y : ι → Ω) : v159054 k (Set.range y) = Algebra.trdeg k (MvPolynomial ι k ⧸ w001567 k y) := by
  rw [w992359, w838666]; rfl
theorem w755797 (O : ValuationSubring Ω) [IsAlgClosed Ω] :
    IsAlgClosed (IsLocalRing.ResidueField O) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨q, hq, w795580, w295639⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.map_surjective (IsLocalRing.residue O) IsLocalRing.residue_surjective p) hp
  have hd : (q.map (algebraMap O Ω)).degree ≠ 0 := by
    rw [w295639.degree_map, w795580]; exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
  have hint : IsIntegral O x :=
    ⟨q, w295639, by rwa [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hx⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨IsLocalRing.residue O y, ?_⟩
  have h0 : q.eval y = 0 := by
    apply FaithfulSMul.algebraMap_injective O Ω
    rw [map_zero, ← hx.eq_zero, Polynomial.eval_map, ← Polynomial.aeval_def,
      Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def]
    rfl
  rw [← hq, Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]

theorem v711957 (O : ValuationSubring Ω) (hO : Over k O) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (ρ : O →+* K),
    Function.Surjective ρ ∧ (∀ c, ρ ⟨_, hO c⟩ = algebraMap k K c) ∧ (∀ a : O, ρ a = 0 ↔ O.valuation a < 1) ∧
      (IsAlgClosed Ω → IsAlgClosed K) := by
  let f : k →+* O :=
    { toFun := fun c => ⟨_, hO c⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  let _ : Algebra k (IsLocalRing.ResidueField O) := ((IsLocalRing.residue O).comp f).toAlgebra
  refine ⟨IsLocalRing.ResidueField O, inferInstance, ‹_›, IsLocalRing.residue O,
    IsLocalRing.residue_surjective, fun c => rfl, fun a => ?_, fun _ => w755797 O⟩
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
theorem w466619 (A : Subalgebra k Ω) (x : Ω) :
    IsIntegral A x ↔ ∀ O : ValuationSubring Ω, (∀ a ∈ A, a ∈ O) → x ∈ O := by
  have h := iInf_valuationSubring_superset (K := Ω) (s := (A : Set Ω))
  have hc : Subring.closure (A : Set Ω) = A.toSubring := Subring.closure_eq A.toSubring
  rw [hc] at h
  have h2 : x ∈ (integralClosure A.toSubring Ω).toSubring ↔ _ := Iff.of_eq (congrArg (x ∈ ·) h.symm)
  rw [Subring.mem_iInf] at h2
  constructor
  · intro hx O hO
    exact h2.mp hx ⟨O, fun a ha => hO a ha⟩
  · intro H
    exact h2.mpr fun V => H V.1 fun a ha => V.2 ha
theorem w914924 [IsAlgClosed Ω] (E : IntermediateField k Ω) (τ : E ≃+* E) :
    ∃ τ' : Ω ≃+* Ω, ∀ x : E, τ' x = τ x := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E Ω
  have hind : AlgebraicIndependent E ((↑) : s → Ω) := hs.1
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let e : Algebra.adjoin E (Set.range ((↑) : s → Ω)) ≃+* Algebra.adjoin E (Set.range ((↑) : s → Ω)) :=
    (hind.aevalEquiv.symm.toRingEquiv.trans (MvPolynomial.mapEquiv s τ)).trans hind.aevalEquiv.toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω e, fun x => ?_⟩
  have h1 : (x : Ω) = algebraMap (Algebra.adjoin E (Set.range ((↑) : s → Ω))) Ω
      (algebraMap E (Algebra.adjoin E (Set.range ((↑) : s → Ω))) x) := rfl
  rw [h1, IsAlgClosure.equivOfEquiv_algebraMap]
  have h3 : MvPolynomial.mapEquiv s τ (algebraMap E (MvPolynomial s E) x) = algebraMap E _ (τ x) := by
    simp [MvPolynomial.algebraMap_eq]
  have h2 : e (algebraMap E _ x) = algebraMap E _ (τ x) := by
    simp only [e, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes, h3]
  rw [h2]; rfl
theorem w038346 [IsAlgClosed Ω] (E : IntermediateField k Ω) (τ : E ≃ₐ[k] E) :
    ∃ τ' : Ω ≃ₐ[k] Ω, ∀ x : E, τ' x = τ x := by
  obtain ⟨σ, hσ⟩ := w914924 E τ.toRingEquiv
  refine ⟨AlgEquiv.ofRingEquiv (f := σ) (fun c => ?_), fun x => hσ x⟩
  have h1 : algebraMap k Ω c = ((algebraMap k E c : E) : Ω) := rfl
  rw [h1, hσ]
  simp
open Cardinal in
theorem w525774 [IsAlgClosed Ω] (A A' : Subalgebra k Ω) (ψ : A ≃ₐ[k] A')
    (hfin : Algebra.trdeg k A < aleph0) : ∃ τ : Ω ≃ₐ[k] Ω, ∀ a : A, τ a = ψ a := by
  have hk : ∀ B : Subalgebra k Ω, FaithfulSMul k B := fun B =>
    (faithfulSMul_iff_algebraMap_injective k B).mpr (algebraMap k B).injective
  have h1 := trdeg_add_eq k A (A := Ω)
  have h2 := trdeg_add_eq k A' (A := Ω)
  rw [← ψ.trdeg_eq] at h2
  have h3 : Algebra.trdeg A Ω = Algebra.trdeg A' Ω := by
    rw [add_comm] at h1 h2
    exact (add_right_inj_of_lt_aleph0 hfin).1 (h1.trans h2.symm)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A Ω
  obtain ⟨s', hs'⟩ := exists_isTranscendenceBasis A' Ω
  have hc : Cardinal.mk s = Cardinal.mk s' := by rw [hs.cardinalMk_eq_trdeg, hs'.cardinalMk_eq_trdeg, h3]
  obtain ⟨e⟩ := Cardinal.eq.1 hc
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs'
  let hSR : Algebra.adjoin A (Set.range ((↑) : s → Ω)) ≃+* Algebra.adjoin A' (Set.range ((↑) : s' → Ω)) :=
    hs.1.aevalEquiv.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv s ψ.toRingEquiv).trans
      ((MvPolynomial.renameEquiv A' e).toRingEquiv.trans hs'.1.aevalEquiv.toRingEquiv))
  let σ : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω hSR
  have hσ : ∀ a : A, σ a = ψ a := by
    intro a
    have := IsAlgClosure.equivOfEquiv_algebraMap Ω Ω hSR (algebraMap A _ a)
    have key : hSR (algebraMap A _ a) = algebraMap A' _ (ψ a) := by
      change hs'.1.aevalEquiv (MvPolynomial.renameEquiv A' e (MvPolynomial.mapEquiv s ψ.toRingEquiv
        (hs.1.aevalEquiv.symm (algebraMap A _ a)))) = _
      rw [AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C,
        MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
      rfl
    convert this using 2
    all_goals first | rfl | (rw [key]; rfl)
  refine ⟨AlgEquiv.ofRingEquiv (f := σ) fun c => ?_, hσ⟩
  have := hσ (algebraMap k A c)
  simpa using this

theorem v905798 [IsAlgClosed Ω] [Finite ι] {y y' : ι → Ω} (h : w001567 k y = w001567 k y') : ∃ τ : Ω ≃ₐ[k] Ω, τ ∘ y = y' := by
  classical
  let f : MvPolynomial ι k →ₐ[k] Ω := aeval y
  let f' : MvPolynomial ι k →ₐ[k] Ω := aeval y'
  have w441061 : RingHom.ker f = RingHom.ker f' := h
  have hq : ∀ (g : MvPolynomial ι k →ₐ[k] Ω) (p : MvPolynomial ι k),
      (Ideal.quotientKerEquivRange g).symm (g.rangeRestrict p) = Ideal.Quotient.mk _ p := by
    intro g p
    apply (Ideal.quotientKerEquivRange g).injective
    rw [AlgEquiv.apply_symm_apply]
    rfl
  let ψ : f.range ≃ₐ[k] f'.range := (Ideal.quotientKerEquivRange f).symm.trans
    ((Ideal.quotientEquivAlgOfEq k w441061).trans (Ideal.quotientKerEquivRange f'))
  have hψ : ∀ p, ψ (f.rangeRestrict p) = f'.rangeRestrict p := by
    intro p
    change Ideal.quotientKerEquivRange f' (Ideal.quotientEquivAlgOfEq k w441061
      ((Ideal.quotientKerEquivRange f).symm (f.rangeRestrict p))) = _
    rw [hq, Ideal.quotientEquivAlgOfEq_mk]
    rfl
  have : Fintype ι := Fintype.ofFinite ι
  have : Algebra.FiniteType k f.range :=
    Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  obtain ⟨τ, hτ⟩ := w525774 f.range f'.range ψ (trdeg_lt_aleph0_of_finiteType (R := k))
  refine ⟨τ, funext fun i => ?_⟩
  have := hτ (f.rangeRestrict (X i))
  rw [hψ] at this
  simpa [f, f'] using this
open Polynomial in
theorem w673881 (A k E K : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field k] [Field E] [Field K] [Algebra A k] [IsFractionRing A k] [Algebra k E] [Normal k E]
    [Algebra A E] [IsScalarTower A k E] (χ χ' : integralClosure A E →+* K)
    (h : ∀ a : A, χ (algebraMap A (integralClosure A E) a) = χ' (algebraMap A (integralClosure A E) a))
    (b : integralClosure A E) : ∃ c : integralClosure A E, χ c = χ' b := by
  classical
  have hb : IsIntegral A b := integralClosure.isIntegral b
  have w159613 : minpoly k (algebraMap (integralClosure A E) E b) = (minpoly A b).map (algebraMap A k) :=
    minpoly.isIntegrallyClosed_eq_field_fractions k E hb
  set F := minpoly A b
  have w115941 : F.Monic := minpoly.monic hb
  have hsplit : Splits (F.map (algebraMap A E)) := by
    have := Normal.splits (inferInstance : Normal k E) (algebraMap (integralClosure A E) E b)
    rwa [w159613, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this
  have hint : ∀ r ∈ (F.map (algebraMap A E)).roots, r ∈ integralClosure A E := by
    intro r hr
    refine ⟨F, w115941, ?_⟩
    have := (Polynomial.mem_roots'.mp hr).2
    rwa [Polynomial.IsRoot, Polynomial.eval_map] at this
  set s : Multiset (integralClosure A E) := (F.map (algebraMap A E)).roots.pmap (fun r hr => (⟨r, hr⟩ : integralClosure A E)) hint
  have hs : s.map (algebraMap (integralClosure A E) E) = (F.map (algebraMap A E)).roots := by
    simp only [s, Multiset.map_pmap]
    exact Multiset.pmap_eq_map _ _ _ _ |>.trans (Multiset.map_id' _)
  have w728137 : F.map (algebraMap A (integralClosure A E)) = (s.map (fun c => Polynomial.X - Polynomial.C c)).prod := by
    apply Polynomial.map_injective (algebraMap (integralClosure A E) E) Subtype.val_injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_multiset_prod,
      Multiset.map_map]
    rw [hsplit.eq_prod_roots_of_monic (w115941.map _)]
    conv_lhs => rw [← hs, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro c _
    simp
  have hχ : χ'.comp (algebraMap A (integralClosure A E)) = χ.comp (algebraMap A (integralClosure A E)) := RingHom.ext fun a => (h a).symm
  have w432456 : (F.map (χ.comp (algebraMap A (integralClosure A E)))).eval (χ' b) = 0 := by
    rw [← hχ, Polynomial.eval_map, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  rw [← Polynomial.map_map, w728137, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod,
    Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.map_map] at w432456
  obtain ⟨c, hc, hc0⟩ := Multiset.mem_map.mp w432456
  refine ⟨c, ?_⟩
  simp at hc0
  exact (sub_eq_zero.mp hc0).symm

theorem w521036 (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (x : Ω) (hx : IsIntegral k x) :
    ∃ n : ℕ, x ^ (ringExpChar k ^ n) ∈ separableClosure k Ω := by
  obtain ⟨g, h1, n, h2⟩ := (minpoly.irreducible hx).hasSeparableContraction (ringExpChar k)
  exact ⟨n, mem_separableClosure_iff.2 (h1.of_dvd (minpoly.dvd k _ (by
    simpa only [Polynomial.expand_aeval, minpoly.aeval] using congr_arg (Polynomial.aeval x) h2)))⟩

theorem w839548 (k Ω S K : Type) [Field k] [Field Ω] [Algebra k Ω] [CommRing S] [Field K]
    (j : S →+* Ω) (hj : Function.Injective j) (φ : S →+* K) (n : ℕ) (u v : K)
    (h : u ^ (ringExpChar k ^ n) = v ^ (ringExpChar k ^ n)) : u = v := by
  have hq : ExpChar k (ringExpChar k) := inferInstance
  generalize ringExpChar k = q at hq h
  cases hq with
  | zero => simpa using h
  | prime hp =>
    have w976298 : (q : Ω) = 0 := by
      rw [← map_natCast (algebraMap k Ω), CharP.cast_eq_zero k q, map_zero]
    have hS : (q : S) = 0 := hj (by simp [map_natCast, w976298])
    have hK : (q : K) = 0 := by rw [← map_natCast φ, hS, map_zero]
    have : CharP K q := (CharP.charP_iff_prime_eq_zero hp).2 hK
    have : ExpChar K q := ExpChar.prime hp
    exact iterateFrobenius_inj K q n (by simpa [iterateFrobenius_def] using h)

open scoped Pointwise in
theorem w024648 (A k E K : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field k] [Field E] [Field K] [Algebra A k] [IsFractionRing A k] [Algebra k E] [IsGalois k E]
    [Algebra A E] [IsScalarTower A k E] (ξ w005195 : integralClosure A E →+* K)
    (h : ∀ a : A, ξ (algebraMap A (integralClosure A E) a) = w005195 (algebraMap A (integralClosure A E) a)) :
    ∃ g : E ≃ₐ[k] E, ∀ b c : integralClosure A E, (c : E) = g b → w005195 b = ξ c := by
  classical
  let G := E ≃ₐ[k] E
  let B := integralClosure A E
  haveI : SMulCommClass G A E := ⟨fun g a x => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', AlgEquiv.smul_def, AlgEquiv.smul_def,
      IsScalarTower.algebraMap_apply A k E, AlgEquiv.commutes]⟩
  have hcoe : ∀ (g : G) (b : B), ((g • b : B) : E) = g (b : E) := fun g b => rfl
  haveI hinv : Algebra.IsInvariant A B G := ⟨fun b hb => by
    have hfix : ∀ g : G, g (b : E) = b := fun g => by rw [← hcoe, hb g]
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (b : E)).2 hfix
    have w521748 : IsIntegral A (b : E) := b.2
    rw [← hy, isIntegral_algebraMap_iff] at w521748
    obtain ⟨a, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral w521748
    refine ⟨a, Subtype.ext ?_⟩
    rw [← hy, ← IsScalarTower.algebraMap_apply]
    rfl⟩
  letI : TopologicalSpace B := ⊥
  haveI : DiscreteTopology B := ⟨rfl⟩
  haveI : ContinuousSMul G B := by
    constructor
    rw [continuous_prod_of_discrete_right]
    intro b
    rw [continuous_discrete_rng]
    intro c
    rw [isOpen_iff_forall_mem_open]
    intro w586492 hg0
    have w521748 : IsIntegral k (b : E) := Algebra.IsIntegral.isIntegral _
    let F := IntermediateField.adjoin k ({(b : E)} : Set E)
    haveI : FiniteDimensional k F := IntermediateField.adjoin.finiteDimensional w521748
    refine ⟨w586492 • (F.fixingSubgroup : Set G), ?_, F.fixingSubgroup_isOpen.leftCoset w586492, ?_⟩
    · intro x hx
      rw [mem_leftCoset_iff] at hx
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hg0 ⊢
      have hu : (w586492⁻¹ * x) • b = b := Subtype.ext (by
        rw [hcoe]
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hx _
          (IntermediateField.mem_adjoin_simple_self k _))
      rw [← hg0, ← mul_inv_cancel_left w586492 x, mul_smul, hu]
    · exact ⟨1, F.fixingSubgroup.one_mem, mul_one w586492⟩
  have hP := RingHom.ker_isPrime ξ
  have hQ := RingHom.ker_isPrime w005195
  have hPQ : (RingHom.ker ξ).under A = (RingHom.ker w005195).under A := by
    ext a
    simp only [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, h]
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A) (B := B) (G := G)
    (RingHom.ker ξ) (RingHom.ker w005195) hPQ
  let Q := RingHom.ker w005195
  let h0 : B →+* K := ξ.comp (MulSemiringAction.toRingHom G B g⁻¹)
  have w441061 : ∀ b : B, h0 b = 0 ↔ b ∈ Q := by
    intro b
    change ξ (g⁻¹ • b) = 0 ↔ b ∈ RingHom.ker w005195
    rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem, RingHom.mem_ker]
  let hq : B ⧸ Q →+* K := Ideal.Quotient.lift Q h0 (fun b hb => (w441061 b).2 hb)
  let w959722 : B ⧸ Q →+* K := Ideal.Quotient.lift Q w005195 (fun b hb => hb)
  have w333839 : ∀ b : B, hq (Ideal.Quotient.mk Q b) = h0 b := fun b => rfl
  have w668935 : ∀ b : B, w959722 (Ideal.Quotient.mk Q b) = w005195 b := fun b => rfl
  have w428892 : Function.Injective hq := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [w333839, w441061] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 hx
  have w605817 : Function.Injective w959722 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 hx
  have hr : w959722.range = hq.range := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨c, hc⟩ := w673881 A k E K h0 w005195 (fun a => by
        change ξ (g⁻¹ • algebraMap A B a) = _
        rw [smul_algebraMap, h]) b
      exact ⟨Ideal.Quotient.mk Q c, hc⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨c, hc⟩ := w673881 A k E K w005195 h0 (fun a => by
        change _ = ξ (g⁻¹ • algebraMap A B a)
        rw [smul_algebraMap, h]) b
      exact ⟨Ideal.Quotient.mk Q c, hc⟩
  let w766643 := RingEquiv.ofBijective hq.rangeRestrict ⟨fun x y hxy => w428892 (congrArg Subtype.val hxy),
    hq.rangeRestrict_surjective⟩
  let ex := RingEquiv.ofBijective w959722.rangeRestrict ⟨fun x y hxy => w605817 (congrArg Subtype.val hxy),
    w959722.rangeRestrict_surjective⟩
  let w873201 : (B ⧸ Q) ≃+* (B ⧸ Q) := ex.trans ((RingEquiv.subringCongr hr).trans w766643.symm)
  have w401770 : ∀ x, hq (w873201 x) = w959722 x := by
    intro x
    change ((w766643 (w766643.symm (RingEquiv.subringCongr hr (ex x))) : K)) = w959722 x
    rw [RingEquiv.apply_symm_apply]
    rfl
  let P := Q.under A
  let ρ : (B ⧸ Q) ≃ₐ[A ⧸ P] (B ⧸ Q) := AlgEquiv.ofRingEquiv (f := w873201) (by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply w428892
    rw [w401770]
    change w959722 (Ideal.Quotient.mk Q (algebraMap A B a)) = hq (Ideal.Quotient.mk Q (algebraMap A B a))
    rw [w668935, w333839]
    change _ = ξ (g⁻¹ • algebraMap A B a)
    rw [smul_algebraMap, h])
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) P Q ρ
  have key : ∀ b : B, w005195 b = ξ ((g⁻¹ * (σ : G)) • b) := by
    intro b
    have e1 := congrArg (fun f => hq (f (Ideal.Quotient.mk Q b))) hσ
    simp only [Ideal.Quotient.stabilizerHom_apply] at e1
    rw [w333839] at e1
    change ξ (g⁻¹ • ((σ : G) • b)) = hq (w873201 (Ideal.Quotient.mk Q b)) at e1
    rw [w401770, w668935, smul_smul] at e1
    exact e1.symm
  refine ⟨g⁻¹ * (σ : G), fun b c hc => ?_⟩
  rw [key b]
  congr 1
  exact Subtype.ext hc.symm
theorem w286413 [IsAlgClosed Ω] (R : Subring Ω) [IsIntegrallyClosed R] {K : Type} [Field K]
    (ξ w005195 : integralClosure R Ω →+* K) (h : ∀ a : R, ξ (algebraMap _ _ a) = w005195 (algebraMap _ _ a)) :
    ∃ τ : Ω ≃ₐ[R] Ω, ∀ a b : integralClosure R Ω, (b : Ω) = τ a → w005195 a = ξ b := by
  classical
  letI : Algebra (FractionRing R) Ω := FractionRing.liftAlgebra R Ω
  haveI : IsScalarTower R (FractionRing R) Ω := FractionRing.isScalarTower_liftAlgebra R Ω
  let E := separableClosure (FractionRing R) Ω
  haveI : IsGalois (FractionRing R) E := inferInstance
  haveI : IsScalarTower R E Ω := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have hint : ∀ b : integralClosure R E, IsIntegral R ((b : E) : Ω) := fun b =>
    b.2.map (IsScalarTower.toAlgHom R E Ω)
  let ι : integralClosure R E →+* integralClosure R Ω :=
    { toFun := fun b => ⟨((b : E) : Ω), hint b⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hι : ∀ b : integralClosure R E, ((ι b : integralClosure R Ω) : Ω) = ((b : E) : Ω) := fun b => rfl
  obtain ⟨g, hg⟩ := w024648 R (FractionRing R) E K (ξ.comp ι) (w005195.comp ι) (fun a => by
    have : ι (algebraMap R (integralClosure R E) a) = algebraMap R (integralClosure R Ω) a :=
      Subtype.ext (by rw [hι]; rfl)
    simp only [RingHom.comp_apply, this, h])
  obtain ⟨τ', hτ'⟩ := w038346 E g
  refine ⟨τ'.restrictScalars R, fun a b hab => ?_⟩
  have hai : IsIntegral (FractionRing R) (a : Ω) := a.2.tower_top
  obtain ⟨n, hn⟩ := w521036 (FractionRing R) Ω (a : Ω) hai
  let a' : E := ⟨(a : Ω) ^ (ringExpChar (FractionRing R) ^ n), hn⟩
  have w551567 : IsIntegral R a' := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom R E Ω) (algebraMap E Ω).injective]
    exact a.2.pow _
  have w103327 : IsIntegral R (g a') := w551567.map ((g : E →ₐ[FractionRing R] E).restrictScalars R)
  have key := hg ⟨a', w551567⟩ ⟨g a', w103327⟩ rfl
  simp only [RingHom.comp_apply] at key
  have e1 : ι ⟨a', w551567⟩ = a ^ (ringExpChar (FractionRing R) ^ n) := Subtype.ext (by
    rw [hι]; simp [a'])
  have e2 : ι ⟨g a', w103327⟩ = b ^ (ringExpChar (FractionRing R) ^ n) := Subtype.ext (by
    rw [hι, ← hτ' a']
    simp only [a', SubmonoidClass.coe_pow, map_pow]
    rw [hab]
    rfl)
  rw [e1, e2, map_pow, map_pow] at key
  exact w839548 (FractionRing R) Ω (integralClosure R Ω) K (integralClosure R Ω).val.toRingHom
    Subtype.val_injective ξ n _ _ key
theorem w770642 [IsAlgClosed Ω] [Finite ι] (y : ι → Ω) (h : ∀ i, IsSeparable k (y i)) :
    {y' | ∃ τ : Ω ≃ₐ[k] Ω, y' = τ ∘ y}.ncard = Module.finrank k (adjoin k (Set.range y)) := by
  classical
  have hsep : Algebra.IsSeparable k (adjoin k (Set.range y)) :=
    (isSeparable_adjoin_iff_isSeparable k Ω).2 (by rintro _ ⟨i, rfl⟩; exact h i)
  have : FiniteDimensional k (adjoin k (Set.range y)) :=
    finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (h i).isIntegral)
  let ye : ι → adjoin k (Set.range y) := fun i => ⟨y i, subset_adjoin k _ ⟨i, rfl⟩⟩
  let F : (adjoin k (Set.range y) →ₐ[k] Ω) → (ι → Ω) := fun φ i => φ (ye i)
  have hinj : Function.Injective F := by
    intro φ ψ hφψ
    refine algHom_ext_of_eq_adjoin k (S := adjoin k (Set.range y)) (s := Set.range y) rfl ?_
    rintro _ ⟨i, rfl⟩
    exact congrFun hφψ i
  have w441061 : ∀ φ : adjoin k (Set.range y) →ₐ[k] Ω,
      w001567 k (F φ) = RingHom.ker (aeval ye : MvPolynomial ι k →ₐ[k] _) := by
    intro φ
    ext p
    simp only [w001567, RingHom.mem_ker]
    have e : (aeval (F φ) : MvPolynomial ι k →ₐ[k] Ω) p = φ (aeval ye p) := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rw [e]
    exact map_eq_zero φ
  have hy : w001567 k y = w001567 k (F ((adjoin k (Set.range y)).val)) := by
    rfl
  have hrange : {y' | ∃ τ : Ω ≃ₐ[k] Ω, y' = τ ∘ y} = Set.range F := by
    ext y'
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨(τ : Ω →ₐ[k] Ω).comp (adjoin k (Set.range y)).val, rfl⟩
    · rintro ⟨φ, rfl⟩
      obtain ⟨τ, hτ⟩ := v905798 (y := y) (y' := F φ) (by rw [hy, w441061, w441061])
      exact ⟨τ, hτ.symm⟩
  rw [hrange, Set.ncard_range_of_injective hinj]
  exact AlgHom.natCard_of_splits k _ Ω (fun _ => IsAlgClosed.splits _)
theorem w348269 {σ : Type} (t : σ → Ω) (ht : AlgebraicIndependent k t)
    (E : IntermediateField k Ω) [FiniteDimensional k E] {κ : Type} [Fintype κ] (b : κ → E)
    (hb : LinearIndependent k b) :
    LinearIndependent (adjoin k (Set.range t)) (fun i => (b i : Ω)) := by
  classical
  open scoped IntermediateField.algebraAdjoinAdjoin in
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin k (Set.range t)) (adjoin k (Set.range t))]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hE : AlgebraicIndependent E t := ht.extendScalars E
  have hmem : ∀ j, ∃ P : MvPolynomial σ k, aeval t P = (g j : Ω) := by
    intro j
    have : (g j : Ω) ∈ (aeval t : MvPolynomial σ k →ₐ[k] Ω).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (g j).2
    exact this
  choose P hP using hmem
  let Q : MvPolynomial σ E := ∑ j, C (b j) * (P j).map (algebraMap k E)
  have hQ : aeval t Q = 0 := by
    simp only [Q, map_sum, map_mul, aeval_C, aeval_map_algebraMap, hP]
    rw [← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    rfl
  have w307765 : Q = 0 := hE.eq_zero_of_aeval_eq_zero Q hQ
  have hc : ∀ m, (P i).coeff m = 0 := by
    intro m
    have h1 := congrArg (fun p : MvPolynomial σ E => p.coeff m) w307765
    simp only [Q, coeff_sum, coeff_C_mul, coeff_map] at h1
    have w860464 : ∑ x, b x * algebraMap k E ((P x).coeff m) = 0 := by rw [h1]; rfl
    have h2 := Fintype.linearIndependent_iff.1 hb (fun j => (P j).coeff m) (by
      rw [← w860464]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, mul_comm])
    exact h2 i
  have hPi : P i = 0 := MvPolynomial.ext _ _ (by simpa using hc)
  apply Subtype.ext
  rw [← hP i, hPi, map_zero]
  rfl

theorem w497852 (L : Finset Ω) : ∃ B : Set Ω, B ⊆ (L : Set Ω) ∧
    AlgebraicIndependent k (Subtype.val : B → Ω) ∧
    ∀ x ∈ (L : Set Ω), IsIntegral (adjoin k (Set.range (Subtype.val : B → Ω))) x := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid k Ω).exists_isBasis (L : Set Ω)
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hB
  obtain ⟨h1, h2, h3⟩ := hB
  refine ⟨B, h2, h1, fun x hx => ?_⟩
  rw [Subtype.range_coe]
  exact (IntermediateField.isAlgebraic_adjoin_iff.2 (h3 x hx)).isIntegral

theorem w076331 (L : Finset Ω) : ∃ N, 0 < N ∧ ∀ E : IntermediateField k Ω, FiniteDimensional k E →
    Algebra.IsSeparable k E → Module.finrank k E ≤ N * (adjoin k (L : Set Ω)).relfinrank (adjoin k (L : Set Ω) ⊔ E) := by
  classical
  obtain ⟨B, w482950, w222065, hBint⟩ := w497852 (k := k) L
  have w308886 : adjoin k (Set.range (Subtype.val : B → Ω)) ≤ adjoin k (L : Set Ω) :=
    adjoin.mono _ _ _ (by rw [Subtype.range_coe]; exact w482950)
  have w464104 : FiniteDimensional (adjoin k (Set.range (Subtype.val : B → Ω))) (extendScalars w308886) := by
    rw [extendScalars_adjoin]
    exact finiteDimensional_adjoin hBint
  refine ⟨(adjoin k (Set.range (Subtype.val : B → Ω))).relfinrank (adjoin k (L : Set Ω)), ?_, ?_⟩
  · rw [relfinrank_eq_finrank_of_le w308886]
    exact Module.finrank_pos
  intro E hE _
  have w630093 : adjoin k (L : Set Ω) ≤ adjoin k (L : Set Ω) ⊔ E := le_sup_left
  have w815219 : FiniteDimensional (adjoin k (L : Set Ω)) (extendScalars w630093) := by
    have heq : extendScalars w630093 = adjoin (adjoin k (L : Set Ω)) (E : Set Ω) :=
      restrictScalars_injective k (by
        rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup, adjoin_self])
    rw [heq]
    refine Module.rank_lt_aleph0_iff.1 ?_
    exact lt_of_le_of_lt (adjoin_rank_le_of_isAlgebraic _ E (Or.inr inferInstance))
      (Module.rank_lt_aleph0 k E)
  have w132115 := w308886.trans w630093
  have w804766 : FiniteDimensional (adjoin k (Set.range (Subtype.val : B → Ω))) (extendScalars w132115) := by
    refine Module.rank_lt_aleph0_iff.1 ?_
    rw [← relrank_eq_rank_of_le, ← relrank_mul_relrank w308886 w630093,
      relrank_eq_rank_of_le, relrank_eq_rank_of_le]
    exact Cardinal.mul_lt_aleph0 (Module.rank_lt_aleph0 _ _) (Module.rank_lt_aleph0 _ _)
  rw [relfinrank_mul_relfinrank w308886 w630093, relfinrank_eq_finrank_of_le w132115]
  let b := Module.finBasis k E
  have hli := w348269 (Subtype.val : B → Ω) w222065 E b b.linearIndependent
  let v : Fin (Module.finrank k E) → extendScalars w132115 :=
    fun i => ⟨b i, (le_sup_right : E ≤ adjoin k (L : Set Ω) ⊔ E) (b i).2⟩
  have w573381 : LinearIndependent (adjoin k (Set.range (Subtype.val : B → Ω))) v :=
    LinearIndependent.of_comp (extendScalars w132115).val.toLinearMap hli
  simpa using w573381.fintype_card_le_finrank
theorem w071018 (G : IntermediateField k Ω) (τ : G ≃ₐ[k] G) (y : G) (h : τ y = y)
    (n : ℕ) : (τ ^ n) y = y := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]

theorem w494595 (M G : IntermediateField k Ω) [FiniteDimensional k G] [IsGalois k G] [IsGalois k M] (s : Set Ω)
    (hG : G = M ⊔ adjoin k s) (hM : ((Module.finrank k M : ℕ) : k) ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → (p : k) = 0 → ∀ x ∈ s, (minpoly M x).natDegree < p) : ((Module.finrank k G : ℕ) : k) ≠ 0 := by
  classical
  intro h0
  have hchar : CharP k (ringChar k) := ringChar.charP k
  have hdvd : ringChar k ∣ Module.finrank k G := (CharP.cast_eq_zero_iff k (ringChar k) _).1 h0
  have w209814 : M ≤ G := hG ▸ le_sup_left
  have hsG : ∀ x ∈ s, x ∈ G := fun x hx => hG ▸ (le_sup_right : adjoin k s ≤ M ⊔ adjoin k s) (subset_adjoin k s hx)
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hp
  swap
  · rw [hp, zero_dvd_iff] at hdvd
    exact (Module.finrank_pos (R := k) (M := G)).ne' hdvd
  set p := ringChar k with w218842
  have hp0 : (p : k) = 0 := CharP.cast_eq_zero k p
  have hMp : ¬ p ∣ Module.finrank k M := fun h => hM ((CharP.cast_eq_zero_iff k p _).2 h)
  let M' : IntermediateField k G := restrict w209814
  have hM' : Module.finrank k M' = Module.finrank k M :=
    (restrictAlgEquiv w209814).toLinearEquiv.finrank_eq.symm
  have w102971 : Module.finrank k M' * Module.finrank M' G = Module.finrank k G :=
    Module.finrank_mul_finrank k M' G
  have w330795 : p ∣ Nat.card (fixingSubgroup M') := by
    rw [IsGalois.card_fixingSubgroup_eq_finrank]
    rw [← w102971, hM'] at hdvd
    exact ((Nat.Prime.dvd_mul hp).1 hdvd).resolve_left hMp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨w118748, w732630⟩ := exists_prime_orderOf_dvd_card' p w330795
  have hσ : orderOf (w118748 : G ≃ₐ[k] G) = p := by rw [← w732630]; exact Subgroup.orderOf_coe w118748
  have w573236 : ∀ y ∈ M', (w118748 : G ≃ₐ[k] G) y = y := fun y hy => (mem_fixingSubgroup_iff _ _).1 w118748.2 y hy
  generalize (w118748 : G ≃ₐ[k] G) = σ at hσ w573236
  have w399197 : ∃ x, ∃ hx : x ∈ s, σ ⟨x, hsG x hx⟩ ≠ ⟨x, hsG x hx⟩ := by
    by_contra hcon
    push Not at hcon
    have hstab : ∀ y : G, σ y = y → y ∈ fixedField (Subgroup.zpowers σ) := by
      intro y hy
      rw [mem_fixedField_iff]
      intro f hf
      have h1 : σ ∈ MulAction.stabilizer (G ≃ₐ[k] G) y := by
        rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact hy
      have h2 := (Subgroup.zpowers_le.2 h1) hf
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at h2
      exact h2
    have hT : M' ⊔ adjoin k (Subtype.val ⁻¹' s : Set G) = ⊤ := by
      apply lift_injective
      rw [lift_sup, lift_restrict, lift_adjoin, lift_top, Set.image_preimage_eq_of_subset (fun x hx => ⟨⟨x, hsG x hx⟩, rfl⟩)]
      exact hG.symm
    have hF : fixedField (Subgroup.zpowers σ) = ⊤ := by
      rw [eq_top_iff, ← hT]
      refine sup_le (fun y hy => hstab y (w573236 y hy)) ?_
      rw [adjoin_le_iff]
      intro y hy
      exact hstab y (hcon y.1 hy)
    have hz : Subgroup.zpowers σ = ⊥ := by
      rw [← fixingSubgroup_fixedField (Subgroup.zpowers σ), hF, ← fixedField_bot,
        fixingSubgroup_fixedField]
    rw [Subgroup.zpowers_eq_bot] at hz
    rw [hz, orderOf_one] at hσ
    exact hp.one_lt.ne hσ
  obtain ⟨x, hx, hxm⟩ := w399197
  set w915862 : G := ⟨x, hsG x hx⟩ with w895189
  have hint : IsIntegral M x := by
    have h1 : IsIntegral k w915862 := Algebra.IsIntegral.isIntegral w915862
    have h2 : IsIntegral k x := h1.map G.val
    exact h2.tower_top
  have w190203 : minpoly M x ≠ 0 := minpoly.ne_zero hint
  let incl : M →+* G := (inclusion w209814).toRingHom
  have w976501 : ∀ m : M, incl m ∈ M' := fun m => (mem_restrict w209814 (incl m)).2 m.2
  have hQ : ((minpoly M x).map incl).map (G.val : G →+* Ω) = (minpoly M x).map (algebraMap M Ω) := by
    rw [Polynomial.map_map]; rfl
  have w038563 : ((minpoly M x).map incl).eval w915862 = 0 := by
    apply Subtype.val_injective
    have h1 := Polynomial.eval_map_apply (p := (minpoly M x).map incl) (f := (G.val : G →+* Ω)) w915862
    rw [hQ] at h1
    change _ = (0 : Ω)
    have h3 : (G.val : G →+* Ω) w915862 = x := rfl
    rw [h3, Polynomial.eval_map_algebraMap, minpoly.aeval] at h1
    exact h1.symm
  have w432456 : ∀ n : ℕ, (((σ ^ n) w915862 : G) : Ω) ∈ ((minpoly M x).map (algebraMap M Ω)).roots := by
    intro n
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero w190203), Polynomial.IsRoot, ← hQ]
    have h1 := Polynomial.eval_map_apply (p := (minpoly M x).map incl) (f := (G.val : G →+* Ω)) ((σ ^ n) w915862)
    have hfix : ((minpoly M x).map incl).map ((σ ^ n : G ≃ₐ[k] G) : G →+* G) = (minpoly M x).map incl := by
      rw [Polynomial.map_map]
      congr 1
      ext m
      exact congrArg Subtype.val (w071018 G σ (incl m) (w573236 _ (w976501 m)) n)
    have h2 := Polynomial.eval_map_apply (p := (minpoly M x).map incl) (f := ((σ ^ n : G ≃ₐ[k] G) : G →+* G)) w915862
    rw [hfix, w038563, map_zero] at h2
    have h4 : ((minpoly M x).map incl).eval ((σ ^ n) w915862) = 0 := h2
    rw [h4, map_zero] at h1
    exact h1
  have w553049 : ∀ m : ℕ, 0 < m → m < p → (σ ^ m) w915862 ≠ w915862 := by
    intro m hm0 hmp hfx
    obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (Nat.coprime_of_lt_prime hm0.ne' hmp hp).symm hp.one_lt
    apply hxm
    have h1 : σ = (σ ^ m) ^ a := by
      rw [← pow_mul, ← pow_mod_orderOf, hσ, ha, pow_one]
    rw [h1]
    exact w071018 G (σ ^ m) w915862 hfx a
  have hinj : Function.Injective (fun i : Fin p => (((σ ^ (i : ℕ)) w915862 : G) : Ω)) := by
    have key : ∀ i j : Fin p, (i : ℕ) < j → (((σ ^ (i : ℕ)) w915862 : G) : Ω) ≠ (((σ ^ (j : ℕ)) w915862 : G) : Ω) := by
      intro i j hij he
      have w681963 : (σ ^ (i : ℕ)) w915862 = (σ ^ (i : ℕ)) ((σ ^ ((j : ℕ) - i)) w915862) := by
        rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le]
        exact Subtype.val_injective he
      exact w553049 ((j : ℕ) - i) (Nat.sub_pos_of_lt hij) (lt_of_le_of_lt (Nat.sub_le _ _) j.2)
        ((σ ^ (i : ℕ)).injective w681963).symm
    intro i j he
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd he (key i j h)
    · exact Fin.ext h
    · exact absurd he.symm (key j i h)
  have hcard : p ≤ (minpoly M x).natDegree := by
    have h1 : (Finset.univ.image (fun i : Fin p => (((σ ^ (i : ℕ)) w915862 : G) : Ω))).card = p := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have h2 : Finset.univ.image (fun i : Fin p => (((σ ^ (i : ℕ)) w915862 : G) : Ω)) ⊆
        ((minpoly M x).map (algebraMap M Ω)).roots.toFinset := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact Multiset.mem_toFinset.2 (w432456 i)
    calc p = _ := h1.symm
      _ ≤ _ := Finset.card_le_card h2
      _ ≤ _ := Multiset.toFinset_card_le _
      _ ≤ _ := Polynomial.card_roots' _
      _ = _ := Polynomial.natDegree_map _
  exact absurd (hs p hp hp0 x hx) (not_lt.2 hcard)
theorem w611696 [Infinite k] [Fintype ι] (s : Set (ι → Ω)) (hs : s.Finite) :
    ∃ c : ι → k, s.InjOn fun y => ∑ i, c i • y i := by
  classical
  let T : Set ((ι → Ω) × (ι → Ω)) := {p | p ∈ s ×ˢ s ∧ p.1 ≠ p.2}
  have : Finite T := ((hs.prod hs).subset (fun p hp => hp.1)).to_subtype
  let L : (ι → Ω) → (ι → k) →ₗ[k] Ω := fun d => ∑ i, (LinearMap.proj i).smulRight (d i)
  have hL : ∀ d c, L d c = ∑ i, c i • d i := by
    intro d c
    simp [L, LinearMap.sum_apply]
  obtain ⟨c, hc⟩ : ∃ c, c ∉ ⋃ p : T, (LinearMap.ker (L (p.1.1 - p.1.2)) : Set (ι → k)) := by
    by_contra h
    push Not at h
    obtain ⟨p, hp⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ
      (p := fun p : T => LinearMap.ker (L (p.1.1 - p.1.2))) (Set.eq_univ_of_forall h)
    obtain ⟨j, hj⟩ : ∃ j, p.1.1 j - p.1.2 j ≠ 0 := by
      by_contra h'
      push Not at h'
      exact p.2.2 (funext fun j => sub_eq_zero.mp (h' j))
    have hm : (Pi.single j 1 : ι → k) ∈ LinearMap.ker (L (p.1.1 - p.1.2)) := by
      rw [hp]
      exact Submodule.mem_top
    rw [LinearMap.mem_ker, hL] at hm
    simp [Pi.single_apply, ite_smul] at hm
    exact hj (by simpa using hm)
  refine ⟨c, fun y hy y' hy' h => ?_⟩
  by_contra w713276
  apply hc
  simp only [Set.mem_iUnion]
  refine ⟨⟨(y, y'), ⟨Set.mk_mem_prod hy hy', w713276⟩⟩, ?_⟩
  show L (y - y') c = 0
  rw [hL]
  simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr h
theorem w488004 [Fintype ι] {σ : Type} (y : ι → Ω) (u : σ → MvPolynomial ι k)
    (hn : IsIntegrallyClosed (Algebra.adjoin k (Set.range fun a => aeval y (u a))))
    (hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i)) (c : ι → k) :
    IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (∑ i, c i • y i) ∧
    (minpoly (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (∑ i, c i • y i)).natDegree ≤
      (adjoin k (Set.range fun a => aeval y (u a))).relfinrank (adjoin k (Set.range y)) := by
  set S := Set.range fun a => aeval y (u a) with hS
  set A := Algebra.adjoin k S with hA
  set F := adjoin k S with hF
  have hAF : A ≤ F.toSubalgebra := algebra_adjoin_le_adjoin k S
  let _ : Algebra A F := (Subalgebra.inclusion hAF).toRingHom.toAlgebra
  have : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).2 (fun a b h => by
    apply Subtype.ext
    have := congrArg Subtype.val h
    exact this)
  have : IsFractionRing A F := IsFractionRing.of_field A F (fun z => by
    obtain ⟨r, hr, s, hs, h⟩ := mem_adjoin_iff_div.1 z.2
    refine ⟨⟨r, hr⟩, ⟨s, hs⟩, Subtype.ext ?_⟩
    rw [IntermediateField.coe_div]
    exact h)
  have := hn
  have hθ : IsIntegral A (∑ i, c i • y i) := by
    refine IsIntegral.sum _ (fun i _ => ?_)
    rw [Algebra.smul_def]
    have : algebraMap k Ω (c i) = algebraMap A Ω (algebraMap k A (c i)) := rfl
    rw [this]
    exact (isIntegral_algebraMap).mul (hi i)
  refine ⟨hθ, ?_⟩
  have w159613 := minpoly.isIntegrallyClosed_eq_field_fractions' F hθ
  rw [← (minpoly.monic hθ).natDegree_map (algebraMap A F), ← w159613]
  have hyL : ∀ a, aeval y (u a) ∈ adjoin k (Set.range y) := by
    intro a
    apply algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨u a, rfl⟩
  have h : F ≤ adjoin k (Set.range y) := by
    rw [hF, adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact hyL a
  set M := IntermediateField.adjoin F (Set.range y) with hM
  have w944725 : extendScalars h = M := by
    apply le_antisymm
    · intro x hx
      have hle : adjoin k (Set.range y) ≤ M.restrictScalars k := by
        rw [adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact subset_adjoin F _ ⟨i, rfl⟩
      exact hle hx
    · rw [hM, adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact subset_adjoin k _ ⟨i, rfl⟩
  rw [relfinrank_eq_finrank_of_le h, w944725]
  have : Finite (Set.range y) := Set.finite_range y
  have : FiniteDimensional F M := finiteDimensional_adjoin (fun x hx => by
    obtain ⟨i, rfl⟩ := hx
    exact (hi i).tower_top)
  have w753458 : (∑ i, c i • y i) ∈ M := by
    have : (∑ i, c i • y i) ∈ (M.restrictScalars k).toSubalgebra :=
      Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem (M.restrictScalars k).toSubalgebra
        (show y i ∈ (M.restrictScalars k).toSubalgebra from subset_adjoin F (Set.range y) (Set.mem_range_self i)) (c i)
    exact this
  have := minpoly.algebraMap_eq (A := F) (B := M) (B' := Ω) Subtype.val_injective ⟨_, w753458⟩
  rw [show algebraMap M Ω ⟨_, w753458⟩ = ∑ i, c i • y i from rfl] at this
  rw [this]
  have : Module.Free F M := Module.Free.of_divisionRing F M
  exact minpoly.natDegree_le _

theorem w043028 [Fintype ι] {σ : Type} (y : ι → Ω) (u : σ → MvPolynomial ι k) (c : ι → k)
    (p : Polynomial (Algebra.adjoin k (Set.range fun a => aeval y (u a)))) (hp : p.Monic)
    (h0 : Polynomial.aeval (∑ i, c i • y i) p = 0) (K : Type) [Field K] [Algebra k K] (z : σ → K) :
    ∃ R : Polynomial K, R.Monic ∧ R.natDegree = p.natDegree ∧ ∀ y' : ι → K, w001567 k y ≤ w001567 k y' →
      (∀ a, aeval y' (u a) = z a) → Polynomial.aeval (∑ i, c i • y' i) R = 0 := by
  have hg : ∀ j, ∃ g : MvPolynomial σ k, aeval (fun a => aeval y (u a)) g = (p.coeff j : Ω) := by
    intro j
    have : (p.coeff j : Ω) ∈ (aeval (R := k) (fun a => aeval y (u a))).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff j).2
    obtain ⟨g, hg⟩ := this
    exact ⟨g, hg⟩
  choose g hg using hg
  set d := p.natDegree with hd
  set L : MvPolynomial ι k := ∑ i, MvPolynomial.C (c i) * MvPolynomial.X i with hL
  have w649543 : ∀ {T : Type} [Field T] [Algebra k T] (w : ι → T), aeval w L = ∑ i, c i • w i := by
    intro T _ _ w
    simp [hL, Algebra.smul_def]
  set Q : MvPolynomial ι k := L ^ d + ∑ j : Fin d, bind₁ u (g j) * L ^ (j : ℕ) with hQ
  have hQe : ∀ {T : Type} [Field T] [Algebra k T] (w : ι → T), aeval w Q =
      (∑ i, c i • w i) ^ d + ∑ j : Fin d, aeval (fun a => aeval w (u a)) (g j) * (∑ i, c i • w i) ^ (j : ℕ) := by
    intro T _ _ w
    simp only [hQ, map_add, map_sum, map_mul, map_pow, aeval_bind₁, w649543]
  have w611094 : Q ∈ w001567 k y := by
    rw [w001567, RingHom.mem_ker, hQe]
    rw [← h0]
    conv_rhs => rw [hp.as_sum]
    simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hg]
    rw [← Fin.sum_univ_eq_sum_range (fun j => algebraMap _ Ω (p.coeff j) * (∑ i, c i • y i) ^ j) d]
    rfl
  have w800715 : (∑ j : Fin d, Polynomial.C (aeval z (g j)) * Polynomial.X ^ (j : ℕ)).degree < (d : WithBot ℕ) :=
    Polynomial.degree_sum_fin_lt _
  refine ⟨Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (aeval z (g j)) * Polynomial.X ^ (j : ℕ),
    Polynomial.monic_X_pow_add w800715, ?_, ?_⟩
  · rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.natDegree_X_pow]
  · intro y' hy' hz
    have h1 := hy' w611094
    rw [w001567, RingHom.mem_ker, hQe] at h1
    have hz' : (fun a => aeval y' (u a)) = z := funext hz
    rw [hz'] at h1
    simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact h1

theorem w933537 [Infinite k] [Fintype ι] {σ : Type} (y : ι → Ω) (u : σ → MvPolynomial ι k)
    (hn : IsIntegrallyClosed (Algebra.adjoin k (Set.range fun a => aeval y (u a))))
    (hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i)) (K : Type) [Field K] [Algebra k K]
    (z : σ → K) : {y' : ι → K | w001567 k y ≤ w001567 k y' ∧ ∀ a, aeval y' (u a) = z a}.encard ≤
      ((adjoin k (Set.range fun a => aeval y (u a))).relfinrank (adjoin k (Set.range y)) : ℕ) := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  set n := (adjoin k (Set.range fun a => aeval y (u a))).relfinrank (adjoin k (Set.range y)) with hn'
  obtain ⟨t, w082701, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  have htf : t.Finite := Set.finite_of_encard_eq_coe (k := n + 1) (by rw [htc]; rfl)
  obtain ⟨c, hc⟩ := w611696 (k := k) t htf
  obtain ⟨hθ, w795580⟩ := w488004 y u hn hi c
  obtain ⟨R, w907243, w528665, hR⟩ := w043028 y u c _ (minpoly.monic hθ) (minpoly.aeval _ _) K z
  have w221876 : R ≠ 0 := w907243.ne_zero
  have hle : t.ncard ≤ (↑R.roots.toFinset : Set K).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun w => ∑ i, c i • w i) ?_ hc (Finset.finite_toSet _)
    intro w hw
    have hw' := w082701 hw
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots w221876, Polynomial.IsRoot.def,
      ← Polynomial.coe_aeval_eq_eval]
    exact hR w hw'.1 hw'.2
  rw [Set.ncard_coe_finset] at hle
  have h2 := (Multiset.toFinset_card_le R.roots).trans (Polynomial.card_roots' R)
  have h3 : (t.ncard : ℕ∞) = n + 1 := by rw [htf.cast_ncard_eq, htc]
  have h4 : t.ncard = n + 1 := by exact_mod_cast h3
  omega

theorem w673029 {κ : Type} [Field κ] [Algebra κ Ω] (O : ValuationSubring Ω) (hO : Over κ O)
    {σ : Type} (w x : σ → Ω) (hw : ∀ j, O.valuation (w j) ≤ 1) (hx : ∀ j, O.valuation (x j) ≤ 1)
    (hwx : ∀ j, O.valuation (w j - x j) < 1) (P : MvPolynomial σ κ) :
    O.valuation (aeval w P) ≤ 1 ∧ O.valuation (aeval x P) ≤ 1 ∧
      O.valuation (aeval w P - aeval x P) < 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h1 : O.valuation (algebraMap κ Ω a) ≤ 1 := (O.valuation_le_one_iff _).2 (hO a)
    rw [aeval_C, aeval_C, sub_self, map_zero]
    exact ⟨h1, h1, zero_lt_one⟩
  | add p q hp hq =>
    have e1 : aeval w (p + q) = aeval w p + aeval w q := map_add _ _ _
    have e2 : aeval x (p + q) = aeval x p + aeval x q := map_add _ _ _
    rw [e1, e2]
    refine ⟨(O.valuation.map_add _ _).trans (max_le hp.1 hq.1),
      (O.valuation.map_add _ _).trans (max_le hp.2.1 hq.2.1), ?_⟩
    rw [add_sub_add_comm]
    exact O.valuation.map_add_lt hp.2.2 hq.2.2
  | mul_X p j hp =>
    have e1 : aeval w (p * X j) = aeval w p * w j := by rw [map_mul, aeval_X]
    have e2 : aeval x (p * X j) = aeval x p * x j := by rw [map_mul, aeval_X]
    rw [e1, e2]
    refine ⟨?_, ?_, ?_⟩
    · rw [map_mul]; exact mul_le_one' hp.1 (hw j)
    · rw [map_mul]; exact mul_le_one' hp.2.1 (hx j)
    · have : aeval w p * w j - aeval x p * x j =
          (aeval w p - aeval x p) * w j + aeval x p * (w j - x j) := by ring
      rw [this]
      refine O.valuation.map_add_lt ?_ ?_
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hw j)) hp.2.2
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hp.2.1) (hwx j)

theorem w740770 {κ : Type} [Field κ] [Algebra κ Ω] {σ : Type} (H : MvPolynomial σ κ) (n : ℕ)
    (hH : H.IsHomogeneous n) (l : Ω) (w : σ → Ω) :
    aeval (fun j => l * w j) H = l ^ n * aeval w H := by
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun e he => ?_
  have hd : e.degree = n := by
    have := hH (mem_support_iff.mp he)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  have hp : (e.prod fun _ b => l ^ b) = l ^ e.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl
  simp only [mul_pow]
  rw [Finsupp.prod_mul, hp, hd]
  ring

theorem w220478 (Ψ : IntermediateField k Ω) {σ : Type} (t : σ → Ω) (F : MvPolynomial σ Ψ)
    (hF : aeval t F = 0) (x : σ → Ψ) (hx : eval x (homogeneousComponent F.totalDegree F) ≠ 0)
    (O : ValuationSubring Ω) (hO : Over Ψ O) (l : Ω) (B : O.ValueGroup) (hB : 1 ≤ B)
    (h : ∀ j, O.valuation (t j - algebraMap Ψ Ω (x j) * l) ≤ B) : O.valuation l ≤ B := by
  by_contra hlt
  rw [not_le] at hlt
  have w239942 : 1 < O.valuation l := lt_of_le_of_lt hB hlt
  have w308160 : l ≠ 0 := by
    rintro rfl
    rw [map_zero] at w239942
    exact absurd w239942 (not_lt.2 zero_le)
  have w961853 : O.valuation l ≠ 0 := ne_of_gt (lt_trans zero_lt_one w239942)
  set w : σ → Ω := fun j => t j / l with w032782
  have w895881 : t = fun j => l * w j := by
    funext j
    simp only [w]
    rw [mul_div_cancel₀ _ w308160]
  have w538510 : ∀ j, O.valuation (algebraMap Ψ Ω (x j)) ≤ 1 := fun j => (O.valuation_le_one_iff _).2 (hO (x j))
  have hwx : ∀ j, O.valuation (w j - algebraMap Ψ Ω (x j)) < 1 := by
    intro j
    have e : w j - algebraMap Ψ Ω (x j) = (t j - algebraMap Ψ Ω (x j) * l) / l := by
      simp only [w]
      field_simp
    rw [e, map_div₀]
    exact (div_lt_one₀ (lt_trans zero_lt_one w239942)).2 (lt_of_le_of_lt (h j) hlt)
  have w322930 : ∀ j, O.valuation (w j) ≤ 1 := by
    intro j
    have e : w j = (w j - algebraMap Ψ Ω (x j)) + algebraMap Ψ Ω (x j) := by ring
    rw [e]
    exact (O.valuation.map_add _ _).trans (max_le (hwx j).le (w538510 j))
  have hc := w673029 O hO w (fun j => algebraMap Ψ Ω (x j)) w322930 w538510 hwx
  have hF' : aeval (fun j => l * w j) F = 0 := by rw [← w895881]; exact hF
  rw [← sum_homogeneousComponent F, map_sum] at hF'
  have hsum : ∑ i ∈ Finset.range (F.totalDegree + 1), l ^ i * aeval w (homogeneousComponent i F) = 0 := by
    rw [← hF']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w740770 _ i (homogeneousComponent_isHomogeneous i F)]
  rw [Finset.sum_range_succ] at hsum
  have w800715 : O.valuation (∑ i ∈ Finset.range F.totalDegree, l ^ i * aeval w (homogeneousComponent i F)) <
      O.valuation l ^ F.totalDegree := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ w961853) fun i hi => ?_
    rw [map_mul, map_pow]
    calc O.valuation l ^ i * O.valuation (aeval w (homogeneousComponent i F)) ≤ O.valuation l ^ i :=
          mul_le_of_le_one_right' (hc (homogeneousComponent i F)).1
      _ < O.valuation l ^ F.totalDegree := pow_lt_pow_right₀ w239942 (Finset.mem_range.1 hi)
  have htop : O.valuation (aeval w (homogeneousComponent F.totalDegree F)) < 1 := by
    have e : l ^ F.totalDegree * aeval w (homogeneousComponent F.totalDegree F) =
        -(∑ i ∈ Finset.range F.totalDegree, l ^ i * aeval w (homogeneousComponent i F)) := by
      linear_combination hsum
    rw [← Valuation.map_neg, ← e, map_mul, map_pow] at w800715
    by_contra hh
    rw [not_lt] at hh
    exact absurd w800715 (not_lt.2 (le_mul_of_one_le_right' hh))
  set g := algebraMap Ψ Ω (eval x (homogeneousComponent F.totalDegree F)) with hg
  have hgx : aeval (fun j => algebraMap Ψ Ω (x j)) (homogeneousComponent F.totalDegree F) = g :=
    MvPolynomial.aeval_algebraMap_apply Ω x _
  have hg0 : g ≠ 0 := by
    rw [hg]; exact (map_ne_zero _).2 hx
  have hg1 : O.valuation g = 1 := by
    have h1 : O.valuation g ≤ 1 := (O.valuation_le_one_iff _).2 (hO _)
    have h2 : O.valuation g⁻¹ ≤ 1 := by
      rw [O.valuation_le_one_iff, hg, ← map_inv₀]
      exact hO _
    refine le_antisymm h1 ?_
    calc (1 : O.ValueGroup) = O.valuation (g * g⁻¹) := by rw [mul_inv_cancel₀ hg0, map_one]
      _ = O.valuation g * O.valuation g⁻¹ := map_mul _ _ _
      _ ≤ O.valuation g := mul_le_of_le_one_right' h2
  have hd := (hc (homogeneousComponent F.totalDegree F)).2.2
  rw [hgx] at hd
  have e2 : aeval w (homogeneousComponent F.totalDegree F) =
      g + (aeval w (homogeneousComponent F.totalDegree F) - g) := by ring
  rw [e2, Valuation.map_add_eq_of_lt_left _ (by rw [hg1]; exact hd), hg1] at htop
  exact lt_irrefl _ htop

theorem w786802 {σ : Type} [Fintype σ] (m : ℕ) (t : σ → Ω) (hσ : Fintype.card σ ≤ m) :
    ∃ u : Fin m → Ω, (∀ a, u a ∈ Submodule.span k (Set.range t)) ∧
      ∀ O : ValuationSubring Ω, w874281 O t ≤ max 1 (w874281 O u) := by
  classical
  let e : σ ↪ Fin m := (Fintype.equivFin σ).toEmbedding.trans (Fin.castLEEmb hσ)
  refine ⟨Function.extend e t 0, fun a => ?_, fun O => ?_⟩
  · by_cases ha : ∃ i, e i = a
    · obtain ⟨i, rfl⟩ := ha
      rw [e.injective.extend_apply]
      exact Submodule.subset_span (Set.mem_range_self i)
    · rw [Function.extend_apply' _ _ _ ha]
      exact Submodule.zero_mem _
  · refine le_max_of_le_right ?_
    unfold w874281
    refine Finset.sup_le fun i _ => ?_
    have e1 : t i = Function.extend e t 0 (e i) := (e.injective.extend_apply _ _ _).symm
    rw [e1]
    exact Finset.le_sup (f := fun a => O.valuation (Function.extend e t 0 a)) (Finset.mem_univ _)

theorem w898548 [Infinite k] (Ψ : IntermediateField k Ω) (L : IntermediateField Ψ Ω) (m : ℕ)
    (hL : Algebra.trdeg Ψ L ≤ m) (n : ℕ) : ∀ (σ : Type) [Fintype σ] (t : σ → Ω), Fintype.card σ ≤ n →
    (∀ i, t i ∈ L) → ∃ u : Fin m → Ω, (∀ a, u a ∈ Submodule.span k (Set.range t)) ∧
      ∀ O : ValuationSubring Ω, Over Ψ O → w874281 O t ≤ max 1 (w874281 O u) := by
  induction n with
  | zero =>
    intro σ _ t hσ _
    obtain ⟨u, hu, hb⟩ := w786802 (k := k) m t (hσ.trans (Nat.zero_le _))
    exact ⟨u, hu, fun O _ => hb O⟩
  | succ n ih =>
    intro σ _ t hσ w262778
    classical
    by_cases w387345 : Fintype.card σ ≤ m
    · obtain ⟨u, hu, hb⟩ := w786802 (k := k) m t w387345
      exact ⟨u, hu, fun O _ => hb O⟩
    rw [not_le] at w387345
    have w578199 : ¬ AlgebraicIndependent Ψ t := by
      intro hind
      have h2 : AlgebraicIndependent Ψ (fun i => (⟨t i, w262778 i⟩ : L)) :=
        (AlgHom.algebraicIndependent_iff L.val Subtype.val_injective).1 hind
      have h3 := h2.cardinalMk_le_trdeg
      rw [Cardinal.mk_fintype] at h3
      have h4 : (Fintype.card σ : Cardinal) ≤ (m : Cardinal) := h3.trans hL
      exact absurd (by exact_mod_cast h4) (not_le.2 w387345)
    rw [algebraicIndependent_iff] at w578199
    push Not at w578199
    obtain ⟨F, hF0, hF⟩ := w578199
    have w736210 : homogeneousComponent F.totalDegree F ≠ 0 := by
      obtain ⟨e, he, hde⟩ := Finset.exists_mem_eq_sup F.support (support_nonempty.2 hF)
        (fun s => s.sum fun _ e => e)
      intro h0
      have h5 : (homogeneousComponent F.totalDegree F).coeff e = (0 : MvPolynomial σ Ψ).coeff e := by rw [h0]
      have w795580 : e.degree = F.totalDegree := by
        unfold MvPolynomial.totalDegree
        rw [hde]
        rfl
      simp only [coeff_homogeneousComponent, w795580, ↓reduceIte] at h5
      exact (mem_support_iff.1 he) (by simpa using h5)
    have hc : ∃ c : σ → k, eval (fun i => algebraMap k Ψ (c i)) (homogeneousComponent F.totalDegree F) ≠ 0 := by
      by_contra hno
      push Not at hno
      apply w736210
      refine funext_set (fun _ => Set.range (algebraMap k Ψ))
        (fun _ => Set.infinite_range_of_injective (algebraMap k Ψ).injective) fun y hy => ?_
      choose c hc using fun i => Set.mem_univ_pi.1 hy i
      have hy' : y = fun i => algebraMap k Ψ (c i) := funext fun i => (hc i).symm
      rw [hy', hno c, map_zero]
    obtain ⟨c, hc⟩ := hc
    have w802658 : ∃ i0, c i0 ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hc
      have hz : (fun i => algebraMap k Ψ (c i)) = fun _ => 0 := funext fun i => by rw [hno i, map_zero]
      rw [hz, eval_zero', constantCoeff_eq, coeff_homogeneousComponent]
      by_cases hd : F.totalDegree = 0
      · exfalso
        have w807590 := totalDegree_eq_zero_iff_eq_C.1 hd
        rw [w807590, aeval_C, map_eq_zero] at hF0
        exact hF (w807590.trans (by rw [hF0, C_0]))
      · rw [ite_eq_right_iff]
        intro w911673
        exact absurd (by rw [← w911673, map_zero]) hd
    obtain ⟨i0, w802658⟩ := w802658
    have w713276 : algebraMap k Ω (c i0) ≠ 0 := (map_ne_zero _).2 w802658
    have w394241 : ∀ a : k, algebraMap k Ω a ∈ L := fun a => by
      rw [IsScalarTower.algebraMap_apply k Ψ Ω]
      exact L.algebraMap_mem _
    set l := t i0 * (algebraMap k Ω (c i0))⁻¹ with hl
    let s : {j // j ≠ i0} → Ω := fun j => t j - algebraMap k Ω (c j) * l
    have hsL : ∀ j, s j ∈ L := fun j =>
      L.sub_mem (w262778 j) (L.mul_mem (w394241 _) (L.mul_mem (w262778 i0) (L.inv_mem (w394241 _))))
    have hcard : Fintype.card {j // j ≠ i0} ≤ n := by
      have := Fintype.card_subtype_lt (p := fun j => j ≠ i0) (x := i0) (by simp)
      omega
    obtain ⟨u, hu, hb⟩ := ih {j // j ≠ i0} s hcard hsL
    refine ⟨u, fun a => ?_, fun O hO => ?_⟩
    · refine Submodule.span_le.2 ?_ (hu a)
      rintro _ ⟨j, rfl⟩
      have e : s j = t j - (c j / c i0) • t i0 := by
        simp only [s, l, Algebra.smul_def, map_div₀]
        ring
      rw [e]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i0, rfl⟩))
    · have w257862 : ∀ a : k, O.valuation (algebraMap k Ω a) ≤ 1 := fun a => by
        rw [O.valuation_le_one_iff, IsScalarTower.algebraMap_apply k Ψ Ω]
        exact hO _
      have w496850 : ∀ j, O.valuation (t j - algebraMap k Ω (c j) * l) ≤ max 1 (w874281 O u) := by
        intro j
        by_cases hj : j = i0
        · subst hj
          have e : t j - algebraMap k Ω (c j) * l = 0 := by
            rw [hl, mul_left_comm, mul_inv_cancel₀ w713276, mul_one, sub_self]
          rw [e, map_zero]
          exact zero_le
        · exact (Finset.le_sup (f := fun j => O.valuation (s j)) (Finset.mem_univ ⟨j, hj⟩)).trans (hb O hO)
      have w894817 : O.valuation l ≤ max 1 (w874281 O u) := by
        refine w220478 Ψ t F hF0 (fun i => algebraMap k Ψ (c i)) hc O hO l _ (le_max_left _ _)
          fun j => ?_
        rw [← IsScalarTower.algebraMap_apply k Ψ Ω]
        exact w496850 j
      unfold w874281
      refine Finset.sup_le fun j _ => ?_
      have e : t j = (t j - algebraMap k Ω (c j) * l) + algebraMap k Ω (c j) * l := by ring
      rw [e]
      refine (O.valuation.map_add _ _).trans (max_le (w496850 j) ?_)
      rw [map_mul]
      exact (mul_le_of_le_one_left' (w257862 _)).trans w894817
theorem w721912 [Infinite k] [Fintype ι] (Ψ : IntermediateField k Ω) (t : ι → Ω) {m : ℕ} (hm : v159054 Ψ (Set.range t) = m) :
    ∃ u : Fin m → Ω, (∀ a, u a ∈ Submodule.span k (Set.range t)) ∧
      ∀ O : ValuationSubring Ω, Over Ψ O → w874281 O t ≤ max 1 (w874281 O u) :=
  w898548 Ψ (adjoin Ψ (Set.range t)) m hm.le (Fintype.card ι) ι t le_rfl
    (fun i => subset_adjoin Ψ _ (Set.mem_range_self i))
theorem w302855 [Fintype ι] (O : ValuationSubring Ω) (u : ι → Ω) (x : Ω) (e : ℕ)
    (h : O.valuation x ≤ max 1 (w874281 O u) ^ e) : ∃ w : Ω, w ≠ 0 ∧ (w = 1 ∨ ∃ j, w = u j) ∧ x * (w ^ e)⁻¹ ∈ O := by
  classical
  by_cases h1 : w874281 O u ≤ 1
  · refine ⟨1, one_ne_zero, Or.inl rfl, ?_⟩
    rw [max_eq_left h1, one_pow] at h
    simpa using (O.valuation_le_one_iff x).1 h
  · have w860464 : 1 < w874281 O u := lt_of_not_ge h1
    have w713276 : (Finset.univ : Finset ι).Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty] at hn
      apply h1
      simp [w874281, hn]
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ w713276 (fun i => O.valuation (u i))
    have w573381 : w874281 O u = O.valuation (u j) := hj
    have hpos : 0 < O.valuation (u j) := lt_trans zero_lt_one (w573381 ▸ w860464)
    have w575102 : u j ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hpos
      exact lt_irrefl _ hpos
    refine ⟨u j, w575102, Or.inr ⟨j, rfl⟩, ?_⟩
    rw [← O.valuation_le_one_iff, map_mul, map_inv₀, map_pow]
    rw [max_eq_right w860464.le, w573381] at h
    rw [mul_inv_le_iff₀ (pow_pos hpos e), one_mul]
    exact h

theorem w192135 (u : ι → Ω) (P : MvPolynomial (Option ι) k) (d : ℕ) :
    ∃ c : MvPolynomial ι k, c.totalDegree ≤ d ∧
      (aeval (fun o : Option ι => Polynomial.X * Polynomial.C (o.elim 1 u)) P).coeff d = aeval u c := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial s a =>
    have w795580 : s.degree = s none + s.some.degree := by
      exact Finsupp.sum_option_index s (fun _ n => n) (fun _ => rfl) (fun _ _ _ => rfl)
    have w728137 : (s.prod fun o n => (Polynomial.X * Polynomial.C (o.elim 1 u)) ^ n) =
        Polynomial.C (s.some.prod fun i n => u i ^ n) * Polynomial.X ^ s.degree := by
      rw [Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      simp only [Option.elim_none, Option.elim_some, map_one, mul_one]
      have hX : (s.some.prod fun _ n => (Polynomial.X : Polynomial Ω) ^ n) = Polynomial.X ^ s.some.degree := by
        simp [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
      have hm : (s.some.prod fun a n => (Polynomial.X * Polynomial.C (u a)) ^ n) =
          (s.some.prod fun _ n => (Polynomial.X : Polynomial Ω) ^ n) * s.some.prod fun a n => Polynomial.C (u a) ^ n := by
        rw [← Finsupp.prod_mul]
        simp only [mul_pow]
      rw [hm, hX, map_finsuppProd, w795580, pow_add]
      simp only [map_pow]
      ring
    refine ⟨if s.degree = d then monomial s.some a else 0, ?_, ?_⟩
    · split_ifs with hs
      · refine (totalDegree_monomial_le _ _).trans ?_
        rw [← hs, w795580]
        show s.some.degree ≤ _
        omega
      · simp
    · rw [aeval_monomial, w728137, Polynomial.algebraMap_apply, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_C_mul_X_pow]
      split_ifs with h1 h2 h2
      · rw [aeval_monomial]
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
  | add p q hp hq =>
    obtain ⟨c1, h1, e1⟩ := hp
    obtain ⟨c2, h2, e2⟩ := hq
    refine ⟨c1 + c2, (totalDegree_add _ _).trans (max_le h1 h2), ?_⟩
    rw [map_add, Polynomial.coeff_add, e1, e2, map_add]


theorem w347902 [Fintype ι] (u : ι → Ω) (x : Ω) (e : ℕ) (h : ∀ O : ValuationSubring Ω, Over k O →
    O.valuation x ≤ max 1 (w874281 O u) ^ e) :
    IsIntegral (Algebra.adjoin k (Set.range fun o : Option ι =>
      algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.X * Polynomial.C (o.elim 1 u))))
      (algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.X ^ e * Polynomial.C x)) := by
  have hC : ∀ c : Ω, algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.C c) = algebraMap Ω (RatFunc Ω) c := by
    intro c
    rw [IsScalarTower.algebraMap_apply Ω (Polynomial Ω) (RatFunc Ω)]
    rfl
  rw [w466619]
  intro O' hA
  have hO : Over k (O'.comap (algebraMap Ω (RatFunc Ω))) := by
    intro c
    show algebraMap Ω (RatFunc Ω) (algebraMap k Ω c) ∈ O'
    rw [← IsScalarTower.algebraMap_apply]
    exact hA _ (Subalgebra.algebraMap_mem _ c)
  obtain ⟨w, hw0, hw, hx⟩ := w302855 _ u x e (h _ hO)
  have w815067 : algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.X * Polynomial.C w) ∈ O' := by
    rcases hw with rfl | ⟨j, rfl⟩
    · exact hA _ (Algebra.subset_adjoin ⟨none, rfl⟩)
    · exact hA _ (Algebra.subset_adjoin ⟨some j, rfl⟩)
  have hx' : algebraMap Ω (RatFunc Ω) (x * (w ^ e)⁻¹) ∈ O' := hx
  have e1 : (Polynomial.X * Polynomial.C w) ^ e * Polynomial.C (x * (w ^ e)⁻¹) = Polynomial.X ^ e * Polynomial.C x := by
    rw [mul_pow, mul_assoc, ← map_pow, ← map_mul]
    congr 2
    field_simp
  rw [← e1, map_mul, map_pow, hC]
  exact mul_mem (pow_mem w815067 e) hx'

theorem w774440 [Fintype ι] (u : ι → Ω) (x : Ω) (e : ℕ) (h : ∀ O : ValuationSubring Ω, Over k O →
    O.valuation x ≤ max 1 (w874281 O u) ^ e) : ∃ (n : ℕ) (c : ℕ → MvPolynomial ι k), 0 < n ∧
    (∀ i, (c i).totalDegree ≤ e * (n - i)) ∧ x ^ n = ∑ i ∈ Finset.range n, aeval u (c i) * x ^ i := by
  classical
  obtain ⟨p, hp, hpe⟩ := w347902 u x e h
  have hmem : ∀ i, ∃ P : MvPolynomial (Option ι) k, aeval (fun o : Option ι =>
      algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.X * Polynomial.C (o.elim 1 u))) P = (p.coeff i : RatFunc Ω) := by
    have hsub : ∀ y ∈ Algebra.adjoin k (Set.range fun o : Option ι =>
        algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.X * Polynomial.C (o.elim 1 u))),
        ∃ P : MvPolynomial (Option ι) k, aeval (fun o : Option ι =>
          algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.X * Polynomial.C (o.elim 1 u))) P = y := by
      intro y hy
      rw [Algebra.adjoin_range_eq_range_aeval] at hy
      exact hy
    intro i
    exact hsub _ (p.coeff i).2
  choose P hP using hmem
  have hG : ∀ Q : MvPolynomial (Option ι) k, aeval (fun o : Option ι =>
      algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.X * Polynomial.C (o.elim 1 u))) Q =
      algebraMap (Polynomial Ω) (RatFunc Ω) (aeval (fun o : Option ι => Polynomial.X * Polynomial.C (o.elim 1 u)) Q) := by
    intro Q
    exact MvPolynomial.aeval_algebraMap_apply (B := RatFunc Ω) _ Q
  have hN : 0 < p.natDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [hp.natDegree_eq_zero] at h0
    rw [h0, Polynomial.eval₂_one] at hpe
    exact one_ne_zero hpe
  have h2 := hpe
  rw [hp.as_sum] at h2
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
    Polynomial.eval₂_C] at h2
  have h3 : (algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.X ^ e * Polynomial.C x)) ^ p.natDegree +
      ∑ i ∈ Finset.range p.natDegree, algebraMap (Polynomial Ω) (RatFunc Ω)
        (aeval (fun o : Option ι => Polynomial.X * Polynomial.C (o.elim 1 u)) (P i)) *
        (algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.X ^ e * Polynomial.C x)) ^ i = 0 := by
    rw [← h2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hG, hP]
    rfl
  have key : (Polynomial.X ^ e * Polynomial.C x) ^ p.natDegree +
      ∑ i ∈ Finset.range p.natDegree, aeval (fun o : Option ι => Polynomial.X * Polynomial.C (o.elim 1 u)) (P i) *
        (Polynomial.X ^ e * Polynomial.C x) ^ i = 0 := by
    apply RatFunc.algebraMap_injective Ω
    rw [map_zero, ← h3, map_add, map_sum, map_pow]
    simp only [map_mul, map_pow]
  have hcd := fun i => w192135 u (P i) (e * (p.natDegree - i))
  choose c hc1 w009678 using hcd
  refine ⟨p.natDegree, fun i => -c i, hN, fun i => by rw [totalDegree_neg]; exact hc1 i, ?_⟩
  have hY : ∀ i, (Polynomial.X ^ e * Polynomial.C x) ^ i = Polynomial.C (x ^ i) * Polynomial.X ^ (e * i) := by
    intro i
    rw [mul_pow, ← pow_mul, ← map_pow, mul_comm]
  have w220495 : ∀ i ∈ Finset.range p.natDegree,
      (aeval (fun o : Option ι => Polynomial.X * Polynomial.C (o.elim 1 u)) (P i) *
        (Polynomial.X ^ e * Polynomial.C x) ^ i).coeff (e * p.natDegree) = aeval u (c i) * x ^ i := by
    intro i hi
    have hi' : i < p.natDegree := Finset.mem_range.1 hi
    have he : e * p.natDegree = e * (p.natDegree - i) + e * i := by
      rw [← mul_add, Nat.sub_add_cancel hi'.le]
    rw [hY, mul_comm (Polynomial.C _), ← mul_assoc, Polynomial.coeff_mul_C, he, Polynomial.coeff_mul_X_pow, w009678]
  have w639332 := congrArg (fun q => Polynomial.coeff q (e * p.natDegree)) key
  simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at w639332
  rw [Finset.sum_congr rfl w220495, hY, Polynomial.coeff_C_mul_X_pow] at w639332
  simp only [↓reduceIte] at w639332
  simp only [map_neg, neg_mul, Finset.sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left w639332
theorem w444833 {m d : ℕ} (u : Fin m → Ω) (e : Fin d → Ω) (N : ℕ) :
    Module.rank k (Submodule.span k {a | ∃ (Q : MvPolynomial (Fin m) k) (i : Fin d), Q.totalDegree ≤ N ∧
      a = aeval u Q * e i}) ≤ ((d * (N + m).choose m : ℕ) : Cardinal) := by
  classical
  set A : Finset (Fin (m + 1) →₀ ℕ) := (Finset.univ : Finset (Fin (m + 1))).finsuppAntidiag N with hA
  set S : Finset Ω := (A ×ˢ (Finset.univ : Finset (Fin d))).image
    fun p => (∏ a : Fin m, u a ^ p.1 a.succ) * e p.2 with hS
  have hsub : Submodule.span k {a | ∃ (Q : MvPolynomial (Fin m) k) (i : Fin d), Q.totalDegree ≤ N ∧
      a = aeval u Q * e i} ≤ Submodule.span k (S : Set Ω) := by
    rw [Submodule.span_le]
    rintro a ⟨Q, i, hQ, rfl⟩
    rw [SetLike.mem_coe, Q.as_sum]
    rw [map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun s hs => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_assoc, ← Algebra.smul_def]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have w795580 : ∑ a, s a ≤ N := by
      have := le_totalDegree hs
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
      omega
    refine Finset.mem_image.2 ⟨(Finsupp.cons (N - ∑ a, s a) s, i), ?_, ?_⟩
    · refine Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
      rw [hA, Finset.mem_finsuppAntidiag]
      refine ⟨?_, Finset.subset_univ _⟩
      rw [Fin.sum_univ_succ, Finsupp.cons_zero]
      simp only [Finsupp.cons_succ]
      omega
    · simp only [Finsupp.cons_succ]
  calc Module.rank k _ ≤ Module.rank k (Submodule.span k (S : Set Ω)) := Submodule.rank_mono hsub
    _ ≤ S.card := rank_span_finset_le S
    _ ≤ ((d * (N + m).choose m : ℕ) : Cardinal) := by
      refine Nat.cast_le.2 (Finset.card_image_le.trans ?_)
      rw [Finset.card_product, hA, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ,
        Finset.card_univ, Fintype.card_fin, Fintype.card_fin, mul_comm]
      rw [show m + 1 + N - 1 = N + m by omega, Nat.choose_symm_add]

theorem w718435 {m : ℕ} (u : Fin m → Ω) (x : Ω) (n : ℕ) (c : ℕ → MvPolynomial (Fin m) k)
    (heq : x ^ n = ∑ i ∈ Finset.range n, aeval u (c i) * x ^ i) : IsIntegral (adjoin k (Set.range u)) x := by
  have hmem : ∀ i, aeval u (c i) ∈ adjoin k (Set.range u) := fun i =>
    IntermediateField.algebra_adjoin_le_adjoin k _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨c i, rfl⟩)
  refine ⟨Polynomial.X ^ n + -∑ i : Fin n, Polynomial.C (⟨aeval u (c i), hmem i⟩ : adjoin k (Set.range u)) *
    Polynomial.X ^ (i : ℕ), ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    rw [Polynomial.degree_neg]
    exact Polynomial.degree_sum_fin_lt _
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_neg, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    rw [heq, ← Fin.sum_univ_eq_sum_range (fun i => aeval u (c i) * x ^ i)]
    simp [IntermediateField.algebraMap_apply]

theorem w410030 {m : ℕ} (u : Fin m → Ω) (Y : Finset Ω) (hY : ∀ y ∈ Y, y ∈ adjoin k (Set.range u)) :
    ∃ D ∈ Algebra.adjoin k (Set.range u), D ≠ 0 ∧ ∀ y ∈ Y, D * y ∈ Algebra.adjoin k (Set.range u) := by
  classical
  induction Y using Finset.induction_on with
  | empty => exact ⟨1, Subalgebra.one_mem _, one_ne_zero, by simp⟩
  | insert y Y hy ih =>
    obtain ⟨D, hD, hD0, w060523⟩ := ih (fun z hz => hY z (Finset.mem_insert_of_mem hz))
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 (hY _ (Finset.mem_insert_self _ _))
    by_cases hs0 : s = 0
    · refine ⟨D, hD, hD0, ?_⟩
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · simp [hs0]
      · exact w060523 z hz
    · refine ⟨D * s, Subalgebra.mul_mem _ hD hs, mul_ne_zero hD0 hs0, ?_⟩
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · rw [mul_assoc, mul_div_cancel₀ _ hs0]
        exact Subalgebra.mul_mem _ hD hr
      · rw [mul_right_comm]
        exact Subalgebra.mul_mem _ (w060523 z hz) hs

theorem w353971 [Fintype ι] {m : ℕ} (u : Fin m → Ω) (t : ι → Ω)
    (hint : ∀ j, IsIntegral (adjoin k (Set.range u)) (t j)) (s : Finset Ω)
    (hs : ∀ x ∈ s, x ∈ adjoin k (Set.range u ∪ Set.range t)) :
    ∃ d, d ≤ (adjoin k (Set.range u)).relfinrank (adjoin k (Set.range u ∪ Set.range t)) ∧ ∃ e : Fin d → Ω,
      ∀ x ∈ s, ∃ P : Fin d → MvPolynomial (Fin m) k, x = ∑ i, aeval u (P i) * e i := by
  classical
  have hle : adjoin k (Set.range u) ≤ adjoin k (Set.range u ∪ Set.range t) :=
    adjoin.mono k _ _ Set.subset_union_left
  have hL : extendScalars hle = adjoin (adjoin k (Set.range u)) (Set.range u ∪ Set.range t) :=
    extendScalars_adjoin hle
  have : FiniteDimensional (adjoin k (Set.range u)) (extendScalars hle) := by
    rw [hL]
    apply IntermediateField.finiteDimensional_adjoin
    rintro x (⟨a, rfl⟩ | ⟨j, rfl⟩)
    · exact (isIntegral_algebraMap : IsIntegral (adjoin k (Set.range u))
        (algebraMap (adjoin k (Set.range u)) Ω ⟨u a, subset_adjoin k _ ⟨a, rfl⟩⟩))
    · exact hint j
  have : Module.Free (adjoin k (Set.range u)) (extendScalars hle) := Module.Free.of_divisionRing _ _
  let b := Module.finBasis (adjoin k (Set.range u)) (extendScalars hle)
  refine ⟨Module.finrank (adjoin k (Set.range u)) (extendScalars hle), (relfinrank_eq_finrank_of_le hle).ge, ?_⟩
  have hx : ∀ x ∈ s, x ∈ extendScalars hle := fun x hx => hs x hx
  let co : Ω → Fin (Module.finrank (adjoin k (Set.range u)) (extendScalars hle)) → adjoin k (Set.range u) :=
    fun x i => if h : x ∈ extendScalars hle then b.repr ⟨x, h⟩ i else 0
  obtain ⟨D, hD, hD0, w060523⟩ := w410030 u
    (Finset.image (fun p : Ω × Fin _ => ((co p.1 p.2 : adjoin k (Set.range u)) : Ω)) (s ×ˢ Finset.univ))
    (by
      intro y hy
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
      exact (co p.1 p.2).2)
  refine ⟨fun i => (b i : Ω) / D, fun x hxs => ?_⟩
  have key : ∀ i, ∃ P : MvPolynomial (Fin m) k, aeval u P = D * (co x i : Ω) := fun i => by
    have := w060523 _ (Finset.mem_image.2 ⟨(x, i), Finset.mem_product.2 ⟨hxs, Finset.mem_univ _⟩, rfl⟩)
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP⟩
  choose P hP using key
  refine ⟨P, ?_⟩
  simp_rw [hP]
  have hsum := b.sum_repr ⟨x, hx x hxs⟩
  have hx' : x = ∑ i, (co x i : Ω) * (b i : Ω) := by
    conv_lhs => rw [show x = ((⟨x, hx x hxs⟩ : extendScalars hle) : Ω) from rfl, ← hsum]
    have hmem : x ∈ adjoin k (Set.range u ∪ Set.range t) := hs x hxs
    simp [co, hx x hxs, hmem, Algebra.smul_def]
  rw [show (∑ i, D * (co x i : Ω) * ((b i : Ω) / D)) = ∑ i, (co x i : Ω) * (b i : Ω) from
    Finset.sum_congr rfl fun i _ => by field_simp]
  exact hx'

theorem w997486 [Fintype ι] {m : ℕ} (u : Fin m → Ω) (t : ι → Ω) (n : ι → ℕ)
    (c : ι → ℕ → MvPolynomial (Fin m) k) (hn : ∀ j, 0 < n j) (hc : ∀ j i, (c j i).totalDegree ≤ 1 * (n j - i))
    (heq : ∀ j, t j ^ n j = ∑ i ∈ Finset.range (n j), aeval u (c j i) * t j ^ i) (j : ι) (N : ℕ) (x : Ω)
    (hx : x ∈ Submodule.span k {a | ∃ (Q : MvPolynomial (Fin m) k) (γ : ι → ℕ),
      (∀ j, γ j < n j) ∧ Q.totalDegree + ∑ j, γ j ≤ N ∧ a = aeval u Q * ∏ j, t j ^ γ j}) :
    t j * x ∈ Submodule.span k {a | ∃ (Q : MvPolynomial (Fin m) k) (γ : ι → ℕ),
      (∀ j, γ j < n j) ∧ Q.totalDegree + ∑ j, γ j ≤ N + 1 ∧
        a = aeval u Q * ∏ j, t j ^ γ j} := by
  classical
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
  | mem a ha =>
    obtain ⟨Q, γ, hγ, w795580, rfl⟩ := ha
    have w743720 : ∀ v : ℕ, (∏ j', t j' ^ Function.update γ j v j') =
        t j ^ v * ∏ j' ∈ Finset.univ.erase j, t j' ^ γ j' := by
      intro v
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      simp only [Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro x hx
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    have w523968 : ∀ v : ℕ, (∑ j', Function.update γ j v j') = v + ∑ j' ∈ Finset.univ.erase j, γ j' := by
      intro v
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [Function.update_self]
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    have w891441 : ∀ v, v < n j → ∀ j', Function.update γ j v j' < n j' := by
      intro v w573381 j'
      by_cases h : j' = j
      · subst h; simp [w573381]
      · rw [Function.update_of_ne h]; exact hγ j'
    have e0 := w743720 (γ j)
    have s0 := w523968 (γ j)
    rw [Function.update_eq_self] at e0 s0
    by_cases hlt : γ j + 1 < n j
    · refine Submodule.subset_span ⟨Q, Function.update γ j (γ j + 1), w891441 _ hlt, ?_, ?_⟩
      · rw [w523968]; omega
      · rw [w743720, e0, pow_succ']; ring
    · have hj : γ j + 1 = n j := by have := hγ j; omega
      have : t j * (aeval u Q * ∏ j', t j' ^ γ j') = ∑ i ∈ Finset.range (n j),
          aeval u (Q * c j i) * ∏ j', t j' ^ Function.update γ j i j' := by
        simp only [w743720, map_mul]
        rw [e0, show t j * (aeval u Q * (t j ^ γ j * ∏ j' ∈ Finset.univ.erase j, t j' ^ γ j')) =
          aeval u Q * t j ^ (γ j + 1) * ∏ j' ∈ Finset.univ.erase j, t j' ^ γ j' by ring, hj, heq,
          Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [this]
      refine Submodule.sum_mem _ (fun i hi => Submodule.subset_span ⟨Q * c j i, Function.update γ j i,
        w891441 _ (Finset.mem_range.1 hi), ?_, rfl⟩)
      have hi' := Finset.mem_range.1 hi
      have h1 := MvPolynomial.totalDegree_mul Q (c j i)
      have h2 := hc j i
      rw [w523968]
      omega

theorem w650085 [Fintype ι] {m : ℕ} (u : Fin m → Ω) (t : ι → Ω) (n : ι → ℕ)
    (c : ι → ℕ → MvPolynomial (Fin m) k) (hn : ∀ j, 0 < n j) (hc : ∀ j i, (c j i).totalDegree ≤ 1 * (n j - i))
    (heq : ∀ j, t j ^ n j = ∑ i ∈ Finset.range (n j), aeval u (c j i) * t j ^ i) (P : MvPolynomial ι k) (q : ℕ)
    (hq : P.totalDegree ≤ q) :
    aeval t P ∈ Submodule.span k {a | ∃ (Q : MvPolynomial (Fin m) k) (γ : ι → ℕ),
      (∀ j, γ j < n j) ∧ Q.totalDegree + ∑ j, γ j ≤ q ∧ a = aeval u Q * ∏ j, t j ^ γ j} := by
  classical
  have mono : ∀ N N', N ≤ N' → ∀ x, x ∈ Submodule.span k {a | ∃ (Q : MvPolynomial (Fin m) k) (γ : ι → ℕ),
      (∀ j, γ j < n j) ∧ Q.totalDegree + ∑ j, γ j ≤ N ∧ a = aeval u Q * ∏ j, t j ^ γ j} →
      x ∈ Submodule.span k {a | ∃ (Q : MvPolynomial (Fin m) k) (γ : ι → ℕ),
      (∀ j, γ j < n j) ∧ Q.totalDegree + ∑ j, γ j ≤ N' ∧ a = aeval u Q * ∏ j, t j ^ γ j} := by
    intro N N' h x hx
    refine Submodule.span_mono ?_ hx
    rintro a ⟨Q, γ, h1, h2, h3⟩
    exact ⟨Q, γ, h1, h2.trans h, h3⟩
  have w462571 : ∀ j b N x, x ∈ Submodule.span k {a | ∃ (Q : MvPolynomial (Fin m) k) (γ : ι → ℕ),
      (∀ j, γ j < n j) ∧ Q.totalDegree + ∑ j, γ j ≤ N ∧ a = aeval u Q * ∏ j, t j ^ γ j} →
      t j ^ b * x ∈ Submodule.span k {a | ∃ (Q : MvPolynomial (Fin m) k) (γ : ι → ℕ),
      (∀ j, γ j < n j) ∧ Q.totalDegree + ∑ j, γ j ≤ N + b ∧ a = aeval u Q * ∏ j, t j ^ γ j} := by
    intro j b
    induction b with
    | zero => intro N x hx; simpa using hx
    | succ b ih =>
      intro N x hx
      rw [pow_succ', mul_assoc, ← add_assoc]
      exact w997486 u t n c hn hc heq j (N + b) _ (ih N x hx)
  have w728137 : ∀ (s : Finset ι) (δ : ι → ℕ), (∏ j ∈ s, t j ^ δ j) ∈ Submodule.span k {a | ∃ (Q : MvPolynomial (Fin m) k) (γ : ι → ℕ),
      (∀ j, γ j < n j) ∧ Q.totalDegree + ∑ j, γ j ≤ (∑ j ∈ s, δ j) ∧ a = aeval u Q * ∏ j, t j ^ γ j} := by
    intro s δ
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact Submodule.subset_span ⟨1, 0, fun j => hn j, by simp, by simp⟩
    | insert b s hb ih =>
      rw [Finset.prod_insert hb, Finset.sum_insert hb, add_comm (δ b)]
      exact w462571 b (δ b) _ _ ih
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ (fun s hs => ?_)
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  rw [Finsupp.prod_fintype s (fun i e => t i ^ e) (by simp)]
  have hle := MvPolynomial.le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (by simp)] at hle
  exact mono _ _ (hle.trans hq) _ (w728137 Finset.univ s)

theorem v894845 [Fintype ι] {m : ℕ} (u : Fin m → Ω) (t : ι → Ω) (h : ∀ O : ValuationSubring Ω, Over k O →
    w874281 O t ≤ max 1 (w874281 O u)) : ∃ c, ∀ q, Module.rank k (Submodule.span k {a | ∃ P : MvPolynomial ι k,
      P.totalDegree ≤ q ∧ a = aeval t P}) ≤ ((adjoin k (Set.range u)).relfinrank (adjoin k (Set.range u ∪ Set.range t)) *
        (q + c + m).choose m : ℕ) := by
  classical
  have hx : ∀ j, ∃ (n : ℕ) (c : ℕ → MvPolynomial (Fin m) k), 0 < n ∧
      (∀ i, (c i).totalDegree ≤ 1 * (n - i)) ∧ t j ^ n = ∑ i ∈ Finset.range n, aeval u (c i) * t j ^ i := by
    intro j
    refine w774440 u (t j) 1 (fun O hO => ?_)
    rw [pow_one]
    refine le_trans ?_ (h O hO)
    unfold w874281
    exact Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ j)
  choose n c0 hn hc heq using hx
  have hint : ∀ j, IsIntegral (adjoin k (Set.range u)) (t j) := fun j =>
    w718435 u (t j) (n j) (c0 j) (heq j)
  set G := Fintype.piFinset fun j => Finset.range (n j) with hG
  obtain ⟨d, hd, e, he⟩ := w353971 u t hint (G.image fun γ => ∏ j, t j ^ γ j) (by
    intro x hx
    obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 hx
    exact prod_mem fun j _ => pow_mem (subset_adjoin k (Set.range u ∪ Set.range t) (Or.inr ⟨j, rfl⟩)) _)
  have hP : ∀ γ ∈ G, ∃ P : Fin d → MvPolynomial (Fin m) k, ∏ j, t j ^ γ j = ∑ i, aeval u (P i) * e i :=
    fun γ hγ => he _ (Finset.mem_image_of_mem _ hγ)
  choose! P hP using hP
  obtain ⟨c, hcb⟩ : ∃ c, ∀ γ ∈ G, ∀ i, (P γ i).totalDegree ≤ c :=
    ⟨(G ×ˢ (Finset.univ : Finset (Fin d))).sup fun p : (ι → ℕ) × Fin d => (P p.1 p.2).totalDegree,
      fun γ hγ i => Finset.le_sup (f := fun p : (ι → ℕ) × Fin d => (P p.1 p.2).totalDegree) (b := (γ, i))
        (Finset.mem_product.2 ⟨hγ, Finset.mem_univ i⟩)⟩
  refine ⟨c, fun q => ?_⟩
  refine le_trans (Submodule.rank_mono ?_) (le_trans (w444833 (k := k) u e (q + c))
    (Nat.cast_le.2 (Nat.mul_le_mul_right _ hd)))
  refine Submodule.span_le.2 ?_
  rintro a ⟨P0, hP0, rfl⟩
  have hmem := w650085 u t n c0 hn hc heq P0 q hP0
  refine (Submodule.span_le.2 ?_) hmem
  rintro b ⟨Q, γ, hγ, w795580, rfl⟩
  have w412933 : γ ∈ G := Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 (hγ j)
  rw [hP γ w412933, Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨Q * P γ i, i, ?_, ?_⟩
  · have h1 : (P γ i).totalDegree ≤ c := hcb γ w412933 i
    exact le_trans (totalDegree_mul _ _) (by omega)
  · rw [map_mul, mul_assoc]
open Filter Asymptotics Topology in
theorem w510093 (s r m e : ℕ) (h : ∀ Q : ℕ, s * (Q + m).choose m ≤ r * (Q + e + m).choose m) : s ≤ r := by
  have hA : (fun Q : ℕ => (((Q + e + m).choose m : ℕ) : ℝ)) ~[atTop]
      (fun Q : ℕ => (((Q + e + m : ℕ) : ℝ) ^ m / (m.factorial : ℝ))) :=
    (isEquivalent_choose m).comp_tendsto (tendsto_add_atTop_nat (e + m) |>.congr (fun Q => by omega))
  have hB : (fun Q : ℕ => (((Q + m).choose m : ℕ) : ℝ)) ~[atTop]
      (fun Q : ℕ => (((Q + m : ℕ) : ℝ) ^ m / (m.factorial : ℝ))) :=
    (isEquivalent_choose m).comp_tendsto (tendsto_add_atTop_nat m)
  have w745081 : (fun Q : ℕ => ((Q + e + m : ℕ) : ℝ)) ~[atTop] (fun Q : ℕ => ((Q + m : ℕ) : ℝ)) := by
    unfold IsEquivalent
    have : ((fun Q : ℕ => ((Q + e + m : ℕ) : ℝ)) - fun Q : ℕ => ((Q + m : ℕ) : ℝ)) = fun _ => (e : ℝ) := by
      funext Q; simp only [Pi.sub_apply]; push_cast; ring
    rw [this, isLittleO_const_left]
    right
    exact tendsto_norm_atTop_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat m))
  have hC := (w745081.pow m).div (IsEquivalent.refl (u := fun _ : ℕ => (m.factorial : ℝ)))
  have hAB := hA.trans (hC.trans hB.symm)
  have hz : ∀ᶠ Q : ℕ in atTop, (((Q + m).choose m : ℕ) : ℝ) ≠ 0 :=
    Eventually.of_forall fun Q => by
      have := Nat.choose_pos (n := Q + m) (k := m) (by omega)
      positivity
  have key := (isEquivalent_iff_tendsto_one hz).mp hAB
  have hle : ∀ Q : ℕ, (s : ℝ) ≤ r * ((fun Q : ℕ => (((Q + e + m).choose m : ℕ) : ℝ)) /
      (fun Q : ℕ => (((Q + m).choose m : ℕ) : ℝ))) Q := by
    intro Q
    have hpos : (0 : ℝ) < ((Q + m).choose m : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
    simp only [Pi.div_apply]
    rw [mul_div_assoc', le_div_iff₀ hpos]
    exact_mod_cast h Q
  have : (s : ℝ) ≤ r * 1 := ge_of_tendsto (key.const_mul (r : ℝ)) (Eventually.of_forall hle)
  exact_mod_cast (by simpa using this)

theorem w168483 (m' Q : ℕ) :
    ∑ j ∈ Finset.range (Q + 1), (m' + j).choose j = (Q + m' + 1).choose (m' + 1) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (m' + (Q + 1)).choose (Q + 1) = (Q + m' + 1).choose m' := by
      rw [show m' + (Q + 1) = Q + m' + 1 by ring]
      exact Nat.choose_symm_of_eq_add (by ring)
    rw [h1, show Q + 1 + m' + 1 = (Q + m' + 1) + 1 by ring, Nat.choose_succ_succ (Q + m' + 1) m', add_comm]

theorem w604450 (m Q : ℕ) : (Q + m).choose m ≤ ((Finset.range (Q + 1)).biUnion fun j =>
    (Finset.univ : Finset (Fin m)).finsuppAntidiag j).card := by
  rw [Finset.card_biUnion]
  · simp only [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]
    cases m with
    | zero =>
      have h0 := Finset.single_le_sum (f := fun j => (0 + j - 1).choose j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.succ_pos Q))
      simpa using h0
    | succ m' =>
      have hs := w168483 m' Q
      have hc : ∀ j ∈ Finset.range (Q + 1), (m' + 1 + j - 1).choose j = (m' + j).choose j := by
        intro j _
        rw [show m' + 1 + j - 1 = m' + j by omega]
      rw [Finset.sum_congr rfl hc, hs, show Q + (m' + 1) = Q + m' + 1 by ring]
  · intro x _ y _ hxy
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro f hfx hfy
    rw [Finset.mem_finsuppAntidiag] at hfx hfy
    exact hxy (hfx.1.symm.trans hfy.1)

theorem w920095 {m : ℕ} (u u' : Fin m → Ω) (hu : AlgebraicIndependent k u) (B : IntermediateField k Ω)
    (h₁ : ∀ a, u a ∈ B) (h₂ : ∀ a, u' a ∈ B) (hs : 0 < (adjoin k (Set.range u')).relfinrank B) :
    AlgebraicIndependent k u' := by
  set A' := adjoin k (Set.range u') with hA'
  have h : A' ≤ B := adjoin_le_iff.mpr (by rintro _ ⟨a, rfl⟩; exact h₂ a)
  rw [relfinrank_eq_finrank_of_le h] at hs
  have : Module.Finite A' (extendScalars h) := Module.finite_of_finrank_pos hs
  have : Algebra.IsAlgebraic A' (extendScalars h) := Algebra.IsAlgebraic.of_finite _ _
  have w627932 : Algebra.trdeg A' (extendScalars h) = 0 := trdeg_eq_zero
  have w081924 := trdeg_add_eq k A' (A := extendScalars h)
  rw [w627932, add_zero] at w081924
  let x : Fin m → extendScalars h := fun a => ⟨u a, h₁ a⟩
  have hx : AlgebraicIndependent k x := by
    refine AlgebraicIndependent.of_comp (((extendScalars h).val).restrictScalars k) ?_
    exact hu
  have hle : Cardinal.mk (Fin m) ≤ Algebra.trdeg k A' := w081924 ▸ hx.cardinalMk_le_trdeg
  let y : Fin m → A' := fun a => ⟨u' a, subset_adjoin k _ ⟨a, rfl⟩⟩
  have hadj : adjoin k (Set.range y) = ⊤ := by
    apply lift_injective
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range y)) A' := by
    rw [← isAlgebraic_adjoin_iff_top, hadj]
    exact ⟨fun z => (isAlgebraic_algebraMap (⟨z, mem_top⟩ : (⊤ : IntermediateField k A')))⟩
  have hy : AlgebraicIndependent k y :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k y hle).1
  exact hy.map' (f := A'.val) Subtype.val_injective

theorem w920445 {m : ℕ} (u u' : Fin m → Ω) (hu' : AlgebraicIndependent k u') :
    ∃ D : ℕ, ∀ Q : ℕ, (((adjoin k (Set.range u')).relfinrank (adjoin k (Set.range (Sum.elim u u'))) *
      (Q + m).choose m : ℕ) : Cardinal) ≤ Module.rank k (Submodule.span k {a | ∃ P : MvPolynomial (Fin m ⊕ Fin m) k,
        P.totalDegree ≤ Q + D ∧ a = aeval (Sum.elim u u') P}) := by
  set t : Fin m ⊕ Fin m → Ω := Sum.elim u u' with ht
  have hA'B : adjoin k (Set.range u') ≤ adjoin k (Set.range t) := by
    rw [adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact subset_adjoin k _ ⟨Sum.inr a, rfl⟩
  set A' := adjoin k (Set.range u') with hA'
  set B := adjoin k (Set.range t) with hB
  rw [relfinrank_eq_finrank_of_le hA'B]
  by_cases hfin : Module.Finite A' (extendScalars hA'B)
  swap
  · refine ⟨0, fun Q => ?_⟩
    rw [Module.finrank_of_not_finite hfin]; simp
  have : Module.Free A' (extendScalars hA'B) := Module.Free.of_divisionRing _ _
  set s := Module.finrank A' (extendScalars hA'B)
  let b := Module.finBasis A' (extendScalars hA'B)
  have hmem : ∀ i, ((b i : extendScalars hA'B) : Ω) ∈ B := fun i => (b i).2
  choose P w333723 hPQ using fun i => (mem_adjoin_range_iff k t _).1 (hmem i)
  have w156631 : ∀ i, ((b i : extendScalars hA'B) : Ω) ≠ 0 := fun i h0 => b.ne_zero i (Subtype.ext h0)
  have hQ : ∀ i, aeval t (w333723 i) ≠ 0 := fun i h0 => w156631 i (by rw [hPQ i, h0, div_zero])
  set Δ := ∏ i, aeval t (w333723 i) with hΔ
  have w647932 : Δ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hQ i
  let R : Fin s → MvPolynomial (Fin m ⊕ Fin m) k := fun i => P i * ∏ j ∈ Finset.univ.erase i, w333723 j
  have hR : ∀ i, aeval t (R i) = Δ * (b i : Ω) := by
    intro i
    have h1 : aeval t (P i) = (b i : Ω) * aeval t (w333723 i) := by
      rw [hPQ i, div_mul_cancel₀ _ (hQ i)]
    simp only [R, map_mul, map_prod, h1, hΔ]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => aeval t (w333723 j)) (Finset.mem_univ i)]
    ring
  refine ⟨Finset.univ.sup fun i => (R i).totalDegree, fun Q => ?_⟩
  set S := (Finset.range (Q + 1)).biUnion fun j => (Finset.univ : Finset (Fin m)).finsuppAntidiag j with hS
  have w934791 : ∀ α : Fin m →₀ ℕ, aeval u' (monomial α (1 : k)) ∈ A' := fun α =>
    (mem_adjoin_range_iff k u' _).2 ⟨monomial α 1, 1, by simp⟩
  have w946088 : LinearIndependent k (fun α : Fin m →₀ ℕ => aeval u' (monomial α (1 : k))) := by
    have := (basisMonomials (Fin m) k).linearIndependent.map' (aeval u').toLinearMap
      (LinearMap.ker_eq_bot.2 (algebraicIndependent_iff_injective_aeval.1 hu'))
    exact this
  have w295639 : LinearIndependent k (fun α : S => (⟨aeval u' (monomial (α : Fin m →₀ ℕ) (1 : k)), w934791 _⟩ : A')) := by
    apply LinearIndependent.of_comp (A'.val.toLinearMap)
    exact w946088.comp _ Subtype.val_injective
  have hc : LinearIndependent A' (fun i => aeval t (R i)) := by
    have h2 := (b.linearIndependent.map' (extendScalars hA'B).val.toLinearMap
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)).map' (LinearMap.mulLeft A' Δ)
      (LinearMap.ker_eq_bot.2 (mul_right_injective₀ w647932))
    convert h2 using 1
    funext i
    simp [hR]
  have w728137 := linearIndependent_smul w295639 hc
  set V := Submodule.span k {a | ∃ P : MvPolynomial (Fin m ⊕ Fin m) k,
    P.totalDegree ≤ Q + Finset.univ.sup (fun i => (R i).totalDegree) ∧ a = aeval (Sum.elim u u') P} with hV
  have w795580 : ∀ p : S × Fin s, (rename Sum.inr (monomial (p.1 : Fin m →₀ ℕ) (1 : k)) * R p.2).totalDegree ≤
      Q + Finset.univ.sup (fun i => (R i).totalDegree) := by
    rintro ⟨⟨α, hα⟩, i⟩
    refine (totalDegree_mul _ _).trans (add_le_add ?_ (Finset.le_sup (f := fun i => (R i).totalDegree)
      (Finset.mem_univ i)))
    refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ one_ne_zero]
    obtain ⟨j, hj, w098946⟩ := Finset.mem_biUnion.1 hα
    rw [Finset.mem_finsuppAntidiag] at w098946
    rw [Finset.mem_range] at hj
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), w098946.1]
    omega
  have w000881 : ∀ p : S × Fin s, aeval t (rename Sum.inr (monomial (p.1 : Fin m →₀ ℕ) (1 : k)) * R p.2) =
      (⟨aeval u' (monomial (p.1 : Fin m →₀ ℕ) (1 : k)), w934791 _⟩ : A') • aeval t (R p.2) := by
    intro p
    rw [map_mul, aeval_rename, ht, Sum.elim_comp_inr]
    rfl
  let g : S × Fin s → V := fun p => ⟨_, Submodule.subset_span ⟨_, w795580 p, (w000881 p).symm⟩⟩
  have hg : LinearIndependent k g := by
    apply LinearIndependent.of_comp V.subtype
    exact w728137
  have hcard := hg.cardinal_le_rank
  refine le_trans ?_ hcard
  rw [Cardinal.mk_fintype, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  have := w604450 m Q
  exact_mod_cast (by rw [mul_comm]; exact Nat.mul_le_mul_right s this)

theorem w242273 {m : ℕ} (u u' : Fin m → Ω) (hu : AlgebraicIndependent k u) (E : IntermediateField k Ω) (h₁ : ∀ a, u a ∈ E)
    (h₂ : ∀ a, u' a ∈ E) (hE : 0 < (adjoin k (Set.range u)).relfinrank E)
    (h : ∀ O : ValuationSubring Ω, Over k O → w874281 O u' ≤ max 1 (w874281 O u)) :
    (adjoin k (Set.range u')).relfinrank E ≤ (adjoin k (Set.range u)).relfinrank E := by
  set t : Fin m ⊕ Fin m → Ω := Sum.elim u u' with ht
  have hAB : adjoin k (Set.range u) ≤ adjoin k (Set.range t) :=
    adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact subset_adjoin k _ ⟨Sum.inl a, rfl⟩)
  have hA'B : adjoin k (Set.range u') ≤ adjoin k (Set.range t) :=
    adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact subset_adjoin k _ ⟨Sum.inr a, rfl⟩)
  have w550553 : adjoin k (Set.range t) ≤ E := adjoin_le_iff.2 (by rintro _ ⟨(a | a), rfl⟩; exacts [h₁ a, h₂ a])
  rw [← relfinrank_mul_relfinrank hA'B w550553, ← relfinrank_mul_relfinrank hAB w550553]
  apply Nat.mul_le_mul_right
  by_cases hs : (adjoin k (Set.range u')).relfinrank (adjoin k (Set.range t)) = 0
  · rw [hs]; exact Nat.zero_le _
  have hu' := w920095 u u' hu (adjoin k (Set.range t)) (fun a => subset_adjoin k _ ⟨Sum.inl a, rfl⟩)
    (fun a => subset_adjoin k _ ⟨Sum.inr a, rfl⟩) (Nat.pos_of_ne_zero hs)
  obtain ⟨D, hD⟩ := w920445 u u' hu'
  have hvt : ∀ O : ValuationSubring Ω, Over k O → w874281 O t ≤ max 1 (w874281 O u) := by
    intro O hO
    apply Finset.sup_le
    rintro (a | a) _
    · exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (u i)) (Finset.mem_univ a))
    · exact (Finset.le_sup (f := fun i => O.valuation (u' i)) (Finset.mem_univ a)).trans (h O hO)
  obtain ⟨c, hc⟩ := v894845 u t hvt
  have hU : Set.range u ∪ Set.range t = Set.range t :=
    Set.union_eq_right.2 (by rintro _ ⟨a, rfl⟩; exact ⟨Sum.inl a, rfl⟩)
  rw [hU] at hc
  apply w510093 _ _ m (D + c)
  intro Q
  have h1 := (hD Q).trans (hc (Q + D))
  rw [show Q + D + c + m = Q + (D + c) + m by omega] at h1
  exact_mod_cast h1
theorem w042552 {K L : Type} [Field K] [Field L] [Algebra K L] (t : L)
    (ht : Transcendental K t) (d : ℕ) :
    (adjoin K {t ^ d}).relfinrank (adjoin K {t}) = d := by
  let φ : RatFunc K →ₐ[K] L := (IntermediateField.val _).comp (RatFunc.algEquivOfTranscendental t ht).toAlgHom
  have hX : φ RatFunc.X = t := by simp [φ]
  have h1 : (adjoin K {(RatFunc.X : RatFunc K) ^ d}).map φ = adjoin K {t ^ d} := by
    rw [adjoin_map, Set.image_singleton, map_pow, hX]
  have h2 : (adjoin K {(RatFunc.X : RatFunc K)}).map φ = adjoin K {t} := by
    rw [adjoin_map, Set.image_singleton, hX]
  rw [← h1, ← h2, relfinrank_map_map, RatFunc.adjoin_X, relfinrank_top_right,
    RatFunc.finrank_eq_max_natDegree, ← RatFunc.algebraMap_X, ← map_pow, RatFunc.num_algebraMap,
    RatFunc.denom_algebraMap]
  simp
def w856322 {m : ℕ} (u : Fin m → Ω) (d j : ℕ) : IntermediateField k Ω :=
  adjoin k (Set.range fun b : Fin m => if (b : ℕ) < j then u b else u b ^ d)

theorem w253136 {m : ℕ} (u : Fin m → Ω) (d j : ℕ) (b : Fin m) :
    u b ^ d ∈ w856322 (k := k) u d j := by
  by_cases hb : (b : ℕ) < j
  · have : u b ∈ w856322 (k := k) u d j :=
      subset_adjoin k _ ⟨b, by simp [hb]⟩
    exact pow_mem this d
  · exact subset_adjoin k _ ⟨b, by simp [hb]⟩

theorem w775242 {m : ℕ} (u : Fin m → Ω) (d j : ℕ) :
    w856322 (k := k) u d j ≤ w856322 (k := k) u d (j + 1) := by
  rw [w856322, adjoin_le_iff]
  rintro _ ⟨b, rfl⟩
  by_cases hb : (b : ℕ) < j
  · simp only [hb, ↓reduceIte]
    exact subset_adjoin k _ ⟨b, by simp [Nat.lt_succ_of_lt hb]⟩
  · simp only [hb, ↓reduceIte]
    exact w253136 u d (j + 1) b

theorem w822496 {m : ℕ} (u : Fin m → Ω) (hu : AlgebraicIndependent k u) (d : ℕ) (a : Fin m) :
    (w856322 (k := k) u d a).relfinrank (w856322 (k := k) u d (a + 1)) = d := by
  set S : Set Ω := (fun b : Fin m => if (b : ℕ) < a then u b else u b ^ d) '' {a}ᶜ with hS
  have w713276 : ∀ b : Fin m, b ≠ a → ((b : ℕ) < a ↔ (b : ℕ) < a + 1) := by
    intro b hb
    have : (b : ℕ) ≠ a := fun h => hb (Fin.ext h)
    omega
  have e1 : w856322 (k := k) u d a = (adjoin (adjoin k S) {u a ^ d}).restrictScalars k := by
    rw [adjoin_adjoin_left, w856322]
    congr 1
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      by_cases hb : b = a
      · subst hb; right; simp
      · left; exact ⟨b, hb, rfl⟩
    · rintro (⟨b, hb, rfl⟩ | hx)
      · exact ⟨b, rfl⟩
      · rw [Set.mem_singleton_iff] at hx
        exact ⟨a, by simp [hx]⟩
  have e2 : w856322 (k := k) u d (a + 1) = (adjoin (adjoin k S) {u a}).restrictScalars k := by
    rw [adjoin_adjoin_left, w856322]
    congr 1
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      by_cases hb : b = a
      · subst hb; right; simp
      · left; exact ⟨b, hb, by simp only; rw [if_congr (w713276 b hb) rfl rfl]⟩
    · rintro (⟨b, hb, rfl⟩ | hx)
      · exact ⟨b, by simp only; rw [if_congr (w713276 b hb) rfl rfl]⟩
      · rw [Set.mem_singleton_iff] at hx
        exact ⟨a, by simp [hx]⟩
  have ht : Transcendental (adjoin k S) (u a) := by
    rw [IntermediateField.transcendental_adjoin_iff]
    have h0 : Transcendental (Algebra.adjoin k (u '' {a}ᶜ)) (u a) :=
      hu.transcendental_adjoin (by simp)
    refine Transcendental.of_tower_top_of_subalgebra_le ?_ h0
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨b, hb, rfl⟩
    by_cases hb' : (b : ℕ) < a
    · simp only [hb', ↓reduceIte]
      exact Algebra.subset_adjoin ⟨b, hb, rfl⟩
    · simp only [hb', ↓reduceIte]
      exact pow_mem (Algebra.subset_adjoin ⟨b, hb, rfl⟩ : u b ∈ Algebra.adjoin k (u '' {a}ᶜ)) d
  rw [e1, e2]
  exact w042552 (u a) ht d

theorem w724197 {m : ℕ} (u : Fin m → Ω) (hu : AlgebraicIndependent k u) {d : ℕ} (hd : 0 < d) :
    (adjoin k (Set.range fun a => u a ^ d)).relfinrank (adjoin k (Set.range u)) = d ^ m := by
  have h0 : adjoin k (Set.range fun a => u a ^ d) = w856322 (k := k) u d 0 := by
    simp [w856322]
  have hm : adjoin k (Set.range u) = w856322 (k := k) u d m := by
    simp [w856322]
  have key : ∀ j, j ≤ m → (w856322 (k := k) u d 0).relfinrank (w856322 (k := k) u d j) = d ^ j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hle : w856322 (k := k) u d 0 ≤ w856322 (k := k) u d j := by
        rw [w856322, adjoin_le_iff]
        rintro _ ⟨b, rfl⟩
        simpa using w253136 (k := k) u d j b
      rw [← relfinrank_mul_relfinrank hle (w775242 u d j), ih (by omega), pow_succ]
      have := w822496 (k := k) u hu d ⟨j, by omega⟩
      simp only at this
      rw [this]
  rw [h0, hm]
  exact key m le_rfl
open IntermediateField.algebraAdjoinAdjoin in
theorem w808264 [Fintype ι] (t : ι → Ω) (ht : AlgebraicIndependent k t)
    [FiniteDimensional (adjoin k (Set.range t)) Ω] [Algebra.IsSeparable (adjoin k (Set.range t)) Ω] :
    Module.Finite (Algebra.adjoin k (Set.range t)) (integralClosure (Algebra.adjoin k (Set.range t)) Ω) := by
  have e := ht.aevalEquiv
  have : IsNoetherianRing (Algebra.adjoin k (Set.range t)) :=
    isNoetherianRing_of_ringEquiv _ e.toRingEquiv
  have : IsIntegrallyClosed (Algebra.adjoin k (Set.range t)) :=
    IsIntegrallyClosed.of_equiv e.toRingEquiv
  exact IsIntegralClosure.finite (Algebra.adjoin k (Set.range t)) (adjoin k (Set.range t)) Ω
    (integralClosure (Algebra.adjoin k (Set.range t)) Ω)

theorem w917979 [Fintype ι] (t : ι → Ω) (ht : AlgebraicIndependent k t) [FiniteDimensional (adjoin k (Set.range t)) Ω]
    [Algebra.IsSeparable (adjoin k (Set.range t)) Ω] : ∃ Z : Finset Ω, ∀ g, IsIntegral (Algebra.adjoin k (Set.range t)) g ↔
      g ∈ Submodule.span (Algebra.adjoin k (Set.range t)) (Z : Set Ω) := by
  classical
  have hfin := w808264 t ht
  obtain ⟨S, hS⟩ := hfin.fg_top
  refine ⟨S.image Subtype.val, fun g => ?_⟩
  have w477261 : Submodule.span (Algebra.adjoin k (Set.range t)) ((S.image Subtype.val : Finset Ω) : Set Ω) =
      (integralClosure (Algebra.adjoin k (Set.range t)) Ω).toSubmodule := by
    have := Submodule.span_image (R := Algebra.adjoin k (Set.range t))
      ((integralClosure (Algebra.adjoin k (Set.range t)) Ω).val.toLinearMap.restrictScalars
        (Algebra.adjoin k (Set.range t))) (s := (S : Set _))
    rw [Finset.coe_image]
    refine (this.trans ?_)
    rw [hS, Submodule.map_top]
    ext x
    simp
  rw [w477261, Subalgebra.mem_toSubmodule, mem_integralClosure_iff]
open WithZero in
theorem w299755 {F : Type} [Field F] (v₁ v₂ : Valuation F ℤᵐ⁰) (h₁ : Function.Surjective v₁)
    (h₂ : Function.Surjective v₂) (h : v₁.valuationSubring = v₂.valuationSubring) : v₁ = v₂ := by
  have he : v₁.IsEquiv v₂ := (Valuation.isEquiv_iff_valuationSubring v₁ v₂).2 h
  obtain ⟨π₁, hπ₁⟩ := h₁ (exp 1)
  obtain ⟨π₂, hπ₂⟩ := h₂ (exp 1)
  have one_lt : (1 : ℤᵐ⁰) < exp 1 := by rw [← exp_zero, exp_lt_exp]; norm_num
  have key : v₂ π₁ = exp 1 := by
    have a1 : 1 < v₂ π₁ := by
      have : v₁ 1 < v₁ π₁ := by rw [map_one, hπ₁]; exact one_lt
      simpa using (he.lt_iff_lt).1 this
    have a2 : 1 < v₁ π₂ := by
      have : v₂ 1 < v₂ π₂ := by rw [map_one, hπ₂]; exact one_lt
      simpa using (he.lt_iff_lt).2 this
    have hne2 : v₁ π₂ ≠ 0 := ne_of_gt (lt_trans zero_lt_one a2)
    have a3 : v₁ π₁ ≤ v₁ π₂ := by
      rw [hπ₁, ← exp_log hne2, exp_le_exp]
      rw [← exp_log hne2, ← exp_zero, exp_lt_exp] at a2
      omega
    have w560602 : v₂ π₁ ≤ v₂ π₂ := (he.le_iff_le).1 a3
    rw [hπ₂] at w560602
    have w713276 : v₂ π₁ ≠ 0 := ne_of_gt (lt_trans zero_lt_one a1)
    rw [← exp_log w713276] at a1 w560602 ⊢
    rw [← exp_zero, exp_lt_exp] at a1
    rw [exp_le_exp] at w560602
    congr 1
    omega
  have w452736 : π₁ ≠ 0 := by
    rintro rfl
    simp at hπ₁
    exact exp_ne_zero hπ₁.symm
  ext x
  by_cases hx : x = 0
  · simp [hx]
  have w713276 : v₁ x ≠ 0 := by simpa using hx
  set n := log (v₁ x) with hn
  have hy : v₁ (x * (π₁ ^ n)⁻¹) = v₁ 1 := by
    rw [map_mul, map_inv₀, map_zpow₀, hπ₁, map_one, ← exp_zsmul, ← exp_log w713276, ← hn]
    simp [← exp_neg, ← exp_add]
  have hy2 : v₂ (x * (π₁ ^ n)⁻¹) = v₂ 1 :=
    le_antisymm ((he.le_iff_le).1 hy.le) ((he.le_iff_le).1 hy.ge)
  rw [map_mul, map_inv₀, map_zpow₀, key, map_one] at hy2
  have hz : (exp 1 : ℤᵐ⁰) ^ n ≠ 0 := by simp
  rw [← exp_log w713276, ← hn]
  rw [mul_inv_eq_one₀ hz] at hy2
  rw [hy2, ← exp_zsmul]
  simp

open WithZero in
theorem w826066 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) (a : w770264 v) : IsUnit a ↔ v.val (a : K) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu : ((u : w770264 v) : K) * (((u⁻¹ : (w770264 v)ˣ) : w770264 v) : K) = 1 := by
      rw [← MulMemClass.coe_mul, u.mul_inv]
      rfl
    have ha : v.val ((u : w770264 v) : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 (u : w770264 v).2
    have hb : v.val (((u⁻¹ : (w770264 v)ˣ) : w770264 v) : K) ≤ 1 :=
      (Valuation.mem_valuationSubring_iff _ _).1 ((u⁻¹ : (w770264 v)ˣ) : w770264 v).2
    have h1 := congrArg v.val hu
    rw [map_mul, map_one] at h1
    refine le_antisymm ha ?_
    calc (1 : ℤᵐ⁰) = _ := h1.symm
      _ ≤ v.val ((u : w770264 v) : K) * 1 := by gcongr
      _ = _ := mul_one _
  · intro h
    have ha0 : (a : K) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h
      exact zero_ne_one h
    let b : w770264 v := ⟨(a : K)⁻¹, by rw [Valuation.mem_valuationSubring_iff, map_inv₀, h, inv_one]⟩
    exact IsUnit.of_mul_eq_one (b := b) (Subtype.ext (by simp [b, mul_inv_cancel₀ ha0]))

open WithZero in
theorem w985672 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) : IsDiscreteValuationRing (w770264 v) := by
  obtain ⟨π, hπ⟩ := v.surj (exp (-1))
  have w422071 : π ∈ w770264 v := by
    rw [Valuation.mem_valuationSubring_iff, hπ, ← exp_zero, exp_le_exp]
    norm_num
  have w452736 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  have w472461 : v.v121985 π = 1 := by simp [w877358.v121985, hπ]
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨⟨π, w422071⟩, ?_, ?_⟩
  · refine ⟨fun hu => ?_, fun {a b} hab => ?_⟩
    · rw [w826066] at hu
      simp only at hu
      rw [hu, ← exp_zero] at hπ
      have := exp_injective hπ
      norm_num at this
    · rw [w826066, w826066]
      have h1 : v.val (a : K) * v.val (b : K) = exp (-1) := by
        rw [← map_mul, ← MulMemClass.coe_mul, ← hab]
        exact hπ
      have ha : v.val (a : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 a.2
      have hb : v.val (b : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 b.2
      have ha0 : v.val (a : K) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h1
        exact exp_ne_zero h1.symm
      have w055743 : v.val (b : K) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h1
        exact exp_ne_zero h1.symm
      rw [← exp_log ha0, ← exp_log w055743, ← exp_add] at h1
      have h2 := exp_injective h1
      rw [← exp_log ha0, ← exp_zero, exp_le_exp] at ha
      rw [← exp_log w055743, ← exp_zero, exp_le_exp] at hb
      rw [← exp_log ha0, ← exp_log w055743, ← exp_zero]
      by_cases hA : log (v.val (a : K)) = 0
      · left
        rw [hA]
      · right
        congr 1
        omega
  · intro x hx
    have hx0 : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
    have hxo : 0 ≤ v.v121985 (x : K) := by
      rw [← v.v364476 hx0, v.w000389]
      exact (Valuation.mem_valuationSubring_iff _ _).1 x.2
    refine ⟨(v.v121985 (x : K)).toNat, ?_⟩
    have hpn : π ^ (v.v121985 (x : K)).toNat ≠ 0 := pow_ne_zero _ w452736
    have w107972 : v.val ((x : K) / π ^ (v.v121985 (x : K)).toNat) = 1 := by
      have hq : (x : K) / π ^ (v.v121985 (x : K)).toNat ≠ 0 := div_ne_zero hx0 hpn
      rw [v.v994837 hq, v.w620740 hx0 hpn, w877358.v182947, w472461, Int.toNat_of_nonneg hxo]
      simp
    let q : w770264 v := ⟨(x : K) / π ^ (v.v121985 (x : K)).toNat, by
      rw [Valuation.mem_valuationSubring_iff, w107972]⟩
    have hq : IsUnit q := (w826066 v q).2 w107972
    refine ⟨hq.unit, Subtype.ext ?_⟩
    simp [q, mul_div_cancel₀ _ hpn]

theorem w405001 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) : IsLocalRing.maximalIdeal (w770264 v) ≠ ⊥ := by
  have := w985672 v
  exact IsDiscreteValuationRing.not_a_field _

theorem w708163 {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] (v : w877358 k K)
    (w : w877358 k L) (e : ℕ) (h : w070328 (IsScalarTower.toAlgHom k K L) w v e) (a : K) :
    (v.val a ≤ 1 ↔ w.val (algebraMap K L a) ≤ 1) ∧ (v.val a < 1 ↔ w.val (algebraMap K L a) < 1) := by
  obtain ⟨he, w472461⟩ := h
  have h1 : w.v121985 (algebraMap K L a) = e * v.v121985 a := by simpa using w472461 a
  have h0 : algebraMap K L a = 0 ↔ a = 0 := map_eq_zero_iff _ (algebraMap K L).injective
  have w022898 : (0:ℤ) < e := by exact_mod_cast he
  constructor
  · rw [← v.w000389, ← w.w000389, v.w520643, w.w520643, h1, h0]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by nlinarith)
    · rintro (h | h)
      · exact Or.inl h
      · right; by_contra hc; push Not at hc; nlinarith
  · rw [← v.w263539, ← w.w263539, v.w520643, w.w520643, h1, h0]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by nlinarith)
    · rintro (h | h)
      · exact Or.inl h
      · right; by_contra hc; push Not at hc; nlinarith

theorem w513091 {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] (v : w877358 k K)
    {S : Type} [CommRing S] [IsDedekindDomain S] [Algebra S L] [IsFractionRing S L]
    [Algebra (w770264 v) S] [Algebra (w770264 v) L] [IsScalarTower (w770264 v) K L] [IsScalarTower (w770264 v) S L]
    [IsIntegralClosure S (w770264 v) L] (w : w877358 k L) (e : ℕ) (h : w070328 (IsScalarTower.toAlgHom k K L) w v e) :
    ∃ P : IsDedekindDomain.HeightOneSpectrum S, w.val = P.valuation L ∧
      P.asIdeal.LiesOver (IsLocalRing.maximalIdeal (w770264 v)) := by
  have w573381 := w708163 v w e h
  have hequiv : ∀ x : L, w.val x < 1 ↔ (w770264 w).valuation x < 1 := fun x =>
    Valuation.isEquiv_iff_val_lt_one.mp (Valuation.isEquiv_valuation_valuationSubring w.val)
  have w591314 : ∀ x : K, v.val x < 1 ↔ (w770264 v).valuation x < 1 := fun x =>
    Valuation.isEquiv_iff_val_lt_one.mp (Valuation.isEquiv_valuation_valuationSubring v.val)
  have w903114 : ∀ r : w770264 v, algebraMap S L (algebraMap (w770264 v) S r) = algebraMap K L (r : K) := by
    intro r
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (w770264 v) K L]
    rfl
  have hR : ∀ r : w770264 v, algebraMap (w770264 v) L r ∈ w770264 w := by
    intro r
    rw [IsScalarTower.algebraMap_apply (w770264 v) K L]
    exact (w573381 (r : K)).1.1 r.2
  let w425015 : w770264 v →+* w770264 w := (algebraMap (w770264 v) L).codRestrict (w770264 w) hR
  have hS : ∀ s : S, algebraMap S L s ∈ w770264 w := by
    intro s
    have hi : IsIntegral (w770264 v) s := IsIntegralClosure.isIntegral (w770264 v) L s
    have w264240 : IsIntegral (w770264 w) (algebraMap S L s) :=
      IsIntegral.map_of_comp_eq w425015 (algebraMap S L)
        (RingHom.ext fun r => IsScalarTower.algebraMap_apply (w770264 v) S L r) hi
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp w264240
    exact hy ▸ y.2
  let σ : S →+* w770264 w := (algebraMap S L).codRestrict (w770264 w) hS
  let P0 : Ideal S := (IsLocalRing.maximalIdeal (w770264 w)).comap σ
  have hmem : ∀ s, s ∈ P0 ↔ w.val (algebraMap S L s) < 1 := fun s => by
    rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff, hequiv]
    rfl
  have hprime : P0.IsPrime := Ideal.comap_isPrime σ _
  have w213936 : v.val v.w405995 ≤ 1 := v.w000389.1 (v.w520643.2 (Or.inr (by simp)))
  have w381906 : v.val v.w405995 < 1 := v.w263539.1 (v.w520643.2 (Or.inr (by simp)))
  have w713276 : P0 ≠ ⊥ := by
    intro hbot
    have hm : algebraMap (w770264 v) S ⟨v.w405995, w213936⟩ ∈ P0 := by
      rw [hmem, w903114]
      exact (w573381 v.w405995).2.1 w381906
    rw [hbot, Ideal.mem_bot] at hm
    have := congrArg (algebraMap S L) hm
    rw [w903114, map_zero, map_eq_zero_iff _ (algebraMap K L).injective] at this
    exact v.w366030 this
  let P : IsDedekindDomain.HeightOneSpectrum S := ⟨P0, hprime, w713276⟩
  have w953168 : P.asIdeal.LiesOver (IsLocalRing.maximalIdeal (w770264 v)) := by
    constructor
    ext r
    show r ∈ IsLocalRing.maximalIdeal (w770264 v) ↔ algebraMap (w770264 v) S r ∈ P0
    rw [hmem, w903114, ValuationSubring.valuation_lt_one_iff, ← w591314]
    exact (w573381 (r : K)).2
  refine ⟨P, ?_, w953168⟩
  have hle : IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime L P ≤ w770264 w := by
    rintro x ⟨a, s, hs, rfl⟩
    have ha : w.val (algebraMap S L a) ≤ 1 := hS a
    have hs1 : w.val (algebraMap S L s) = 1 := by
      refine le_antisymm (hS s) ?_
      by_contra hc
      push Not at hc
      exact hs ((hmem s).2 hc)
    show w.val _ ≤ 1
    simp only [map_mul, map_inv₀]
    rw [hs1, inv_one, mul_one]
    exact ha
  have hne_top : w770264 w ≠ ⊤ := by
    intro htop
    have hx : w.w405995⁻¹ ∈ w770264 w := htop ▸ ValuationSubring.mem_top _
    have h1 : w.w961495 w.w405995⁻¹ 0 := w.w000389.2 hx
    rcases w.w520643.1 h1 with h2 | h2
    · exact inv_ne_zero w.w366030 h2
    · simp at h2
  have heq := ValuationSubring.eq_of_le_of_ne_top _ hle hne_top
  apply w299755 w.val (P.valuation L) w.surj (P.valuation_surjective L)
  rw [← IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring, heq]


theorem w681372 {F Γ : Type} [Field F] [Algebra k F] [LinearOrderedCommGroupWithZero Γ]
    (u : w877358 k F) (μ : Valuation F Γ) (h : ∀ x, μ x ≤ 1 ↔ u.val x ≤ 1) {x : F} (hx : x ≠ 0) :
    μ x = μ u.w405995 ^ u.v121985 x := by
  have hu0 := u.w366030
  have hp0 : u.w405995 ^ u.v121985 x ≠ 0 := zpow_ne_zero _ hu0
  have w333658 : x * (u.w405995 ^ u.v121985 x)⁻¹ ≠ 0 := mul_ne_zero hx (inv_ne_zero hp0)
  have w531444 : u.v121985 (x * (u.w405995 ^ u.v121985 x)⁻¹) = 0 := by
    rw [u.v232594 hx (inv_ne_zero hp0), w877358.w926864, w877358.w674486, w877358.w732602]; ring
  have w525928 : u.val (x * (u.w405995 ^ u.v121985 x)⁻¹) = 1 := by rw [u.v994837 w333658, w531444]; simp
  have h1 : μ (x * (u.w405995 ^ u.v121985 x)⁻¹) ≤ 1 := (h _).2 w525928.le
  have h2 : μ (x * (u.w405995 ^ u.v121985 x)⁻¹)⁻¹ ≤ 1 := (h _).2 (by rw [map_inv₀, w525928, inv_one])
  have hμ0 : μ (x * (u.w405995 ^ u.v121985 x)⁻¹) ≠ 0 := (Valuation.ne_zero_iff μ).2 w333658
  have h3 : μ (x * (u.w405995 ^ u.v121985 x)⁻¹) = 1 := by
    rw [map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 hμ0)).1 h2)
  have hx' : x = x * (u.w405995 ^ u.v121985 x)⁻¹ * u.w405995 ^ u.v121985 x := by
    rw [mul_assoc, inv_mul_cancel₀ hp0, mul_one]
  conv_lhs => rw [hx']
  rw [map_mul, h3, one_mul, map_zpow₀]

open WithZero in
theorem w731827 {S : Type} [CommRing S] [IsDedekindDomain S] (T : Finset (Ideal S))
    (P : IsDedekindDomain.HeightOneSpectrum S) (hT : ∀ Q ∈ T, Q.IsPrime ∧ Q ≠ ⊥) :
    ∃ y : S, P.intValuation y = exp (-1) ∧ ∀ Q ∈ T, Q ≠ P.asIdeal → y ∉ Q := by
  classical
  obtain ⟨π, hπ⟩ := P.intValuation_exists_uniformizer
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := insert P.asIdeal T) (fun Q => Q)
    (fun Q => if Q = P.asIdeal then 2 else 1)
    (fun Q hQ => by
      rcases Finset.mem_insert.1 hQ with rfl | hQ
      · exact Ideal.prime_of_isPrime P.ne_bot P.isPrime
      · exact Ideal.prime_of_isPrime (hT Q hQ).2 (hT Q hQ).1)
    (fun i _ j _ hij => hij) (fun Q => if Q.1 = P.asIdeal then π else 1)
  refine ⟨y, ?_, fun Q hQ w713276 w879846 => ?_⟩
  · have h1 := hy P.asIdeal (Finset.mem_insert_self _ _)
    simp only [ite_true] at h1
    have h2 : P.intValuation (y - π) ≤ exp (-((2 : ℕ) : ℤ)) := (P.intValuation_le_pow_iff_mem _ 2).2 h1
    have h3 : P.intValuation (y - π) < P.intValuation π := by
      rw [hπ]
      refine lt_of_le_of_lt h2 ?_
      rw [exp_lt_exp]
      norm_num
    have h4 : y = (y - π) + π := by ring
    rw [h4, P.intValuation.map_add_eq_of_lt_right h3, hπ]
  · have h1 := hy Q (Finset.mem_insert_of_mem hQ)
    simp only [w713276, ite_false, pow_one] at h1
    have h5 : (1 : S) ∈ Q := by
      have w911673 := Q.sub_mem w879846 h1
      simpa using w911673
    exact (hT Q hQ).1.ne_top ((Ideal.eq_top_iff_one Q).2 h5)

open WithZero in
theorem w239353 [IsAlgClosed Ω] {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [Algebra K Ω] [FiniteDimensional K L] [Algebra.IsSeparable K L] (O : ValuationSubring Ω)
    (v : w877358 k K) (w573381 : O.comap (algebraMap K Ω) = w770264 v) (w : w877358 k L) (e : ℕ)
    (h : w070328 (IsScalarTower.toAlgHom k K L) w v e) (ψ : v949032 v →ₐ[k] v949032 w)
    (hψ : ∀ a, ψ (v040221 v a) = v040221 w (algebraMap K L a))
    {S : Type} [CommRing S] [IsDedekindDomain S] [Algebra S L] [IsFractionRing S L]
    [Algebra (w770264 v) S] [Algebra (w770264 v) L] [IsScalarTower (w770264 v) K L] [IsScalarTower (w770264 v) S L]
    [IsIntegralClosure S (w770264 v) L] [Module.IsTorsionFree (w770264 v) S]
    (s : Finset (w877358 k L)) (f : w877358 k L → ℕ)
    (hs : ∀ w, w ∈ s ↔ ∃ e, w070328 (IsScalarTower.toAlgHom k K L) w v e)
    (hf : ∀ w ∈ s, ∀ ψ : v949032 v →ₐ[k] v949032 w, (∀ a, ψ (v040221 v a) = v040221 w (algebraMap K L a)) → v857391 ψ = f w) :
    {σ : L →ₐ[K] Ω | O.comap σ.toRingHom = w770264 w}.ncard = e * v857391 ψ := by
  classical
  have hp0 := w405001 v
  obtain ⟨w353565, w106157, -⟩ := w513091 v (S := S) w e h
  have w467158 : ∀ Q, Q ∈ IsDedekindDomain.primesOverFinset (IsLocalRing.maximalIdeal (w770264 v)) S ↔
      Q.IsPrime ∧ Q.LiesOver (IsLocalRing.maximalIdeal (w770264 v)) := fun Q => by
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  obtain ⟨y, w883883, w879846⟩ := w731827 (IsDedekindDomain.primesOverFinset (IsLocalRing.maximalIdeal (w770264 v)) S)
    w353565 (fun Q hQ => ⟨((w467158 Q).1 hQ).1, by
      have := ((w467158 Q).1 hQ).2
      exact Ideal.ne_bot_of_liesOver_of_ne_bot hp0 Q⟩)
  have hyv : w353565.valuation L (algebraMap S L y) = exp (-1) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, w883883]
  have hy0 : algebraMap S L y ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hyv
    exact exp_ne_zero hyv.symm
  have hwy : w.v121985 (algebraMap S L y) = 1 := by
    simp [w877358.v121985, w106157, hyv]
  have w472461 : ∀ w' ∈ s, w' ≠ w → w'.v121985 (algebraMap S L y) = 0 := by
    intro w' hw' w713276
    obtain ⟨e', w681963⟩ := (hs w').1 hw'
    obtain ⟨P', hP', w888618⟩ := w513091 v (S := S) w' e' w681963
    have w407867 : P'.asIdeal ≠ w353565.asIdeal := by
      intro heq
      apply w713276
      have h7 : P' = w353565 := IsDedekindDomain.HeightOneSpectrum.ext heq
      exact w877358.ext (by rw [hP', w106157, h7])
    have hmem : P'.asIdeal ∈ IsDedekindDomain.primesOverFinset (IsLocalRing.maximalIdeal (w770264 v)) S :=
      (w467158 _).2 ⟨P'.isPrime, w888618⟩
    have h1 : P'.valuation L (algebraMap S L y) = 1 :=
      (P'.valuation_eq_one_iff_notMem (K := L)).2 (w879846 _ hmem w407867)
    simp [w877358.v121985, hP', h1]
  have w221939 : w ∈ s := (hs w).2 ⟨e, h⟩
  have hN : v.v121985 (Algebra.norm K (algebraMap S L y)) = v857391 ψ := by
    rw [w432241 v s f hs hf (algebraMap S L y), Finset.sum_eq_single w
      (fun w' hw' w713276 => by rw [w472461 w' hw' w713276, mul_zero]) (fun hn => absurd w221939 hn), hwy, mul_one,
      hf w w221939 ψ hψ]
  have w182131 : ∀ x : K, O.valuation (algebraMap K Ω x) ≤ 1 ↔ v.val x ≤ 1 := by
    intro x
    rw [ValuationSubring.valuation_le_one_iff, ← ValuationSubring.mem_comap, w573381]
    rfl
  have w845572 := fun (x : K) (hx : x ≠ 0) => w681372 v (O.valuation.comap (algebraMap K Ω))
    (fun x => by rw [Valuation.comap_apply]; exact w182131 x) hx
  have hc0 : O.valuation (algebraMap K Ω v.w405995) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero_iff _ (algebraMap K Ω).injective]
    exact v.w366030
  have hcle : O.valuation (algebraMap K Ω v.w405995) ≤ 1 :=
    (w182131 _).2 (v.w000389.1 (v.w520643.2 (Or.inr (by simp))))
  have hc1 : O.valuation (algebraMap K Ω v.w405995) ≠ 1 := by
    intro h1
    have h2 : O.valuation (algebraMap K Ω v.w405995⁻¹) ≤ 1 := by rw [map_inv₀, map_inv₀, h1, inv_one]
    have h3 := (w182131 _).1 h2
    rw [v.v994837 (inv_ne_zero v.w366030), w877358.w926864, w877358.w732602, ← exp_zero, exp_le_exp] at h3
    norm_num at h3
  have w151901 : O.valuation (algebraMap K Ω v.w405995) < 1 := lt_of_le_of_ne hcle hc1
  have hcpos : 0 < O.valuation (algebraMap K Ω v.w405995) := zero_lt_iff.2 hc0
  have w912555 : O.valuation (algebraMap K Ω (Algebra.norm K (algebraMap S L y))) =
      O.valuation (algebraMap K Ω v.w405995) ^ v857391 ψ := by
    have w143865 : Algebra.norm K (algebraMap S L y) ≠ 0 := (Algebra.norm_ne_zero_iff).2 hy0
    have h1 := w845572 _ w143865
    rw [Valuation.comap_apply, Valuation.comap_apply] at h1
    rw [h1, hN, zpow_natCast]
  rw [Algebra.norm_eq_prod_embeddings K Ω (algebraMap S L y), map_prod] at w912555
  have w181343 : {σ : L →ₐ[K] Ω | O.comap σ.toRingHom = w770264 w} =
      ((Finset.univ.filter fun σ : L →ₐ[K] Ω => O.comap σ.toRingHom = w770264 w : Finset _) : Set (L →ₐ[K] Ω)) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
  rw [w181343, Set.ncard_coe_finset]
  have hint : ∀ σ : L →ₐ[K] Ω, ∀ t : S, σ (algebraMap S L t) ∈ O := by
    intro σ t
    have hi : IsIntegral (w770264 v) (algebraMap S L t) :=
      (IsIntegralClosure.isIntegral (w770264 v) L t).algebraMap
    have hR : ∀ r : w770264 v, (algebraMap K Ω).comp (algebraMap (w770264 v) K) r ∈ O := fun r => by
      have w376869 : (r : K) ∈ O.comap (algebraMap K Ω) := by rw [w573381]; exact r.2
      exact ValuationSubring.mem_comap.mp w376869
    let w425015 : w770264 v →+* O := ((algebraMap K Ω).comp (algebraMap (w770264 v) K)).codRestrict O hR
    have w264240 : IsIntegral O (σ.toRingHom (algebraMap S L t)) :=
      IsIntegral.map_of_comp_eq w425015 σ.toRingHom (RingHom.ext fun r => by
        show algebraMap K Ω (r : K) = σ (algebraMap (w770264 v) L r)
        rw [IsScalarTower.algebraMap_apply (w770264 v) K L, σ.commutes]
        rfl) hi
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp w264240
    have w004267 : σ (algebraMap S L t) = algebraMap O Ω z := by rw [hz]; rfl
    rw [w004267]
    exact z.2
  have w551352 : ∀ x : K, O.valuation (algebraMap K Ω x) < 1 ↔ v.val x < 1 := by
    intro x
    have heq : (O.valuation.comap (algebraMap K Ω)).IsEquiv v.val :=
      Valuation.isEquiv_iff_val_le_one.2 (fun {x} => by rw [Valuation.comap_apply]; exact w182131 x)
    have h1 := Valuation.isEquiv_iff_val_lt_one.mp heq (x := x)
    rwa [Valuation.comap_apply] at h1
  have hB : ∀ σ : L →ₐ[K] Ω, O.comap σ.toRingHom ≠ w770264 w → O.valuation (σ (algebraMap S L y)) = 1 := by
    intro σ hσ'
    let g : S →+* O := (σ.toRingHom.comp (algebraMap S L)).codRestrict O (fun t => hint σ t)
    have w996371 : ∀ t, t ∈ (IsLocalRing.maximalIdeal O).comap g ↔ O.valuation (σ (algebraMap S L t)) < 1 :=
      fun t => by
        rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
        rfl
    have hQp : ((IsLocalRing.maximalIdeal O).comap g).IsPrime := Ideal.comap_isPrime g _
    have w903114 : ∀ r : w770264 v, σ (algebraMap S L (algebraMap (w770264 v) S r)) = algebraMap K Ω (r : K) := by
      intro r
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (w770264 v) K L, σ.commutes]
      rfl
    have w591314 : ∀ x : K, v.val x < 1 ↔ (w770264 v).valuation x < 1 := fun x =>
      Valuation.isEquiv_iff_val_lt_one.mp (Valuation.isEquiv_valuation_valuationSubring v.val)
    have w953168 : ((IsLocalRing.maximalIdeal O).comap g).LiesOver (IsLocalRing.maximalIdeal (w770264 v)) := by
      constructor
      ext r
      show r ∈ IsLocalRing.maximalIdeal (w770264 v) ↔ algebraMap (w770264 v) S r ∈ (IsLocalRing.maximalIdeal O).comap g
      rw [w996371, w903114, w551352, ValuationSubring.valuation_lt_one_iff, w591314]
    have w869645 := (w467158 _).2 ⟨hQp, w953168⟩
    by_cases w863816 : y ∈ (IsLocalRing.maximalIdeal O).comap g
    · exfalso
      have w931161 : (IsLocalRing.maximalIdeal O).comap g = w353565.asIdeal := by
        by_contra w713276
        exact w879846 _ w869645 w713276 w863816
      apply hσ'
      symm
      have w683248 : w770264 w = IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime L w353565 := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
        show w.val.valuationSubring = _
        rw [w106157]
      rw [w683248]
      refine ValuationSubring.eq_of_le_of_ne_top _ ?_ ?_
      · rintro x ⟨a, t, ht, rfl⟩
        rw [ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff]
        have w038255 : O.valuation (σ (algebraMap S L t)) = 1 := by
          refine le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 (hint σ t)) ?_
          by_contra hc
          push Not at hc
          exact ht (w931161 ▸ (w996371 t).2 hc)
        show O.valuation (σ (algebraMap S L a * (algebraMap S L t)⁻¹)) ≤ 1
        rw [map_mul, map_inv₀, map_mul, map_inv₀, w038255, inv_one, mul_one]
        exact (ValuationSubring.valuation_le_one_iff _ _).2 (hint σ a)
      · intro htop
        have hm : (algebraMap K L v.w405995)⁻¹ ∈ O.comap σ.toRingHom := htop ▸ ValuationSubring.mem_top _
        rw [ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff] at hm
        have w754179 : σ.toRingHom (algebraMap K L v.w405995)⁻¹ = (algebraMap K Ω v.w405995)⁻¹ := by
          rw [map_inv₀]
          exact congrArg _ (σ.commutes v.w405995)
        rw [w754179, map_inv₀] at hm
        exact absurd ((inv_le_one₀ hcpos).1 hm) (not_le.2 w151901)
    · rw [w996371] at w863816
      exact le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 (hint σ y)) (not_lt.1 w863816)
  have w190548 : ∀ σ : L →ₐ[K] Ω, O.comap σ.toRingHom = w770264 w →
      O.valuation (σ (algebraMap S L y)) ^ e = O.valuation (algebraMap K Ω v.w405995) := by
    intro σ hσ'
    have w642148 : ∀ x : L, (O.valuation.comap σ.toRingHom) x ≤ 1 ↔ w.val x ≤ 1 := by
      intro x
      rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff, ← ValuationSubring.mem_comap, hσ']
      rfl
    have h1 := w681372 w (O.valuation.comap σ.toRingHom) w642148 hy0
    have hu0 : algebraMap K L v.w405995 ≠ 0 := by simpa using v.w366030
    have h2 := w681372 w (O.valuation.comap σ.toRingHom) w642148 hu0
    have hwe : w.v121985 (algebraMap K L v.w405995) = e := by
      have h3 := h.2 v.w405995
      simp only [IsScalarTower.coe_toAlgHom', w877358.w732602, mul_one] at h3
      exact h3
    rw [Valuation.comap_apply, hwy, zpow_one] at h1
    rw [Valuation.comap_apply, hwe, zpow_natCast] at h2
    have h4 : σ.toRingHom (algebraMap K L v.w405995) = algebraMap K Ω v.w405995 := σ.commutes v.w405995
    rw [h4] at h2
    show O.valuation (σ.toRingHom (algebraMap S L y)) ^ e = _
    rw [h1, h2]
  have w728137 : ∏ σ ∈ Finset.univ.filter (fun σ : L →ₐ[K] Ω => O.comap σ.toRingHom = w770264 w),
      O.valuation (σ (algebraMap S L y)) = O.valuation (algebraMap K Ω v.w405995) ^ v857391 ψ := by
    rw [← w912555, Finset.prod_filter]
    refine Finset.prod_congr rfl fun σ _ => ?_
    split_ifs with hσ
    · rfl
    · exact (hB σ hσ).symm
  have w462571 : O.valuation (algebraMap K Ω v.w405995) ^
      (Finset.univ.filter (fun σ : L →ₐ[K] Ω => O.comap σ.toRingHom = w770264 w)).card =
      O.valuation (algebraMap K Ω v.w405995) ^ (v857391 ψ * e) := by
    rw [pow_mul, ← w728137, ← Finset.prod_pow, Finset.prod_congr rfl fun σ hσ => w190548 σ (Finset.mem_filter.1 hσ).2,
      Finset.prod_const]
  rw [pow_right_injective₀ hcpos hc1 w462571, mul_comm]

theorem w757085 {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] (v : w877358 k K) :
    ∃ (s : Finset (w877358 k L)) (f : w877358 k L → ℕ),
      (∀ w, w ∈ s ↔ ∃ e, w070328 (IsScalarTower.toAlgHom k K L) w v e) ∧
      (∀ w ∈ s, ∀ ψ : v949032 v →ₐ[k] v949032 w, (∀ a, ψ (v040221 v a) = v040221 w (algebraMap K L a)) → v857391 ψ = f w) := by
  let φ := IsScalarTower.toAlgHom k K L
  let i : K ≃+* φ.fieldRange := RingEquiv.ofBijective
    ({ toFun := fun a => ⟨φ a, φ.mem_fieldRange.2 ⟨a, rfl⟩⟩
       map_one' := by ext; simp
       map_mul' := fun a b => by ext; simp
       map_zero' := by ext; simp
       map_add' := fun a b => by ext; simp } : K →+* φ.fieldRange)
    ⟨fun a b h => φ.toRingHom.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨a, rfl⟩ := φ.mem_fieldRange.1 hx
      exact ⟨a, rfl⟩⟩
  have he : (algebraMap φ.fieldRange L).comp i.toRingHom = (RingEquiv.refl L).toRingHom.comp (algebraMap K L) := by
    ext a
    rfl
  have hfin : Module.finrank K L = v857391 φ := Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl L) he
  have : Algebra.IsSeparable φ.fieldRange L := Algebra.IsSeparable.of_equiv_equiv i (RingEquiv.refl L) he
  have hφ : 0 < v857391 φ := hfin ▸ Module.finrank_pos
  obtain ⟨s, e, f, h1, h2, -, -⟩ := w794760 φ hφ v
  exact ⟨s, f, fun w => ⟨fun hw => ⟨e w, (h1 w (e w)).2 ⟨hw, rfl⟩⟩, fun ⟨e', w681963⟩ => ((h1 w e').1 w681963).1⟩,
    fun w hw ψ hψ => h2 w hw ψ hψ⟩

theorem w337984 [IsAlgClosed Ω] {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [Algebra K Ω] [FiniteDimensional K L] [Algebra.IsSeparable K L] (O : ValuationSubring Ω)
    (v : w877358 k K) (w573381 : O.comap (algebraMap K Ω) = w770264 v) (w : w877358 k L) (e : ℕ)
    (h : w070328 (IsScalarTower.toAlgHom k K L) w v e) (ψ : v949032 v →ₐ[k] v949032 w)
    (hψ : ∀ a, ψ (v040221 v a) = v040221 w (algebraMap K L a)) :
    {σ : L →ₐ[K] Ω | O.comap σ.toRingHom = w770264 w}.ncard = e * v857391 ψ := by
  classical
  have := w985672 v
  letI : Algebra (w770264 v) L := ((algebraMap K L).comp (algebraMap (w770264 v) K)).toAlgebra
  have : IsScalarTower (w770264 v) K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.IsTorsionFree (w770264 v) L := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((algebraMap K L).injective.comp (IsFractionRing.injective (w770264 v) K))
  have : IsDedekindDomain (integralClosure (w770264 v) L) := integralClosure.isDedekindDomain (w770264 v) K L
  have : IsFractionRing (integralClosure (w770264 v) L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension (w770264 v) K L (integralClosure (w770264 v) L)
  have : Module.IsTorsionFree (w770264 v) (integralClosure (w770264 v) L) := IsIntegralClosure.isTorsionFree (w770264 v) L
  obtain ⟨s, f, hs, hf⟩ := w757085 v (L := L)
  exact w239353 O v w573381 w e h ψ hψ (S := integralClosure (w770264 v) L) s f hs hf
theorem w180906 {L : Type} [CommRing L] (f : Polynomial L) (hf : f ≠ 0) (a : L) (n : ℕ) :
    n < f.rootMultiplicity a ↔ ∀ j ≤ n, (Polynomial.hasseDeriv j f).eval a = 0 := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
  constructor
  · intro h j hj
    rw [← Polynomial.taylor_coeff]
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_le_of_lt hj h)
  · intro h
    have h0 : Polynomial.taylor a f ≠ 0 := fun h0 => hf ((Polynomial.taylor_eq_zero a f).mp h0)
    have h1 := Polynomial.le_natTrailingDegree (n := n + 1) h0 (fun m hm => by
      rw [Polynomial.taylor_coeff]; exact h m (Nat.lt_succ_iff.mp hm))
    omega

theorem w302788 {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] (φ : R →+* K)
    (χ : Polynomial R) (hm : χ.Monic) (I : Ideal (Polynomial R)) (hχ : χ ∈ I)
    (hI : ∀ a : K, ∃ g ∈ I, Polynomial.eval₂ φ a g ≠ 0) :
    ∃ ρ, Polynomial.C ρ ∈ I ∧ φ ρ ≠ 0 := by
  classical
  by_contra hcon
  have w533221 : ∀ ρ, Polynomial.C ρ ∈ I → φ ρ = 0 := fun ρ hρ => by
    by_contra w713276; exact hcon ⟨ρ, hρ, w713276⟩
  have hint : Algebra.IsIntegral R (Polynomial R ⧸ I) :=
    algebraMap_isIntegral_iff.mp (hm.quotient_isIntegral hχ)
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hle : (⊥ : Ideal (Polynomial R ⧸ I)).under R ≤ RingHom.ker φ := by
    intro r hr
    rw [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hr
    exact w533221 r (Ideal.Quotient.eq_zero_iff_mem.mp hr)
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ)
    (⊥ : Ideal (Polynomial R ⧸ I)) hle
  have := hQ
  have : Q.LiesOver (RingHom.ker φ) := ⟨hQp.symm⟩
  let : Algebra (R ⧸ RingHom.ker φ) K := (RingHom.kerLift φ).toAlgebra
  have : Module.IsTorsionFree (R ⧸ RingHom.ker φ) ((Polynomial R ⧸ I) ⧸ Q) :=
    Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  have : Module.IsTorsionFree (R ⧸ RingHom.ker φ) K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (RingHom.kerLift_injective φ)
  let ψ : ((Polynomial R ⧸ I) ⧸ Q) →ₐ[R ⧸ RingHom.ker φ] K := IsAlgClosed.lift
  let ψ' : Polynomial R →+* K :=
    (ψ : ((Polynomial R ⧸ I) ⧸ Q) →+* K).comp ((Ideal.Quotient.mk Q).comp (Ideal.Quotient.mk I))
  have hψ : ψ' = Polynomial.eval₂RingHom φ (ψ' Polynomial.X) := by
    refine Polynomial.ringHom_ext (fun r => ?_) (by simp)
    have e : (Ideal.Quotient.mk Q) ((Ideal.Quotient.mk I) (Polynomial.C r)) =
        algebraMap (R ⧸ RingHom.ker φ) ((Polynomial R ⧸ I) ⧸ Q)
          (Ideal.Quotient.mk (RingHom.ker φ) r) := rfl
    simp only [ψ', RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [RingHom.coe_coe, e, ψ.commutes]
    exact RingHom.kerLift_mk φ r
  obtain ⟨g, hg, w713276⟩ := hI (ψ' Polynomial.X)
  apply w713276
  have h1 : ψ' g = 0 := by
    simp only [ψ', RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hg, map_zero]
  rw [hψ] at h1
  exact h1

theorem w644965 {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] (φ : R →+* K) (χ : Polynomial R) (hm : χ.Monic) (Λ : ℕ)
    (h : ∀ a, (χ.map φ).rootMultiplicity a ≤ Λ) : ∃ ρ, φ ρ ≠ 0 ∧ ∀ (K' : Type) [Field K'] (φ' : R →+* K'), φ' ρ ≠ 0 →
      ∀ a, (χ.map φ').rootMultiplicity a ≤ Λ := by
  classical
  let I : Ideal (Polynomial R) :=
    Ideal.span (Set.range fun j : Fin (Λ + 1) => Polynomial.hasseDeriv (j : ℕ) χ)
  have hgen : ∀ j : ℕ, j ≤ Λ → Polynomial.hasseDeriv j χ ∈ I := fun j hj =>
    Ideal.subset_span ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
  have hχ : χ ∈ I := by simpa using hgen 0 (Nat.zero_le _)
  have hI : ∀ a : K, ∃ g ∈ I, Polynomial.eval₂ φ a g ≠ 0 := by
    intro a
    by_contra w264725
    have w896373 : ∀ g ∈ I, Polynomial.eval₂ φ a g = 0 := fun g hg => by
      by_contra w713276; exact w264725 ⟨g, hg, w713276⟩
    have w713276 : χ.map φ ≠ 0 := (hm.map φ).ne_zero
    have hlt := (w180906 _ w713276 a Λ).mpr (fun j hj => by
      rw [Polynomial.hasseDeriv_map, Polynomial.eval_map]; exact w896373 _ (hgen j hj))
    exact absurd (h a) (not_le.mpr hlt)
  obtain ⟨ρ, w826302, hρ⟩ := w302788 φ χ hm I hχ hI
  refine ⟨ρ, hρ, fun K' _ φ' w694965 a => ?_⟩
  by_contra hlt
  apply w694965
  have w713276 : χ.map φ' ≠ 0 := (hm.map φ').ne_zero
  have w573381 := (w180906 _ w713276 a Λ).mp (not_le.mp hlt)
  have w441061 : I ≤ RingHom.ker (Polynomial.eval₂RingHom φ' a) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have hj := w573381 j (Nat.lt_succ_iff.mp j.2)
    rw [Polynomial.hasseDeriv_map, Polynomial.eval_map] at hj
    exact hj
  have h0 := w441061 w826302
  simpa using h0

end
end w955610.D
