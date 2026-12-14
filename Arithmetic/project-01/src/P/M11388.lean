import Mathlib
set_option autoImplicit false
noncomputable section
namespace w803620.w185027
open Set Polynomial
section
variable {A M L : Type} [CommRing A] [IsDomain A] [Field M] [Field L] [Algebra A M] [IsFractionRing A M] [Algebra M L] [FiniteDimensional M L] [Algebra.IsSeparable M L]
theorem v757872 {θ : L} {q : L[X]} {χ : M[X]} (e : (X - C θ) * q = χ.map (algebraMap M L)) (h : ∀ τ τ' : L →ₐ[M] AlgebraicClosure L, τ θ = τ' θ → τ = τ') (g : L) :
    ∑ i ∈ Finset.range (q.natDegree + 1), algebraMap M L (Algebra.trace M L (g * q.coeff i)) * θ ^ i = g * q.eval θ := by
  let ι := IsScalarTower.toAlgHom M L (AlgebraicClosure L)
  apply ι.toRingHom.injective
  have k : ∀ τ : L →ₐ[M] AlgebraicClosure L, (ι θ - τ θ) * q.eval₂ (τ : L →+* AlgebraicClosure L) (ι θ) = χ.eval₂ (algebraMap M (AlgebraicClosure L)) (ι θ) := fun τ => by
    simpa [eval₂_map] using congrArg (eval₂ (τ : L →+* AlgebraicClosure L) (ι θ)) e
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul, map_pow, AlgHom.commutes, trace_eq_sum_embeddings (AlgebraicClosure L), Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single ι (fun τ _ n => ?_) fun n => (n (Finset.mem_univ _)).elim]
  · simp only [eval_eq_sum_range, map_sum, map_mul, map_pow, Finset.mul_sum, mul_assoc]
  · have := (mul_eq_zero.1 ((k τ).trans ((k ι).symm.trans (by rw [sub_self, zero_mul])))).resolve_left fun z => n (h _ _ (sub_eq_zero.1 z).symm)
    rw [eval₂_eq_sum_range] at this
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ this
theorem v807956 [IsNoetherianRing A] {π : A} (p : Prime π) : ∃ V : Subalgebra A M, (∀ x, x ∈ V ↔ ∃ a b, ¬ π ∣ b ∧ x = algebraMap A M a * (algebraMap A M b)⁻¹) ∧
    (∀ x : L, IsIntegral V x → Algebra.trace M L x ∈ V) ∧ ∀ g : L, (∀ O : ValuationSubring L, IsDiscreteValuationRing O → (∀ x, IsIntegral V x → x ∈ O) →
      (∀ x ∈ O, ∃ a b, IsIntegral V a ∧ IsIntegral V b ∧ b⁻¹ ∈ O ∧ x = a / b) → g ∈ O) → IsIntegral V g := by
  have := (Ideal.span_singleton_prime p.ne_zero).2 p
  let V := Localization.subalgebra.ofField M _ (Ideal.span {π}).primeCompl_le_nonZeroDivisors
  have : IsLocalRing V := IsLocalization.AtPrime.isLocalRing V (Ideal.span {π})
  have : IsNoetherianRing V := IsLocalization.isNoetherianRing (Ideal.span {π}).primeCompl V inferInstance
  have : IsFractionRing V M := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Ideal.span {π}).primeCompl V M
  have pr : (IsLocalRing.maximalIdeal V).IsPrincipal := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {π}) V, Ideal.map_span, image_singleton]
    exact ⟨_, rfl⟩
  have : IsDedekindDomain V := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain V).out 5 3).1 pr
  have := integralClosure.isDedekindDomain V M L
  have := integralClosure.isFractionRing_of_finite_extension (A := V) M L
  refine ⟨V, fun x => exists₂_congr fun a b => exists_prop.trans (and_congr_left' Ideal.mem_span_singleton.not), fun x h => ?_, fun g h => ?_⟩
  · obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := M) h)
    exact e ▸ y.2
  · obtain ⟨y, e⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := integralClosure V L) L g fun v => by
      have := h (v.valuationSubringAtPrime L) (IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (integralClosure V L) v.ne_bot _)
        (fun x a => ⟨⟨x, a⟩, 1, one_mem _, by simp⟩) fun x ⟨a, b, s, e⟩ => ⟨a, b, a.2, b.2, ⟨1, b, s, by simp⟩, e.trans (div_eq_mul_inv _ _).symm⟩
      rwa [v.valuationSubringAtPrime_eq_valuationSubring] at this
    exact e ▸ y.2
variable {F E K : Type} [Field F] [Field E] [Field K] [Algebra F L] [Algebra E K] [FiniteDimensional E K] (φ : E →+* M) (j : K →+* L) (c : (algebraMap M L).comp φ = j.comp (algebraMap E K))
include c
theorem w570504 [Algebra.IsSeparable E K] (gen : ∀ G : Subfield L, (∀ x, algebraMap M L x ∈ G) → (∀ y, j y ∈ G) → ∀ x, x ∈ G) :
    ∃ (s : Finset ℕ) (β γ : ℕ → K), ∀ x : L, x = ∑ i ∈ s, algebraMap M L (Algebra.trace M L (x * j (β i))) * j (γ i) := by
  have pb := Field.powerBasisOfFiniteOfSeparable E K
  have w022064 : ((minpoly E pb.gen).map (algebraMap E K)).IsRoot pb.gen := (eval_map_algebraMap _ _).trans (minpoly.aeval E pb.gen)
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 w022064
  have q0 : q.eval pb.gen ≠ 0 := fun e => (Algebra.IsSeparable.isSeparable E pb.gen).aeval_derivative_ne_zero (minpoly.aeval E pb.gen) (by
    rw [← eval_map_algebraMap, ← derivative_map, hq]
    simp [e])
  have d := v757872 (θ := j pb.gen) (q := q.map j) (χ := (minpoly E pb.gen).map φ) (by
    rw [Polynomial.map_map, c, ← Polynomial.map_map, hq, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]) fun τ τ' e =>
      AlgHom.ext (gen ((τ : L →+* AlgebraicClosure L).eqLocusField (τ' : L →+* AlgebraicClosure L)) (fun x => (τ.commutes x).trans (τ'.commutes x).symm) fun y => by
        obtain ⟨f, rfl⟩ := pb.exists_eq_aeval' y
        show τ (j (aeval pb.gen f)) = τ' (j (aeval pb.gen f))
        rw [map_aeval_eq_aeval_map c f, ← aeval_algHom_apply, ← aeval_algHom_apply, e])
  refine ⟨Finset.range ((q.map j).natDegree + 1), q.coeff, fun i => pb.gen ^ i / q.eval pb.gen, fun x => ?_⟩
  have := d x
  simp only [coeff_map, eval_map_apply] at this
  simp only [map_div₀, map_pow, ← mul_div_assoc, ← Finset.sum_div]
  exact (eq_div_iff ((_root_.map_ne_zero j).2 q0)).2 this.symm
theorem w018580 [IsNoetherianRing A] [UniqueFactorizationMonoid A] {s : Finset ℕ} {β γ : ℕ → K} (d : ∀ x : L, x = ∑ i ∈ s, algebraMap M L (Algebra.trace M L (x * j (β i))) * j (γ i))
    (R : Subring L) (w915629 : ∀ y, j y ∈ R) (w604354 : ∀ a, algebraMap M L (algebraMap A M a) ∈ R) (sp : ∀ x ∈ R, x ∈ Submodule.span F (range j))
    (w929975 : ∀ x, ∃ a, algebraMap M L (algebraMap A M a) = algebraMap F L x)
    (fr : ∀ x, ∃ u w : A, w ≠ 0 ∧ (algebraMap M L (algebraMap A M w))⁻¹ ∈ R ∧ φ x = algebraMap A M u * (algebraMap A M w)⁻¹) (g : L)
    (h : ∀ O : ValuationSubring L, IsDiscreteValuationRing O → (∀ c, algebraMap F L c ∈ O) → (∀ y, j y ∈ O) →
      (∀ δ : Derivation F L L, (∀ y, δ (j y) ∈ range j) → ∀ x ∈ O, δ x ∈ O) → g ∈ O) : g ∈ R := by
  have w842588 := IsFractionRing.injective A M
  rw [d g]
  refine sum_mem fun i _ => mul_mem ?_ (w915629 _)
  obtain ⟨a, ⟨b, w277002⟩, r, e⟩ := IsFractionRing.exists_reduced_fraction A (Algebra.trace M L (g * j (β i)))
  rw [IsFractionRing.mk'_eq_div] at e
  dsimp only at e r
  have inv : ∀ w : A, w ∣ b → (algebraMap M L (algebraMap A M w))⁻¹ ∈ R := fun w => by
    refine UniqueFactorizationMonoid.induction_on_prime w (fun _ => by simp) (fun u ⟨u, e⟩ _ => by rw [← e, ← map_inv₀, ← map_units_inv]; exact w604354 _) fun w π _ p ih v => ?_
    rw [map_mul, map_mul, mul_inv]
    refine mul_mem (by_contra fun n => ?_) (ih ((dvd_mul_left w π).trans v))
    obtain ⟨V, mem, tr, int⟩ := v807956 (M := M) (L := L) p
    have w136914 : ∀ x : M, x ∈ V → IsIntegral V (algebraMap M L x) := fun x a => isIntegral_algebraMap (x := (⟨x, a⟩ : V))
    have w845970 : ∀ x, φ x ∈ V := fun x => by
      obtain ⟨u, w, w579066, w963894, e⟩ := fr x
      refine (mem _).2 ⟨u, w, fun ⟨t, f⟩ => n ?_, e⟩
      have := mul_mem w963894 (w604354 t)
      rwa [f, map_mul, map_mul, mul_inv, inv_mul_cancel_right₀ ((_root_.map_ne_zero _).2 ((map_ne_zero_iff _ w842588).2 (right_ne_zero_of_mul (f ▸ w579066))))] at this
    have w888800 : ∀ y, IsIntegral V (j y) := fun y => (Algebra.IsIntegral.isIntegral (R := E) y).map_of_comp_eq (φ.codRestrict V w845970) j c
    have gi := int g fun O o l u => by
      have w654381 : ∀ a, algebraMap M L (algebraMap A M a) ∈ O := fun a => l _ (w136914 _ (V.algebraMap_mem a))
      have w752463 : ∀ c, algebraMap F L c ∈ O := fun c => (w929975 c).elim fun a e => e ▸ w654381 a
      refine h O o w752463 (fun y => l _ (w888800 y)) fun δ k x hx => ?_
      have w732350 : ∀ y, δ (j y) ∈ O := fun y => (k y).elim fun w e => e ▸ l _ (w888800 w)
      have w269440 : ∀ a b : L, a ∈ O → b ∈ O → b⁻¹ ∈ O → δ a ∈ O → δ b ∈ O → δ (a / b) ∈ O := fun a b a1 w747348 w583709 a2 w462446 => by
        rw [δ.leibniz_div]
        exact mul_mem (pow_mem w583709 2) (sub_mem (mul_mem w747348 a2) (mul_mem a1 w462446))
      have w214359 : ∀ x ∈ R, δ x ∈ O := fun x a => Submodule.span_induction (s := range j) (p := fun x _ => δ x ∈ O) (fun _ ⟨y, e⟩ => e ▸ w732350 y) (by simp) (fun _ _ _ _ a b => by simpa using add_mem a b)
        (fun c _ _ a => by rw [δ.map_smul, Algebra.smul_def]; exact mul_mem (w752463 c) a) (sp x a)
      have w175369 : ∀ x, IsIntegral V x → δ x ∈ O := fun x a => by
        rw [d x, map_sum]
        refine sum_mem fun i _ => ?_
        have w := tr _ (a.mul (w888800 (β i)))
        rw [δ.leibniz]
        refine add_mem (mul_mem (l _ (w136914 _ w)) (w732350 _)) (mul_mem (l _ (w888800 _)) ?_)
        obtain ⟨a, b, n, e⟩ := (mem _).1 w
        rw [e, ← div_eq_mul_inv, map_div₀]
        exact w269440 _ _ (w654381 a) (w654381 b) (map_inv₀ (algebraMap M L) _ ▸ l _ (w136914 _ ((mem _).2 ⟨1, b, n, by rw [map_one, one_mul]⟩))) (w214359 _ (w604354 a)) (w214359 _ (w604354 b))
      obtain ⟨a, b, a1, w747348, w583709, rfl⟩ := u x hx
      exact w269440 a b (l _ a1) (l _ w747348) w583709 (w175369 _ a1) (w175369 _ w747348)
    obtain ⟨a', b', n', e'⟩ := (mem _).1 (tr _ (gi.mul (w888800 (β i))))
    have v' := (dvd_mul_right π w).trans v
    rw [← e, ← div_eq_mul_inv, div_eq_div_iff ((map_ne_zero_iff _ w842588).2 (nonZeroDivisors.ne_zero w277002)) ((map_ne_zero_iff _ w842588).2 fun z : b' = 0 => n' (z ▸ dvd_zero π)), ← map_mul, ← map_mul] at e'
    exact p.not_isUnit (r ((p.dvd_or_dvd ((v'.mul_left a').trans (w842588 e').symm.dvd)).resolve_right n') v')
  rw [← e, map_div₀, div_eq_mul_inv]
  exact mul_mem (w604354 a) (inv b dvd_rfl)
end
open IntermediateField
variable {k F L K σ : Type} [Field k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K]
theorem v460242 {z : σ → K} (t : IsTranscendenceBasis k z) (h : (⊤ : IntermediateField k K).FG) : FiniteDimensional (adjoin k (range z)) K := by
  have := t.isAlgebraic_field
  have := fg_top_iff.1 h
  have := Algebra.EssFiniteType.of_comp k (adjoin k (range z)) K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic
theorem v537254 [CharZero k] [Finite σ] (j : K →ₐ[k] L) {z : σ → K} (t : IsTranscendenceBasis k z) (fg : (⊤ : IntermediateField k K).FG) (t' : IsTranscendenceBasis F (j ∘ z))
    (fg' : (⊤ : IntermediateField F L).FG) (hj : adjoin F (range j) = ⊤) (g : L) (h : ∀ O : ValuationSubring L, IsDiscreteValuationRing O → (∀ c, algebraMap F L c ∈ O) → (∀ y, j y ∈ O) →
      (∀ δ : Derivation F L L, (∀ y, δ (j y) ∈ range j) → ∀ x ∈ O, δ x ∈ O) → g ∈ O) : g ∈ Submodule.span F (range j) := by
  have := v460242 t fg
  have := v460242 t' fg'
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have m : ∀ x ∈ adjoin k (range z), j x ∈ adjoin F (range (j ∘ z)) := fun x h =>
    (adjoin_le_iff (T := ((adjoin F (range (j ∘ z))).restrictScalars k).comap j)).2 (range_subset_iff.2 fun i => subset_adjoin F _ ⟨i, rfl⟩) h
  have fr := fun x => (mem_adjoin_range_iff F (j ∘ z) x).1
  have am : ∀ a : MvPolynomial σ F, MvPolynomial.aeval (j ∘ z) a ∈ adjoin F (range (j ∘ z)) := fun a => (mem_adjoin_range_iff _ _ _).2 ⟨a, 1, by simp⟩
  generalize adjoin F (range (j ∘ z)) = M at *
  let φ : adjoin k (range z) →+* M := ((j : K →+* L).comp (algebraMap _ K)).codRestrict _ fun y => m _ y.2
  let _ : Algebra (MvPolynomial σ F) M := ((MvPolynomial.aeval (j ∘ z) : MvPolynomial σ F →ₐ[F] L).toRingHom.codRestrict M am).toAlgebra
  have w842588 : Function.Injective (algebraMap (MvPolynomial σ F) M) := fun a b e => t'.1 (congrArg Subtype.val e)
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 w842588
  have := IsFractionRing.of_field (MvPolynomial σ F) M fun x => (fr _ x.2).imp fun a e => e.imp fun b e => Subtype.ext e
  obtain ⟨s, β, γ, d⟩ := w570504 φ (j : K →+* L) rfl fun G a b x =>
    (hj.ge.trans ((adjoin_le_iff (T := G.toIntermediateField fun c => a (algebraMap F M c))).2 (range_subset_iff.2 b))) (mem_top (x := x))
  let R := Algebra.adjoin F (range j)
  have w915629 : ∀ y, j y ∈ R := fun y => Algebra.subset_adjoin ⟨y, rfl⟩
  have w604354 : ∀ a : MvPolynomial σ F, MvPolynomial.aeval (j ∘ z) a ∈ R := fun a => Algebra.adjoin_mono (range_comp_subset_range z j) ((Algebra.adjoin_range_eq_range_aeval F _).ge ⟨a, rfl⟩)
  have sp : ∀ x ∈ R, x ∈ Submodule.span F (range j) := fun x a => by
    have := (Algebra.adjoin_eq_span F (range j)).le a
    rwa [show range j = MonoidHom.mrange j from rfl, Submonoid.closure_eq] at this
  have ke : ∀ b : MvPolynomial σ k, MvPolynomial.aeval (j ∘ z) (b.map (algebraMap k F)) = j (MvPolynomial.aeval z b) := fun b => by
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.comp_aeval_apply]
    rfl
  refine sp g (w018580 (A := MvPolynomial σ F) φ (j : K →+* L) rfl d R.toSubring w915629 w604354 sp (fun x => ⟨MvPolynomial.C x, MvPolynomial.aeval_C (j ∘ z) x⟩) (fun x => ?_) g h)
  obtain ⟨u, w, e⟩ := (mem_adjoin_range_iff k z _).1 x.2
  by_cases w579066 : MvPolynomial.aeval z w = 0
  · exact ⟨0, 1, one_ne_zero, by simp, by rw [show x = 0 from Subtype.ext (by simpa [w579066] using e)]; simp⟩
  refine ⟨u.map (algebraMap k F), w.map (algebraMap k F), fun f => (_root_.map_ne_zero j).2 w579066 (by rw [← ke, f, map_zero]), ?_, Subtype.ext ?_⟩
  · show (MvPolynomial.aeval (j ∘ z) _)⁻¹ ∈ R
    rw [ke, ← map_inv₀]
    exact w915629 _
  · show j x = MvPolynomial.aeval (j ∘ z) _ * (MvPolynomial.aeval (j ∘ z) _)⁻¹
    rw [ke, ke, e, map_div₀, div_eq_mul_inv]
theorem w830396 [Finite σ] (j : K →ₐ[k] L) {z : σ → K} (t : IsTranscendenceBasis F (j ∘ z)) (e : Algebra.trdeg F L = Algebra.trdeg k K) : IsTranscendenceBasis k z :=
  (AlgebraicIndependent.of_comp j (t.1.restrictScalars (algebraMap k F).injective)).isTranscendenceBasis_of_trdeg_le_of_finite (e.symm.trans t.cardinalMk_eq_trdeg.symm).le
theorem w293545 [Fintype σ] [DecidableEq σ] (O : ValuationSubring L) (B : Matrix σ σ L) (h : ∀ a b, B a b ∈ O) : O.valuation B.det ≤ 1 := by
  rw [O.valuation_le_one_iff, Matrix.det_apply']
  exact sum_mem fun s _ => mul_mem (intCast_mem O _) (prod_mem fun i _ => h _ _)
end w803620.w185027
