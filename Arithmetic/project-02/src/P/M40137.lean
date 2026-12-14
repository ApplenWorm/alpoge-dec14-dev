import P.M83051

namespace w439130.w902588

open scoped Classical TensorProduct

private theorem w436174 {k R : Type} [Field k] [IsAlgClosed k] [CommRing R]
    [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] {r : R} (hr : r ≠ 0) :
    ∃ φ : R →ₐ[k] k, φ r ≠ 0 := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  have hj : (⊥ : Ideal R).jacobson = ⊥ :=
    IsJacobsonRing.out' _ Ideal.isRadical_bot
  have hr' : r ∉ (⊥ : Ideal R).jacobson := by rw [hj]; simpa using hr
  rw [Ideal.jacobson, Ideal.mem_sInf] at hr'
  push Not at hr'
  obtain ⟨m, ⟨-, hm⟩, hrm⟩ := hr'
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ m)
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := R ⧸ m)
  let e : k ≃ₐ[k] R ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k _) hb
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), ?_⟩
  simp only [AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ne_eq]
  intro h
  apply hrm
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply e.symm.injective
  simpa using h

private theorem w650454 (k K L : Type) [Field k] [IsAlgClosed k] [Field K]
    [Field L] [Algebra k K] [Algebra k L] : IsDomain (K ⊗[k] L) := by
  suffices NoZeroDivisors (K ⊗[k] L) from NoZeroDivisors.to_isDomain _
  refine ⟨fun {a b} hab => ?_⟩
  by_contra w713276
  push Not at w713276
  obtain ⟨ha, hb⟩ := w713276
  let e := Module.Basis.ofVectorSpace k L
  let B := Algebra.TensorProduct.basis K e
  let R := Algebra.adjoin k ((((B.repr a).frange ∪ (B.repr b).frange : Finset K)) : Set K)
  have w130204 : ∀ c, c = a ∨ c = b → ∀ i, B.repr c i ∈ R := by
    rintro c hc i
    by_cases h : B.repr c i = 0
    · rw [h]; exact zero_mem R
    · apply Algebra.subset_adjoin
      rcases hc with rfl | rfl
      · exact Finset.mem_union_left _ (Finsupp.mem_frange.2 ⟨h, i, rfl⟩)
      · exact Finset.mem_union_right _ (Finsupp.mem_frange.2 ⟨h, i, rfl⟩)
  have : Algebra.FiniteType k R := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset _)
  let ι : R ⊗[k] L →ₐ[k] K ⊗[k] L := Algebra.TensorProduct.map R.val (AlgHom.id k L)
  have hinj : Function.Injective ι := by
    change Function.Injective (LinearMap.rTensor L R.val.toLinearMap)
    exact Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  let lift : ∀ c : K ⊗[k] L, (∀ i, B.repr c i ∈ R) → R ⊗[k] L := fun c hc =>
    ∑ i ∈ (B.repr c).support, (⟨B.repr c i, hc i⟩ : R) ⊗ₜ[k] e i
  have hlift : ∀ c hc, ι (lift c hc) = c := by
    intro c hc
    simp only [lift, ι, map_sum, Algebra.TensorProduct.map_tmul, Subalgebra.coe_val,
      AlgHom.coe_id, id_eq]
    conv_rhs => rw [← B.linearCombination_repr c, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  set a₀ := lift a (w130204 a (.inl rfl))
  set b₀ := lift b (w130204 b (.inr rfl))
  have w913785 : a₀ * b₀ = 0 := hinj (by rw [map_mul, hlift, hlift, hab, map_zero])
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.2 ((map_ne_zero_iff _ B.repr.injective).2 ha)
  obtain ⟨j₀, w095346⟩ := Finsupp.support_nonempty_iff.2 ((map_ne_zero_iff _ B.repr.injective).2 hb)
  have hr : (⟨B.repr a i₀, w130204 a (.inl rfl) i₀⟩ : R) * ⟨B.repr b j₀, w130204 b (.inr rfl) j₀⟩ ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact fun h => (Finsupp.mem_support_iff.1 hi₀) (congrArg Subtype.val h)
    · exact fun h => (Finsupp.mem_support_iff.1 w095346) (congrArg Subtype.val h)
  obtain ⟨φ, hφ⟩ := w436174 (k := k) hr
  rw [map_mul] at hφ
  let Ψ : R ⊗[k] L →ₐ[k] L :=
    Algebra.TensorProduct.productMap ((Algebra.ofId k L).comp φ) (AlgHom.id k L)
  have hΨ : ∀ c hc, ∀ i ∈ (B.repr c).support, φ ⟨B.repr c i, hc i⟩ ≠ 0 → Ψ (lift c hc) ≠ 0 := by
    intro c hc i hi w096076 h
    simp only [lift, Ψ, map_sum, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.coe_comp,
      Function.comp_apply, Algebra.ofId_apply, AlgHom.coe_id, id_eq,
      ← Algebra.smul_def] at h
    exact w096076 (linearIndependent_iff'.1 e.linearIndependent _ _ h i hi)
  have h0 : Ψ a₀ * Ψ b₀ = 0 := by rw [← map_mul, w913785, map_zero]
  rcases mul_eq_zero.1 h0 with h | h
  · exact hΨ a _ i₀ hi₀ (left_ne_zero_of_mul hφ) h
  · exact hΨ b _ j₀ w095346 (right_ne_zero_of_mul hφ) h

private theorem w988031 {k K L : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] {x : L} (hx : Transcendental k x) :
    Transcendental K ((1 : K) ⊗ₜ[k] x) := by
  have hli : LinearIndependent k fun n : ℕ => x ^ n := by
    have h := (Polynomial.basisMonomials k).linearIndependent.map'
      (Polynomial.aeval x).toLinearMap
      (LinearMap.ker_eq_bot.2 ((transcendental_iff_injective).1 hx))
    convert h using 1
    ext n
    simp [Polynomial.coe_basisMonomials]
  have w382661 := Module.Flat.linearIndependent_one_tmul (S := K) hli
  rw [transcendental_iff_injective, injective_iff_map_eq_zero]
  intro p hp
  rw [Polynomial.aeval_eq_sum_range] at hp
  have hc : ∀ i ∈ Finset.range (p.natDegree + 1), p.coeff i = 0 := by
    refine linearIndependent_iff'.1 w382661 _ (fun i => p.coeff i) ?_
    rw [← hp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.TensorProduct.tmul_pow, one_pow]
  ext i
  rw [Polynomial.coeff_zero]
  by_cases hi : i ≤ p.natDegree
  · exact hc i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hi)

private theorem w243979 {k F k' F' : Type} [Field k] [Field F] [Field k']
    [Field F'] [Algebra k F] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    (htop : IntermediateField.adjoin k' (Set.range (algebraMap F F')) = ⊤) {x : F}
    (hx : FiniteDimensional (IntermediateField.adjoin k {x}) F) :
    FiniteDimensional (IntermediateField.adjoin k' {algebraMap F F' x}) F' := by
  set E := IntermediateField.adjoin k {x}
  set K := IntermediateField.adjoin k' {algebraMap F F' x}
  have hE : ∀ e : F, e ∈ E → algebraMap F F' e ∈ K := by
    intro e he
    have h1 : algebraMap F F' e ∈ E.map (IsScalarTower.toAlgHom k F F') := ⟨e, he, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h1
    have h2 : IntermediateField.adjoin k {IsScalarTower.toAlgHom k F F' x} ≤
        K.restrictScalars k := by
      rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_restrictScalars]
      exact IntermediateField.mem_adjoin_simple_self k' _
    exact h2 h1
  let φ : E →+* K := RingHom.codRestrict ((algebraMap F F').comp (algebraMap E F)) K
    fun e => hE e e.2
  let b := Module.finBasis E F
  set S : Set F' := Set.range fun i => algebraMap F F' (b i)
  have hint : ∀ s ∈ S, IsIntegral K s := by
    rintro _ ⟨i, rfl⟩
    exact IsIntegral.map_of_comp_eq φ (algebraMap F F') (RingHom.ext fun _ => rfl)
      (IsIntegral.of_finite E (b i))
  have hfin : FiniteDimensional K (IntermediateField.adjoin K S) :=
    IntermediateField.finiteDimensional_adjoin hint
  have w578022 : IntermediateField.adjoin K S = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : IntermediateField.adjoin k' (Set.range (algebraMap F F')) ≤
        (IntermediateField.adjoin K S).restrictScalars k' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨f, rfl⟩
      rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, ← b.sum_repr f, map_sum]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def, map_mul]
      exact mul_mem (IntermediateField.algebraMap_mem _ (φ (b.repr f i)))
        (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    have hz : z ∈ IntermediateField.adjoin k' (Set.range (algebraMap F F')) := by
      rw [htop]; exact IntermediateField.mem_top
    exact hle hz
  rw [w578022] at hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem w150555 : w793599 := by
  intro _ k F _ _ _ hF k' _ _ _
  obtain ⟨x, hxt, hxf⟩ := hF.w059386
  have := hF.w026728
  have := hF.w734117
  have : IsDomain (k' ⊗[k] F) := w650454 k k' F
  let w362915 : Algebra F (FractionRing (k' ⊗[k] F)) :=
    ((algebraMap (k' ⊗[k] F) (FractionRing (k' ⊗[k] F))).comp
      Algebra.TensorProduct.includeRight.toRingHom).toAlgebra
  have hF' : ∀ f : F, algebraMap F (FractionRing (k' ⊗[k] F)) f =
      algebraMap (k' ⊗[k] F) (FractionRing (k' ⊗[k] F)) (1 ⊗ₜ f) := fun _ => rfl
  have hk' : ∀ c : k', algebraMap k' (FractionRing (k' ⊗[k] F)) c =
      algebraMap (k' ⊗[k] F) (FractionRing (k' ⊗[k] F)) (c ⊗ₜ 1) := fun c => by
    rw [IsScalarTower.algebraMap_apply k' (k' ⊗[k] F), Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  have w719260 : IsScalarTower k F (FractionRing (k' ⊗[k] F)) := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    rw [hF', IsScalarTower.algebraMap_apply k (k' ⊗[k] F), Algebra.TensorProduct.algebraMap_apply]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one c, Algebra.algebraMap_eq_smul_one c]
    exact TensorProduct.smul_tmul c 1 1
  have hmul : ∀ c : k', ∀ f : F, algebraMap (k' ⊗[k] F) (FractionRing (k' ⊗[k] F)) (c ⊗ₜ f) =
      algebraMap k' (FractionRing (k' ⊗[k] F)) c * algebraMap F (FractionRing (k' ⊗[k] F)) f := by
    intro c f
    rw [hk', hF', ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have htop : IntermediateField.adjoin k'
      (Set.range (algebraMap F (FractionRing (k' ⊗[k] F)))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hA : ∀ a : k' ⊗[k] F, algebraMap (k' ⊗[k] F) (FractionRing (k' ⊗[k] F)) a ∈
        IntermediateField.adjoin k' (Set.range (algebraMap F (FractionRing (k' ⊗[k] F)))) := by
      intro a
      induction a using TensorProduct.inductionOn with
      | tmul c f =>
        rw [hmul]
        exact mul_mem (IntermediateField.algebraMap_mem _ c)
          (IntermediateField.subset_adjoin _ _ ⟨f, rfl⟩)
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := k' ⊗[k] F) z
    exact div_mem (hA a) (hA b)
  have w728137 : ∀ a : k' ⊗[k] F, Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom k k' (FractionRing (k' ⊗[k] F)))
      (IsScalarTower.toAlgHom k F (FractionRing (k' ⊗[k] F))) a =
      algebraMap (k' ⊗[k] F) (FractionRing (k' ⊗[k] F)) a := by
    intro a
    induction a using TensorProduct.inductionOn with
    | tmul c f => rw [Algebra.TensorProduct.productMap_apply_tmul, hmul]; rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  refine ⟨FractionRing (k' ⊗[k] F), inferInstance, inferInstance, inferInstance, w362915,
    inferInstance, w719260, ⟨inferInstance, charZero_of_injective_algebraMap
      (algebraMap k k').injective, ⟨algebraMap F _ x, ?_, w243979 htop hxf⟩⟩,
    htop, ?_⟩
  · rw [hF']
    exact (transcendental_algebraMap_iff (IsFractionRing.injective _ _)).2
      (w988031 hxt)
  · intro a b hab
    rw [w728137, w728137] at hab
    exact IsFractionRing.injective _ _ hab

end w439130.w902588
