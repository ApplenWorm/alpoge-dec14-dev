import P.M61655
import P.M24136

set_option autoImplicit false
noncomputable section
namespace GT.w283778
open IntermediateField Set
section
variable {F E M ι J : Type} [Field F] [Field E] [Field M] [Algebra F E] [Algebra E M] [Algebra F M] [IsScalarTower F E M]
open scoped algebraAdjoinAdjoin in
theorem v430934 [Algebra.IsAlgebraic F E] {u : ι → M} (hu : AlgebraicIndependent F u) {b : J → E} (hb : LinearIndependent F b) :
    LinearIndependent (adjoin F (range u)) (algebraMap E M ∘ b) := by
  refine (LinearIndependent.iff_fractionRing (Algebra.adjoin F (range u)) _).1 (linearIndependent_iff'.2 fun s g z i m => ?_)
  choose P hP using fun i => (Algebra.adjoin_range_eq_range_aeval F u).le (g i).2
  replace hP : ∀ i, MvPolynomial.aeval u (P i) = g i := hP
  have h := algebraicIndependent_iff.1 (hu.extendScalars E) (∑ i ∈ s, MvPolynomial.C (b i) * MvPolynomial.map (algebraMap F E) (P i)) (by
    rw [map_sum, ← z]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_map_algebraMap, hP, mul_comm]; rfl)
  refine Subtype.ext ((hP i).symm.trans ?_)
  rw [show P i = 0 from MvPolynomial.ext _ _ fun n => linearIndependent_iff'.1 hb s (fun i => (P i).coeff n) (by
    have := congrArg (·.coeff n) h
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at this
    simp only [Algebra.smul_def, mul_comm] at this ⊢
    exact this) i m, map_zero]
  rfl
variable (F E M)
theorem fin [Algebra.IsAlgebraic F E] [Algebra.EssFiniteType F M] : Module.Finite F E := by
  obtain ⟨ι, u, hu⟩ := exists_isTranscendenceBasis' F M
  have := hu.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp F (adjoin F (range u)) M
  have : Module.Finite (adjoin F (range u)) M := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have := (v430934 hu.1 (Module.Basis.ofVectorSpace F E).linearIndependent).finite
  exact .of_basis (Module.Basis.ofVectorSpace F E)
theorem w129178 [Algebra.EssFiniteType F M] (h : Algebra.trdeg F E < Cardinal.aleph0) : Algebra.EssFiniteType F E := by
  obtain ⟨ι, t, ht⟩ := exists_isTranscendenceBasis' F E
  have := Cardinal.lt_aleph0_iff_finite.1 (ht.cardinalMk_eq_trdeg.trans_lt h)
  have := ht.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp F (adjoin F (range t)) M
  have := fin (adjoin F (range t)) E M
  have := essFiniteType_iff.2 (fg_adjoin_of_finite (F := F) (finite_range t))
  exact .comp F (adjoin F (range t)) E
end
variable {k L : Type} [Field k] [Field L] [Algebra k L]
theorem w642101 {K K' : IntermediateField k L} (h : K' ≤ K) (f : K.FG) : K'.FG := by
  have := essFiniteType_iff.2 f
  obtain ⟨S, rfl⟩ := f
  let _ := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower k K' (adjoin k (S : Set L)) := .of_algebraMap_eq fun _ => rfl
  exact essFiniteType_iff.1 (w129178 k K' (adjoin k (S : Set L)) (((trdeg_le_of_injective _ (IntermediateField.inclusion_injective h)).trans
    (w955610.w288298.w289304 _)).trans_lt (Cardinal.finset_card_lt_aleph0 S)))
theorem w670872 (F L : Type) [Field F] [Field L] [Algebra F L] [CharZero F] [IsAlgClosed L] (h : Algebra.IsAlgebraic F L) : IsGalois F L :=
  have : IsAlgClosure F L := ⟨inferInstance, h⟩
  inferInstance
theorem shift {ι : Type} {u : ι → L} (h : AlgebraicIndependent k u) : AlgebraicIndependent k fun i => u i + 1 := by
  have := h.polynomial_aeval_of_transcendental (f := fun _ => Polynomial.X + Polynomial.C 1) fun _ =>
    Polynomial.transcendental _ (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero) (by rw [Polynomial.leadingCoeff_X_add_C]; exact one_mem _)
  simpa only [map_add, Polynomial.aeval_X, map_one] using this
theorem v062926 [CharZero k] [IsAlgClosed L] {x : L} (h : ∀ σ : L ≃ₐ[k] L, σ x = x) : x ∈ (⊥ : IntermediateField k L) := by
  by_cases a : IsAlgebraic k x
  · obtain ⟨ι, u, hu⟩ := exists_isTranscendenceBasis' k L
    have : CharZero (adjoin k (range u)) := charZero_of_injective_algebraMap (algebraMap k _).injective
    have := w670872 _ L hu.isAlgebraic_field
    obtain ⟨y, e⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := adjoin k (range u)) x).2 fun σ => h (σ.restrictScalars k))
    have := isAlgebraic_adjoin_simple a.isIntegral
    by_contra n
    have := v430934 hu.1 ((LinearIndependent.pair_iff' (K := k) (y := AdjoinSimple.gen k x) one_ne_zero).2 fun c q =>
      n (IntermediateField.mem_bot.2 ⟨c, (Algebra.algebraMap_eq_smul_one c).trans (congrArg Subtype.val q)⟩))
    rw [show algebraMap k⟮x⟯ L ∘ ![1, AdjoinSimple.gen k x] = ![1, x] from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)] at this
    exact (LinearIndependent.pair_iff' one_ne_zero).1 this y ((Algebra.algebraMap_eq_smul_one y).symm.trans e)
  · obtain ⟨t, s, ht⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {x}) (algebraicIndependent_unique_type_iff.2 a)
    have i' := shift ht.1
    have le : adjoin k (range ((↑) : t → L)) ≤ adjoin k (range fun i : t => (i : L) + 1) := adjoin_le_iff.2 (range_subset_iff.2 fun i =>
      (add_mem_cancel_right (one_mem (adjoin k (range fun i : t => (i : L) + 1)))).1 (subset_adjoin _ _ ⟨i, rfl⟩))
    obtain ⟨τ, e⟩ := w955610.w970999.w240783 (k := k) (y := ((↑) : t → L)) (y' := fun i => i + 1) (((RingHom.injective_iff_ker_eq_bot _).1
      (algebraicIndependent_iff_injective_aeval.1 ht.1)).trans ((RingHom.injective_iff_ker_eq_bot _).1 (algebraicIndependent_iff_injective_aeval.1 i')).symm) ht.isAlgebraic_field
      ⟨fun y => (ht.isAlgebraic_field.1 y).ringHom_of_comp_eq (IntermediateField.inclusion le) (RingHom.id L) (IntermediateField.inclusion_injective le) rfl⟩
    exact absurd (left_eq_add.1 ((h τ).symm.trans (congrFun e ⟨x, s rfl⟩))) one_ne_zero
theorem v957260 (H : Subgroup (L ≃ₐ[k] L)) {x : L} {μ : ℕ} (h : ((fun σ : L ≃ₐ[k] L => σ x) '' H).encard ≤ μ) :
    IsIntegral (fixedField H) x ∧ (minpoly (fixedField H) x).natDegree ≤ μ := by
  classical
  obtain ⟨O, hO⟩ := (finite_of_encard_le_coe h).exists_finset_coe
  have w097175 := Polynomial.monic_prod_X_sub_C id O
  obtain ⟨q, e, d, m⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap (fixedField H) L) ((Polynomial.lifts_iff_coeff_lifts _).2 fun n =>
    ⟨⟨_, (mem_fixedField_iff H _).2 fun σ s => by
      have : O.image σ = O := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun y p => (hO.le p).elim fun τ r => hO.ge ⟨σ * τ, mul_mem s r.1, congrArg σ r.2⟩)
        (Finset.card_image_of_injective _ σ.injective).ge
      refine (Polynomial.coeff_map (σ : L →+* L) n).symm.trans (congrArg (fun p : Polynomial L => p.coeff n) ?_)
      conv_rhs => rw [← this, Finset.prod_image σ.injective.injOn]
      simp [Polynomial.map_prod]⟩, rfl⟩) w097175
  have z : Polynomial.aeval x q = 0 := by
    rw [← Polynomial.eval_map_algebraMap, e, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (hO.ge ⟨1, one_mem H, rfl⟩) (by simp)
  refine ⟨⟨q, m, z⟩, (Polynomial.natDegree_le_natDegree (minpoly.min _ x m z)).trans ?_⟩
  rw [← hO, encard_coe_eq_coe_finsetCard, Nat.cast_le] at h
  rwa [d, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
theorem w059429 [CharZero k] (H : Subgroup (L ≃ₐ[k] L)) {ι : Type} [Fintype ι] (a : ι → L) {μ : ℕ} (h : ((fun σ : L ≃ₐ[k] L => σ ∘ a) '' H).encard ≤ μ) :
    (fixedField H).relfinrank (fixedField H ⊔ adjoin k (range a)) ∈ Icc 1 μ := by
  have : CharZero (fixedField H) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have dg := fun x (m : x ∈ adjoin (fixedField H) (range a)) => v957260 H (x := x) (μ := μ) (by
    choose! f p q using fun y (m : y ∈ (fun σ : L ≃ₐ[k] L => σ ∘ a) '' H) => m
    refine ((encard_le_encard ?_).trans (encard_image_le (fun y => f y x) _)).trans h
    rintro _ ⟨σ, s, rfl⟩
    refine ⟨_, ⟨σ, s, rfl⟩, ?_⟩
    have p := p _ ⟨σ, s, rfl⟩
    have q := q _ ⟨σ, s, rfl⟩
    beta_reduce at p q ⊢
    generalize f (σ ∘ a) = τ at p q
    induction m using adjoin_induction with
    | mem y m => obtain ⟨i, rfl⟩ := m; exact congrFun q i
    | algebraMap y => exact ((mem_fixedField_iff H _).1 y.2 τ p).trans ((mem_fixedField_iff H _).1 y.2 σ s).symm
    | add _ _ _ _ b c => rw [map_add, map_add, b, c]
    | inv _ _ b => rw [map_inv₀, map_inv₀, b]
    | mul _ _ _ _ b c => rw [map_mul, map_mul, b, c])
  have : FiniteDimensional (fixedField H) (adjoin (fixedField H) (range a)) := finiteDimensional_adjoin fun x m => (dg x (subset_adjoin _ _ m)).1
  rw [relfinrank_eq_finrank_of_le le_sup_left, show extendScalars (le_sup_left : fixedField H ≤ fixedField H ⊔ adjoin k (range a)) = adjoin (fixedField H) (range a) from
    SetLike.ext fun x => by rw [mem_extendScalars, ← restrictScalars_adjoin_eq_sup, mem_restrictScalars]]
  refine ⟨Module.finrank_pos, ?_⟩
  obtain ⟨α, e⟩ := Field.exists_primitive_element (fixedField H) (adjoin (fixedField H) (range a))
  rw [← finrank_top', ← e, adjoin.finrank (.of_finite _ α), IntermediateField.minpoly_eq]
  exact (dg _ α.2).2
end GT.w283778
