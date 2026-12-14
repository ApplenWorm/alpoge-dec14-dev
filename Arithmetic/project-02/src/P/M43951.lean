import P.M58238
import P.M70414

noncomputable section
namespace w439130.w285463.v296206.w261114
open MvPolynomial TensorProduct Height Module
variable {F K : Type} [Field F] [Field K] [Algebra F K] {z : Fin 2 → K} {G : MvPolynomial (Fin 2) F} {n : ℕ}

theorem v933488 (w403806 : Irreducible G) (h : aeval z G = 0) (t : Transcendental F (z 0)) :
    RingHom.ker (aeval z : _ →ₐ[F] K) = Ideal.span {G} := by
  by_contra ne
  have p := RingHom.ker_isPrime (aeval z : _ →ₐ[F] K)
  obtain ⟨M, m, le⟩ := Ideal.exists_le_maximal _ p.ne_top
  have q := (Ideal.span_singleton_prime w403806.ne_zero).2 w403806.prime
  have lt : RingHom.ker (aeval z : _ →ₐ[F] K) < M := le.lt_of_ne fun e => by
    subst e
    let := Ideal.Quotient.field (RingHom.ker (aeval z : _ →ₐ[F] K))
    have := finite_of_finite_type_of_isJacobsonRing F (_ ⧸ RingHom.ker (aeval z : _ →ₐ[F] K))
    exact t (by simpa using (IsAlgebraic.of_finite F (Ideal.Quotient.mk _ (MvPolynomial.X 0))).algHom (Ideal.kerLiftAlg (aeval z : _ →ₐ[F] K)))
  have := Order.LTSeries.length_le_krullDim (LTSeries.mk 3 ![(⟨⊥, inferInstance⟩ : PrimeSpectrum _), ⟨_, q⟩, ⟨_, p⟩,
    ⟨M, m.isPrime⟩] (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i
      exacts [(bot_lt_iff_ne_bot (a := Ideal.span {G})).2 (Ideal.span_singleton_eq_bot.not.2 w403806.ne_zero),
        ((Ideal.span_singleton_le_iff_mem _).2 h).lt_of_ne' ne, lt]))
  rw [← ringKrullDim, ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field] at this
  norm_num at this

theorem w278106 (Ω : Type) [Field Ω] [Algebra F Ω] [IsDomain (Ω ⊗[F] K)] (w403806 : Irreducible G)
    (h : aeval z G = 0) (t : Transcendental F (z 0)) : Irreducible (G.map (algebraMap F Ω)) := by
  let f : _ →ₐ[F] K := aeval z
  have : IsDomain (Ω ⊗[F] f.range) := Function.Injective.isDomain (Algebra.TensorProduct.map (AlgHom.id F Ω) f.range.val)
    (Module.Flat.lTensor_preserves_injective_linearMap (M := Ω) f.range.val.toLinearMap Subtype.val_injective)
  have p := RingHom.ker_isPrime (Algebra.TensorProduct.map (AlgHom.id F Ω) f.rangeRestrict)
  rw [Algebra.TensorProduct.lTensor_ker _ f.rangeRestrict_surjective, AlgHom.ker_rangeRestrict, v933488 w403806 h t,
    Ideal.map_span, Set.image_singleton] at p
  change (Ideal.span {1 ⊗ₜ G}).IsPrime at p
  have := Ideal.map_isPrime_of_equiv (algebraTensorAlgEquiv F Ω).toRingEquiv (I := Ideal.span {1 ⊗ₜ G})
  rw [Ideal.map_span, Set.image_singleton] at this
  have e : algebraTensorAlgEquiv F Ω (1 ⊗ₜ G) = G.map (algebraMap F Ω) := by simp
  exact ((Ideal.span_singleton_prime ((map_injective _ (algebraMap F Ω).injective).ne_iff' (map_zero _) |>.2
    w403806.ne_zero)).1 (e ▸ this)).irreducible

theorem w497710 {E L : Type} [Field E] [Field L] [Algebra E L] [Algebra F E] [Algebra.IsAlgebraic F E] {i : K →+* L}
    (c : ∀ a, i (algebraMap F K a) = algebraMap E L (algebraMap F E a)) (top : IntermediateField.adjoin E (Set.range i) = ⊤)
    (h : w486150 n z G) (t : Transcendental F (z 0)) : w486150 n (i ∘ z) (G.map (algebraMap F E)) ∧ Transcendental E (i (z 0)) := by
  let := ((algebraMap E L).comp (algebraMap F E)).toAlgebra
  have := IsScalarTower.of_algebraMap_eq' (R := F) (S := E) (A := L) rfl
  let j : K →ₐ[F] L := ⟨i, c⟩
  refine ⟨⟨eq_top_iff.2 (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_)), (map_injective _
    (algebraMap F E).injective).ne_iff' (map_zero _) |>.2 h.2.1, ?_, ?_⟩, fun a => t ((isAlgebraic_algHom_iff j i.injective).1
      (a.restrictScalars F))⟩
  · rintro _ ⟨f, rfl⟩
    exact (IntermediateField.adjoin_le_iff (T := ((IntermediateField.adjoin E (Set.range (i ∘ z))).restrictScalars F).comap j)).2
      (Set.range_subset_iff.2 fun k => IntermediateField.subset_adjoin E _ ⟨k, rfl⟩) (h.1.ge IntermediateField.mem_top)
  · rw [aeval_map_algebraMap]
    exact (comp_aeval_apply z j G).symm.trans (by rw [h.2.2.1, map_zero])
  · rw [totalDegree, support_map_of_injective _ (algebraMap F E).injective]
    exact h.2.2.2

variable [NumberField F]

theorem swap (h : w486150 n z G) (w403806 : Irreducible G) (t : ∃ j, Transcendental F (z j)) : ∃ (z' : Fin 2 → K) 
    (G' : MvPolynomial (Fin 2) F),
    w486150 n z' G' ∧ Irreducible G' ∧ Transcendental F (z' 0) ∧ w338772 G' = w338772 G := by
  classical
  obtain ⟨j, t⟩ := t
  let e := Equiv.swap 0 j
  refine ⟨z ∘ e, rename e G, ⟨by rw [e.surjective.range_comp, h.1], (rename_injective _ e.injective).ne_iff' (map_zero _) |>.2
    h.2.1, ?_, (totalDegree_rename_le _ _).trans h.2.2.2⟩, w403806.map (renameEquiv F e), by simpa [e] using t, ?_⟩
  · rw [aeval_rename, ← h.2.2.1]
    congr 2
    ext k
    simp [e]
  · rw [w338772, support_rename_of_injective e.injective,
      Finset.sum_image (Finsupp.mapDomain_injective e.injective).injOn]
    exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ e.injective]

section
variable (ext : w705092.v746865.w958632) (E : Type) [Field E] [NumberField E] [Algebra F E]
include ext

theorem w447728 (a : F) : logHeight₁ (algebraMap F E a) = finrank F E * logHeight₁ a := by
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← ext]
  congr 1
  ext i
  fin_cases i <;> simp

theorem w744189 : w338772 (G.map (algebraMap F E)) = finrank F E * w338772 G := by
  simp only [w338772, support_map_of_injective _ (algebraMap F E).injective, coeff_map, w447728 ext, Finset.mul_sum]
end

omit [NumberField F] in
theorem v080867 (W : w683356 F K) : ∃ ρ : W.1 →+* F, IsLocalHom ρ ∧ (∀ a, ρ ⟨_, W.2.1 a⟩ = a) ∧
    ∀ f, W.1.valuation (f.1 - algebraMap F K (ρ f)) < 1 := by
  let c : F →+* W.1 := (algebraMap F K).codRestrict _ W.2.1
  have k (f : W.1) (a) : IsLocalRing.residue _ (c a) = IsLocalRing.residue _ f ↔
      W.1.valuation (f.1 - algebraMap F K a) < 1 := by
    rw [eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, W.1.valuation_lt_one_iff]
    rfl
  let e := RingEquiv.ofBijective ((IsLocalRing.residue _).comp c) ⟨RingHom.injective _, fun r => by
    obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective r
    exact (W.2.2 f f.2).imp fun a h => (k f a).2 h⟩
  exact ⟨e.symm.toRingHom.comp (IsLocalRing.residue _), inferInstance, e.symm_apply_apply,
    fun f => (k f _).1 (e.apply_symm_apply _)⟩

theorem v798554 (root : v861911.w644346) (h : w486150 n z G) (W : w683356 F K) {ρ : W.1 →+* F} [IsLocalHom ρ]
    (c : ∀ a, ρ ⟨_, W.2.1 a⟩ = a) (a : z 0 ∈ W.1) (b : z 1 ∉ W.1) :
    logHeight₁ (ρ ⟨_, a⟩) ≤ 2 * w338772 G + finrank ℚ F * n := by
  classical
  obtain ⟨d₀, m₀, top⟩ := G.support.exists_max_image (· 1) (support_nonempty.2 h.2.1)
  let T := G.support.filter (· 1 = d₀ 1)
  have inj : Set.InjOn (· 0) (T : Set (Fin 2 →₀ ℕ)) := fun d p d' q e => Finsupp.ext (Fin.forall_fin_two.2
    ⟨e, (Finset.mem_filter.1 p).2.trans (Finset.mem_filter.1 q).2.symm⟩)
  let p : Polynomial F := ∑ d ∈ T, .monomial (d 0) (G.coeff d)
  have co (d) (m : d ∈ T) : p.coeff (d 0) = G.coeff d := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem d m fun d' m' ne =>
      Polynomial.coeff_monomial_of_ne _ fun e => ne (inj m m' e).symm, Polynomial.coeff_monomial_same]
  have z0 : z 1 ≠ 0 := fun e => b (e ▸ zero_mem _)
  let t : W.1 := ⟨_, (W.1.mem_or_inv_mem _).resolve_left b⟩
  have t0 : ρ t = 0 := by_contra fun e => by
    obtain ⟨s, hs⟩ := (IsLocalHom.map_nonunit t (.mk0 _ e)).exists_right_inv
    exact b ((eq_of_inv_mul_eq_one (congrArg Subtype.val hs)).symm ▸ s.2)
  have e : ∑ d ∈ G.support, (⟨_, W.2.1 (G.coeff d)⟩ * ⟨_, a⟩ ^ d 0 * t ^ (d₀ 1 - d 1) : W.1) = 0 := Subtype.ext (by
    have := congrArg (· * (z 1)⁻¹ ^ d₀ 1) h.2.2.1
    simp only [aeval_def, eval₂_eq', Fin.prod_univ_two, Finset.sum_mul, zero_mul] at this
    push_cast
    refine .trans (Finset.sum_congr rfl fun d m => ?_) this
    rw [pow_sub₀ _ (inv_ne_zero z0) (top d m), inv_pow _ (d 1), inv_inv]
    ring)
  refine (root F p _ (fun z => mem_support_iff.1 m₀ (by rw [← co d₀ (Finset.mem_filter.2 ⟨m₀, rfl⟩), z]; rfl)) ?_).trans
    (add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two) (mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)))
  · have := congrArg ρ e
    simp only [map_sum, map_mul, map_pow, c, t0, map_zero] at this
    rw [Polynomial.IsRoot, Polynomial.eval_finsetSum, Finset.sum_filter]
    refine .trans (Finset.sum_congr rfl fun d m => ?_) this
    split_ifs with q
    · simp [q]
    · rw [zero_pow (Nat.sub_ne_zero_of_lt ((top d m).lt_of_ne q)), mul_zero]
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (t := T.image (· 0)) (fun i m => by_contra fun q =>
      Polynomial.mem_support_iff.1 m ?_) fun _ _ _ => zero_le_logHeight₁ _).trans ?_
    · rw [Polynomial.finsetSum_coeff]
      exact Finset.sum_eq_zero fun d m' => Polynomial.coeff_monomial_of_ne _ fun e => q (Finset.mem_image.2 ⟨d, m', e.symm⟩)
    · rw [Finset.sum_image inj, Finset.sum_congr rfl fun d m => congrArg _ (co d m)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => zero_le_logHeight₁ _
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun d m => (Polynomial.natDegree_monomial_le _).trans
      (((monomial_le_degreeOf 0 (Finset.mem_filter.1 m).1).trans (degreeOf_le_totalDegree _ _)).trans h.2.2.2)

end w439130.w285463.v296206.w261114
