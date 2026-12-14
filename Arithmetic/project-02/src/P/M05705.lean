import P.M83199

namespace w439130.w705092.w151119

open MvPolynomial IsLocalRing

private lemma w465852 {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {P : MvPolynomial σ R} {n : ℕ} (h : P.IsHomogeneous n) (c : A) (x : σ → A) :
    aeval (c • x) P = c ^ n * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i ∈ d.support, d i = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    w795580]
  ring

private lemma w319597 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : w042895 A) : v080867 Δ (map f G) = f (v080867 Δ G) := by
  simp only [v080867, coeff_map]
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private lemma w523712 {k L ι : Type} [Field k] [Field L] [Algebra k L] [Finite ι]
    (v : ι → L) (Q : MvPolynomial ι k) (hQ : aeval v Q ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : Module.Finite k K)
      (f : MvPolynomial ι k →ₐ[k] K), (∀ P, aeval v P = 0 → f P = 0) ∧ f Q ≠ 0 := by
  let w : Option ι → L := fun o => o.elim (aeval v Q)⁻¹ v
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal
    (RingHom.ker (aeval w : MvPolynomial (Option ι) k →ₐ[k] L))
    (by rw [Ne, Ideal.eq_top_iff_one, RingHom.mem_ker]; simp)
  let _ := Ideal.Quotient.field M
  have : Algebra.FiniteType k (MvPolynomial (Option ι) k ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k M)
      (Ideal.Quotient.mkₐ_surjective k M)
  have w441061 : ∀ P, aeval w P = 0 → Ideal.Quotient.mkₐ k M P = 0 := fun P hP =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (RingHom.mem_ker.mpr hP))
  have hw : ∀ P : MvPolynomial ι k, aeval w (rename (Option.some : ι → Option ι) P) = aeval v P := fun P => by
    rw [aeval_rename]; congr 1
  refine ⟨_, inferInstance, inferInstance, finite_of_finite_type_of_isJacobsonRing k _,
    (Ideal.Quotient.mkₐ k M).comp (rename (R := k) (Option.some : ι → Option ι)), fun P hP => w441061 _ ((hw P).trans hP), fun h0 => ?_⟩
  have h1 := w441061 (X none * rename (Option.some : ι → Option ι) Q - 1) (by simp [hw, w, hQ])
  have w918091 : Ideal.Quotient.mkₐ k M (rename (Option.some : ι → Option ι) Q) = 0 := h0
  rw [map_sub, map_mul, w918091, mul_zero, zero_sub, neg_eq_zero] at h1
  exact one_ne_zero h1

private lemma v768555 {O : Type} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)]
    (K : Type) [Field K] [Algebra (ResidueField O) K] [Module.Finite (ResidueField O) K] :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra O R) (ψ : R →+* K), Function.Surjective ψ ∧
      ψ.comp (algebraMap O R) = (algebraMap (ResidueField O) K).comp (residue O) ∧
      RingHom.ker ψ ≤ (maximalIdeal O).map (algebraMap O R) ∧
      ∀ a : O, algebraMap O R a ∈ (maximalIdeal O ^ 2).map (algebraMap O R) →
        a ∈ maximalIdeal O ^ 2 := by
  have : Finite K := Module.finite_of_finite (ResidueField O)
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element_of_finite_top (ResidueField O) K
  have hint : IsIntegral (ResidueField O) θ := .of_finite _ θ
  obtain ⟨h, w428092, w795580, w295639⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective residue_surjective _) (minpoly.monic hint)
  let ψ : AdjoinRoot h →+* K := AdjoinRoot.lift ((algebraMap _ K).comp (residue O)) θ (by
    rw [← Polynomial.eval₂_map, w428092, ← Polynomial.aeval_def]; exact minpoly.aeval _ θ)
  have hψ : ∀ q, ψ (AdjoinRoot.mk h q) = Polynomial.aeval θ (q.map (residue O)) := fun q => by
    rw [AdjoinRoot.lift_mk, Polynomial.aeval_def, Polynomial.eval₂_map]
  refine ⟨AdjoinRoot h, inferInstance, inferInstance, ψ, fun z => ?_, ?_, fun r hr => ?_, ?_⟩
  · have hz : z ∈ Algebra.adjoin (ResidueField O) {θ} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hθ]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨p, rfl⟩ := hz
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective _ residue_surjective p
    exact ⟨AdjoinRoot.mk h q, hψ q⟩
  · ext a; simp [ψ, AdjoinRoot.algebraMap_eq]
  · obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective r
    have hq : AdjoinRoot.mk h q = AdjoinRoot.mk h (q %ₘ h) := by
      conv_lhs => rw [← Polynomial.modByMonic_add_div q h]
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    rw [RingHom.mem_ker, hq, hψ] at hr
    have w579418 : (q %ₘ h).map (residue O) = 0 := by
      by_contra w713276
      have h1 := minpoly.degree_le_of_ne_zero (ResidueField O) θ w713276 hr
      have h2 := (Polynomial.degree_map_le (f := residue O) (p := q %ₘ h)).trans_lt
        (Polynomial.degree_modByMonic_lt q w295639)
      rw [Polynomial.degree_eq_natDegree w295639.ne_zero, w795580,
        ← Polynomial.degree_eq_natDegree (minpoly.ne_zero hint)] at h2
      exact absurd (h1.trans_lt h2) (lt_irrefl _)
    rw [hq, ← AdjoinRoot.aeval_eq, Polynomial.aeval_eq_sum_range]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [Algebra.smul_def]
    refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    rw [← residue_eq_zero_iff, ← Polynomial.coeff_map, w579418, Polynomial.coeff_zero]
  · intro a ha
    let pb := AdjoinRoot.powerBasis' w295639
    have hpos : 0 < pb.dim := by
      rw [AdjoinRoot.powerBasis'_dim, w795580]; exact minpoly.natDegree_pos hint
    let π : AdjoinRoot h →ₗ[O] O := (Finsupp.lapply ⟨0, hpos⟩).comp pb.basis.repr.toLinearMap
    have hπ : π (algebraMap O (AdjoinRoot h) a) = a := by
      have h1 : (1 : AdjoinRoot h) = pb.basis ⟨0, hpos⟩ := by simp [PowerBasis.coe_basis]
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1]
      simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.lapply_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    have hle : (maximalIdeal O ^ 2) • (⊤ : Submodule O (AdjoinRoot h)) ≤
        Submodule.comap π (maximalIdeal O ^ 2) :=
      Submodule.smul_le.mpr fun r hr n _ => by
        rw [Submodule.mem_comap, map_smul, smul_eq_mul]; exact Ideal.mul_mem_right _ _ hr
    have ha' : algebraMap O (AdjoinRoot h) a ∈ (maximalIdeal O ^ 2) • (⊤ : Submodule O _) := by
      rw [Ideal.smul_top_eq_map]; exact ha
    have := hle ha'
    rwa [Submodule.mem_comap, hπ] at this

theorem w853818 : w454484 := by
  intro w641307 δ Δ hδ hΔ O _ _ _ G hG w107972 L _ _ x y i hxi hyi w860779 w564680 w827915
  by_contra hy
  obtain ⟨w450000, w532320⟩ : ∃ w450000, y w450000 ≠ 0 := by
    by_contra h; push Not at h; exact hy (funext h)
  have w098424 : w450000 ≠ i := fun h => w532320 (h ▸ hyi)
  set G' : w042895 (ResidueField O) := map (residue O) G with hG'
  have w154073 : G'.IsHomogeneous δ := hG.map _
  let v : Fin 3 ⊕ Fin 3 → L := Sum.elim x y
  have w573381 : ∀ P : MvPolynomial (Fin 3) (ResidueField O),
      aeval v (rename (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) P) = aeval x P :=
    fun P => by rw [aeval_rename]; rfl
  obtain ⟨K, _, _, _, f, hf, w606310⟩ := w523712 v
    (X (Sum.inl i) * X (Sum.inr w450000) : MvPolynomial (Fin 3 ⊕ Fin 3) (ResidueField O))
    (by simpa [v] using mul_ne_zero hxi w532320)
  let x' : Fin 3 → K := fun j => f (X (Sum.inl j))
  let y' : Fin 3 → K := fun j => f (X (Sum.inr j))
  have hx' : ∀ P, aeval x' P = f (rename (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) P) := fun P => by
    conv_rhs => rw [aeval_unique f, aeval_rename]
    rfl
  have w801698 : x' i ≠ 0 := fun h => w606310 (by simp [map_mul, x'] at h ⊢; exact Or.inl h)
  have w350741 : y' w450000 ≠ 0 := fun h => w606310 (by simp [map_mul, y'] at h ⊢; exact Or.inr h)
  have w134380 : y' i = 0 := hf _ (by simpa [v] using hyi)
  have w417284 : aeval x' G' = 0 := by rw [hx']; exact hf _ (by rw [w573381]; exact w860779)
  have w688451 : ∀ j, aeval x' (pderiv j G') = 0 := fun j => by
    rw [hx']; exact hf _ (by rw [w573381]; exact congrFun w564680 j)
  have w626430 : ∀ j ≠ i, ∑ k, aeval x' (pderiv k (pderiv j G')) * y' k = 0 := fun j hj => by
    have := hf (∑ k, rename (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) (pderiv k (pderiv j G')) * X (Sum.inr k))
      (by simpa [w573381, v] using w827915 j hj)
    simpa [hx', y'] using this
  set c := (x' i)⁻¹
  set d := (y' w450000)⁻¹
  let x'' := c • x'
  let y'' := d • y'
  have w277208 : x'' i = 1 := by simp [x'', c, w801698]
  have w476577 : y'' i = 0 := by simp [y'', w134380]
  have w453215 : y'' w450000 = 1 := by simp [y'', d, w350741]
  have w119855 : aeval x'' G' = 0 := by simp [x'', w465852 w154073, w417284]
  have w775326 : ∀ j, aeval x'' (pderiv j G') = 0 := fun j => by
    simp [x'', w465852 w154073.pderiv, w688451 j]
  have w050718 : ∀ j ≠ i, ∑ k, aeval x'' (pderiv k (pderiv j G')) * y'' k = 0 := fun j hj => by
    simp only [x'', y'', w465852 w154073.pderiv.pderiv, Pi.smul_apply, smul_eq_mul]
    calc ∑ k, c ^ (δ - 1 - 1) * aeval x' (pderiv k (pderiv j G')) * (d * y' k)
        = c ^ (δ - 1 - 1) * d * ∑ k, aeval x' (pderiv k (pderiv j G')) * y' k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [w626430 j hj, mul_zero]
  obtain ⟨R, _, _, ψ, hsurj, hcomp, w441061, w424751⟩ := v768555 (O := O) K
  have w592256 : ∀ (P : MvPolynomial (Fin 3) O) (z : Fin 3 → R),
      ψ (eval z (map (algebraMap O R) P)) = aeval (ψ ∘ z) (map (residue O) P) := fun P z => by
    rw [eval_map, hom_eval₂, hcomp, aeval_def, eval₂_map]; rfl
  let I := (maximalIdeal O).map (algebraMap O R)
  have hmem : ∀ t, ψ t = 0 → t ∈ I := fun t ht => w441061 (RingHom.mem_ker.mpr ht)
  let w541791 : Fin 3 → R := fun j => if j = i then 1 else Function.surjInv hsurj (x'' j)
  let w595534 : Fin 3 → R := fun j =>
    if j = i then 0 else if j = w450000 then 1 else Function.surjInv hsurj (y'' j)
  have hxt : ψ ∘ w541791 = x'' := funext fun j => by
    by_cases hj : j = i
    · subst hj; simp [w541791, w277208]
    · simp [w541791, hj, Function.surjInv_eq hsurj]
  have w500833 : ∀ k, ψ (w595534 k) = y'' k := fun k => by
    by_cases hk : k = i
    · subst hk; simp [w595534, w476577]
    · by_cases hk' : k = w450000
      · subst hk'; simp [w595534, hk, w453215]
      · simp [w595534, hk, hk', Function.surjInv_eq hsurj]
  set w476069 : w042895 R := map (algebraMap O R) G
  have w149961 : ∀ j, w466165 w476069 w541791 j ∈ I := fun j => by
    apply hmem
    change ψ (eval w541791 (pderiv j (map (algebraMap O R) G))) = 0
    rw [pderiv_map, w592256, hxt, ← pderiv_map]
    exact w775326 j
  have w148196 : eval w541791 w476069 ∈ I := hmem _ (by rw [w592256, hxt]; exact w119855)
  have w484896 : ∀ j ≠ i, ∑ k, eval w541791 (pderiv k (pderiv j w476069)) * w595534 k ∈ I := fun j hj => by
    apply hmem
    simp only [map_sum, map_mul, w500833, w476069, pderiv_map, w592256, hxt]
    simp only [← pderiv_map]
    exact w050718 j hj
  have hsq := (w641307 δ Δ hδ hΔ R w476069 w541791 i I (hG.map _) (by simp [w541791]) w149961).2 w595534 w450000 w148196
    (by simp [w595534]) (by simp [w595534, w098424]) w484896
  rw [w319597] at hsq
  have w227713 : algebraMap O R (v080867 Δ G) ∈ (maximalIdeal O ^ 2).map (algebraMap O R) := by
    rw [Ideal.map_pow]; exact hsq
  exact w107972 (w424751 _ w227713)

end w439130.w705092.w151119
