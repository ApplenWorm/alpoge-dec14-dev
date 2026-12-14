import P.M83699

noncomputable section
namespace w439130.w906888
open NumberField NumberField.mixedEmbedding Module
open scoped nonZeroDivisors Classical InnerProductSpace ComplexConjugate

variable (F : Type) [Field F] [NumberField F]

def w160939 (N : InfinitePlace F → ℝ) : F →+ euclidean.mixedSpace F :=
  ((euclidean.toMixed F).symm.toLinearEquiv.toAddMonoidHom).comp
    ((AddMonoidHom.mulLeft ((fun w => (N w.1)⁻¹, fun w => ((N w.1)⁻¹ : ℂ)) : mixedSpace F)).comp
      (mixedEmbedding F).toAddMonoidHom)

private theorem w835189 (z : euclidean.mixedSpace F) :
    ‖z‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, (euclidean.toMixed F z).1 w ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖(euclidean.toMixed F z).2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]

private theorem w839129 (N : InfinitePlace F → ℝ) (x : F) :
    euclidean.toMixed F (w160939 F N x) =
      ((fun w => (N w.1)⁻¹, fun w => ((N w.1)⁻¹ : ℂ)) : mixedSpace F) * mixedEmbedding F x := by
  simp [w160939]

private theorem w339012 (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ w : InfinitePlace F, (w.mult : ℝ) * (w.embedding x).re := by
  have h : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ x := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ x) (fun σ => σ x) fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h' : ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ φ : F →+* ℂ, (φ x).re := by
    rw [← Complex.re_sum, ← h, Complex.ratCast_re]
  rw [h', ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (w.embedding x).re), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  rw [← (Finset.mem_filter.mp hφ).2]
  rcases InfinitePlace.embedding_mk_eq φ with h | h <;> simp [h, ComplexEmbedding.conjugate_coe_eq]

theorem w539351 (N : InfinitePlace F → ℝ) (x : F) :
    ‖w160939 F N x‖ ^ 2 = ∑ w : InfinitePlace F, (w x / N w) ^ 2 := by
  rw [w835189, w839129, InfinitePlace.sum_eq_sum_add_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
  · rw [Prod.fst_mul, Pi.mul_apply, mixedEmbedding_apply_isReal,
      ← InfinitePlace.norm_embedding_of_isReal w.2, Real.norm_eq_abs, div_pow, sq_abs]
    ring
  · rw [Prod.snd_mul, Pi.mul_apply, mixedEmbedding_apply_isComplex, norm_mul,
      InfinitePlace.norm_embedding_eq, norm_inv, Complex.norm_real, Real.norm_eq_abs, mul_pow,
          inv_pow, sq_abs]
    ring

theorem w194952 (N : InfinitePlace F → ℝ) (hN : ∀ w, N w ≠ 0) {ι : Type}
    (v : ι → F)
    (w573381 : LinearIndependent ℚ v) : LinearIndependent ℝ fun i => w160939 F N (v i) := by
  set b := integralBasis F
  set c : ι → Free.ChooseBasisIndex ℤ (𝓞 F) → ℚ := fun i => b.equivFun (v i)
  have hc : LinearIndependent ℚ c := w573381.map' b.equivFun.toLinearMap b.equivFun.ker
  have hc' : LinearIndependent ℝ fun i => algebraMap ℚ ℝ ∘ c i :=
    linearIndependent_algebraMap_comp_iff.mpr hc
  set u : mixedSpace F := (fun w => (N w.1)⁻¹, fun w => ((N w.1)⁻¹ : ℂ))
  have hu : IsUnit u := isUnit_iff_exists_inv.mpr
    ⟨(fun w => N w.1, fun w => (N w.1 : ℂ)), Prod.ext (funext fun w => by simp [u, hN])
      (funext fun w => by simp [u, hN])⟩
  let f : (Free.ChooseBasisIndex ℤ (𝓞 F) → ℝ) →ₗ[ℝ] euclidean.mixedSpace F :=
    (euclidean.toMixed F).symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulLeft ℝ u ∘ₗ
      (latticeBasis F).equivFun.symm.toLinearMap
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr <|
    (euclidean.toMixed F).symm.injective.comp
        (hu.mul_right_injective.comp (latticeBasis F).equivFun.symm.injective)
  convert hc'.map' f hf using 1
  ext1 i
  have he : mixedEmbedding F (v i) = ∑ j, ((c i j : ℚ) : ℝ) • mixedEmbedding F (b j) := by
    conv_lhs => rw [← b.sum_equivFun (v i)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_rat_smul, Rat.cast_smul_eq_qsmul]
  simp [f, w160939, he, Basis.equivFun_symm_apply, latticeBasis_apply, u, Finset.mul_sum, b]

theorem w534354 (I : FractionalIdeal (𝓞 F)⁰ F) (hI : I ≠ 0)
    (N : InfinitePlace F → ℝ)
    (hN : ∀ w, 0 < N w) (y : euclidean.mixedSpace F) (hy : y ≠ 0)
    (w637352 : w942821 (Submodule.span ℤ (w160939 F N '' (I : Set F))) y) :
    √(finrank ℚ F : ℝ) * ((∏ w, N w ^ w.mult) /
        (((FractionalIdeal.absNorm I : ℚ) : ℝ) * |(discr F : ℝ)|)) ^
      (finrank ℚ F : ℝ)⁻¹ ≤ ‖y‖ := by
  have w595136 : ∀ w, N w ≠ 0 := fun w => (hN w).ne'
  set d := finrank ℚ F
  set s := w160939 F N
  set b := basisOfFractionalIdeal F (Units.mk0 I hI)
  have w577920 : ∀ i, b i ∈ I := fun i => by
    rw [basisOfFractionalIdeal_apply]; exact (fractionalIdealBasis F _ i).2
  have hmem : ∀ a ∈ I, s a ∈ Submodule.span ℤ (s '' (I : Set F)) := fun a ha =>
    Submodule.subset_span ⟨a, ha, rfl⟩
  choose m hm using fun i => w637352 _ (hmem _ (w577920 i))
  have hnd := traceForm_nondegenerate ℚ F
  set β : F := ∑ i, (m i : ℚ) • (Algebra.traceForm ℚ F).dualBasis hnd b i
  have hβ : ∀ j, Algebra.trace ℚ F (β * b j) = m j := by
    intro j
    rw [← Algebra.traceForm_apply, map_sum, LinearMap.sum_apply]
    simp_rw [map_smul, LinearMap.smul_apply, LinearMap.BilinForm.apply_dualBasis_left]
    rw [Finset.sum_eq_single j (fun x _ hx => by rw [ite_eq_right (Ne.symm hx), smul_zero])
      (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl, smul_eq_mul, mul_one]
  let T : euclidean.mixedSpace F →ₗ[ℝ] ℝ :=
    (∑ w : {w : InfinitePlace F // w.IsReal}, (N w * (w.1.embedding β).re) •
      (LinearMap.proj w ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ
          (euclidean.toMixed F).toLinearEquiv.toLinearMap)) +
    ∑ w : {w : InfinitePlace F // w.IsComplex}, (2 * N w) •
      (Complex.reLm ∘ₗ LinearMap.mulLeft ℝ
          (w.1.embedding β) ∘ₗ LinearMap.proj w ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ
        (euclidean.toMixed F).toLinearEquiv.toLinearMap)
  have hT : ∀ z, T z = ∑ w : {w : InfinitePlace F // w.IsReal},
      N w * (w.1.embedding β).re * (euclidean.toMixed F z).1 w +
      ∑ w : {w : InfinitePlace F // w.IsComplex},
          2 * N w * (w.1.embedding β * (euclidean.toMixed F z).2 w).re := by
    intro z
    simp [T]
  have hTs : ∀ α, T (s α) = (Algebra.trace ℚ F (β * α) : ℝ) := by
    intro α
    rw [hT, w339012, InfinitePlace.sum_eq_sum_add_sum, w839129]
    congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
    · rw [InfinitePlace.mult_isReal, Prod.fst_mul, Pi.mul_apply, mixedEmbedding_apply_isReal,
          map_mul,
        ← InfinitePlace.embedding_of_isReal_apply w.2 α, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im]
      field_simp [w595136 w]
      ring
    · rw [InfinitePlace.mult_isComplex, Prod.snd_mul, Pi.mul_apply, mixedEmbedding_apply_isComplex,
          map_mul]
      dsimp only
      rw [mul_left_comm, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      field_simp [w595136 w]
      push_cast
      ring
  have hli := w194952 F N w595136 b b.linearIndependent
  have := b.index_nonempty
  let w779527 := basisOfLinearIndependentOfCardEqFinrank hli
    (by rw [euclidean.finrank, finrank_eq_card_basis b])
  have hyT : ∀ z, ⟪y, z⟫_ℝ = T z := by
    have h : innerₛₗ ℝ y = T := w779527.ext fun i => by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank, innerₛₗ_apply_apply]
      have h := hTs (b i)
      rw [hβ] at h
      push_cast at h
      exact (hm i).trans h.symm
    intro z
    rw [← h, innerₛₗ_apply_apply]
  have w800312 : β ∈ FractionalIdeal.dual ℤ ℚ I := by
    rw [FractionalIdeal.mem_dual hI]
    intro a ha
    obtain ⟨n, hn⟩ := w637352 _ (hmem a ha)
    rw [hyT, hTs] at hn
    exact ⟨n, by rw [Algebra.traceForm_apply]; exact_mod_cast hn.symm⟩
  have w814361 : β ≠ 0 := by
    rintro h
    apply hy
    have := hyT y
    simp [hT, h] at this
    exact this
  set Q := ∑ w : InfinitePlace F, (w.mult : ℝ) * (N w * w β) ^ 2
  set z : euclidean.mixedSpace F := (euclidean.toMixed F).symm
    (fun w => N w * InfinitePlace.embedding_of_isReal w.2 β, fun w =>
        (N w : ℂ) * conj (w.1.embedding β))
  have w270907 : T z = Q := by
    simp only [Q]
    rw [hT, InfinitePlace.sum_eq_sum_add_sum]
    simp only [z, ContinuousLinearEquiv.apply_symm_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
    · rw [InfinitePlace.mult_isReal, ← InfinitePlace.embedding_of_isReal_apply w.2,
          Complex.ofReal_re,
        ← InfinitePlace.norm_embedding_of_isReal w.2 β, Real.norm_eq_abs, mul_pow, sq_abs]
      push_cast
      ring
    · rw [InfinitePlace.mult_isComplex, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        InfinitePlace.norm_embedding_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
      push_cast
      ring
  have hz : ‖z‖ ^ 2 ≤ Q := by
    simp only [Q]
    rw [w835189, InfinitePlace.sum_eq_sum_add_sum]
    simp only [z, ContinuousLinearEquiv.apply_symm_apply]
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun w _ => ?_))
        (Finset.sum_le_sum fun w _ => ?_)
    · rw [InfinitePlace.mult_isReal, ← InfinitePlace.norm_embedding_of_isReal w.2 β,
          Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs]
      push_cast
      ring
    · rw [InfinitePlace.mult_isComplex, norm_mul, Complex.norm_conj,
          InfinitePlace.norm_embedding_eq,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hN w)]
      push_cast
      nlinarith [sq_nonneg (N w.1 * w.1 β)]
  have w307765 : 0 ≤ Q := by positivity
  have hQ : Q ≤ ‖y‖ ^ 2 := by
    have h1 : Q ≤ ‖y‖ * ‖z‖ := by rw [← w270907, ← hyT]; exact real_inner_le_norm y z
    rcases w307765.eq_or_lt with h | h
    · rw [← h]; positivity
    · have h2 : Q * Q ≤ ‖y‖ ^ 2 * Q := calc
        Q * Q ≤ (‖y‖ * ‖z‖) ^ 2 := by rw [← sq]; exact pow_le_pow_left₀ w307765 h1 2
        _ = ‖y‖ ^ 2 * ‖z‖ ^ 2 := mul_pow _ _ _
        _ ≤ ‖y‖ ^ 2 * Q := by gcongr
      exact le_of_mul_le_mul_right h2 h
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr finrank_pos
  set P := ∏ w : InfinitePlace F, (N w * w β) ^ w.mult
  have w805662 : (d : ℝ) * (P ^ (d : ℝ)⁻¹) ^ 2 ≤ Q := by
    have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun w => (w.mult : ℝ) / d)
      (fun w => (N w * w β) ^ 2) (fun w _ => by positivity)
      (by rw [← Finset.sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]; exact div_self hd.ne')
      (fun w _ => by positivity)
    have hl : ∏ w, ((N w * w β) ^ 2) ^ ((w.mult : ℝ) / d) = (P ^ (d : ℝ)⁻¹) ^ 2 := by
      rw [← Real.finsetProd_rpow _ _ (fun w _ => by have := hN w; positivity), ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun w _ => ?_
      have ha : 0 ≤ N w * w β := by have := hN w; positivity
      rw [← Real.rpow_natCast (N w * w β) 2, ← Real.rpow_natCast (N w * w β) w.mult,
          ← Real.rpow_mul ha,
        ← Real.rpow_mul ha, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul ha]
      congr 1
      push_cast
      ring
    have hr : ∑ w, (w.mult : ℝ) / d * (N w * w β) ^ 2 = Q / d := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [hl, hr, le_div_iff₀ hd] at h
    linarith
  have hnorm : (1 : ℚ) ≤ |Algebra.norm ℚ β| * FractionalIdeal.absNorm I * |(discr F : ℚ)| := by
    set D : FractionalIdeal (𝓞 F)⁰ F := ↑(differentIdeal ℤ (𝓞 F))
    have hD : D = (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ :=
      coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)
    have w110546 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
    have hX : FractionalIdeal.spanSingleton (𝓞 F)⁰ β * I * D ≤ 1 := by
      have h := FractionalIdeal.spanSingleton_le_iff_mem.mpr w800312
      rw [FractionalIdeal.dual_eq_mul_inv] at h
      calc _ ≤ FractionalIdeal.dual ℤ ℚ 1 * I⁻¹ * I * D := mul_le_mul' (mul_le_mul' h le_rfl) le_rfl
        _ = 1 := by
          rw [hD, mul_assoc (FractionalIdeal.dual ℤ ℚ 1), inv_mul_cancel₀ hI, mul_one,
              mul_inv_cancel₀ w110546]
    have hD0 : D ≠ 0 := by
      rw [hD]; exact inv_ne_zero w110546
    have w966046 : FractionalIdeal.spanSingleton (𝓞 F)⁰ β * I * D ≠ 0 :=
      mul_ne_zero (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr w814361) hI) hD0
    obtain ⟨K, hK⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hX
    have hK0 : K ≠ ⊥ := by
      rintro rfl
      exact w966046 (by rw [← hK]; simp)
    have h1 : (1 : ℚ) ≤ Ideal.absNorm K := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hK0)
    rw [← FractionalIdeal.coeIdeal_absNorm (K := F), hK, map_mul, map_mul,
      FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
      absNorm_differentIdeal F (𝓞 F)] at h1
    simpa [Nat.cast_natAbs] using h1
  have hP : P = (∏ w, N w ^ w.mult) * |Algebra.norm ℚ β| := by
    rw [← InfinitePlace.prod_eq_abs_norm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => mul_pow _ _ _
  have hA : 0 < ∏ w, N w ^ w.mult := Finset.prod_pos fun w _ => pow_pos (hN w) _
  have hB : 0 < ((FractionalIdeal.absNorm I : ℚ) : ℝ) * |(discr F : ℝ)| := by
    have : (0 : ℝ) < |((Algebra.norm ℚ β : ℚ) : ℝ)| *
        ((FractionalIdeal.absNorm I : ℚ) : ℝ) * |(discr F : ℝ)| := by
      exact_mod_cast one_pos.trans_le hnorm
    rw [mul_assoc] at this
    exact pos_of_mul_pos_right this (abs_nonneg _)
  have hle : (∏ w, N w ^ w.mult) / (((FractionalIdeal.absNorm I : ℚ) : ℝ) * |(discr F :
      ℝ)|) ≤ P := by
    rw [hP, div_le_iff₀ hB, mul_assoc]
    have : (1 : ℝ) ≤ |((Algebra.norm ℚ β : ℚ) : ℝ)| *
        (((FractionalIdeal.absNorm I : ℚ) : ℝ) * |(discr F : ℝ)|) := by
      rw [← mul_assoc]; exact_mod_cast hnorm
    push_cast at this ⊢
    nlinarith
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun w _ =>
      pow_nonneg (mul_nonneg (hN w).le (apply_nonneg _ _)) _
  have key : √(d : ℝ) * P ^ (d : ℝ)⁻¹ ≤ ‖y‖ := by
    rw [← pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hP0 _))
        (norm_nonneg _)
      two_ne_zero, mul_pow,
      Real.sq_sqrt hd.le]
    linarith
  calc _ ≤ √(d : ℝ) * P ^ (d : ℝ)⁻¹ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg hA.le hB.le) hle (inv_nonneg.mpr hd.le)) (Real.sqrt_nonneg _)
    _ ≤ ‖y‖ := key

end w439130.w906888
