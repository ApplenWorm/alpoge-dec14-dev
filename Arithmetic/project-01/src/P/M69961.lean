import Mathlib

set_option autoImplicit false
set_option linter.deprecated false

noncomputable section

open Filter Topology Metric Complex MeasureTheory Set
open scoped ContDiff Convolution

namespace w675311.w776185.w624112

variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem split (z : Fin n → ℂ) :
    z = ∑ j, ((z j).re • (Pi.single j 1 : Fin n → ℂ) + (z j).im • (Pi.single j I : Fin n → ℂ)) := by
  funext k
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem v987712 (D : (Fin n → ℂ) →L[ℝ] F) (z : Fin n → ℂ) :
    D z = ∑ j, ((z j).re • D (Pi.single j 1) + (z j).im • D (Pi.single j I)) := by
  conv_lhs => rw [split z]
  simp only [map_sum, map_add, map_smul]

theorem w869470 (D : (Fin n → ℂ) →L[ℝ] F) (z : Fin n → ℂ) : D z + I • D (I • z) =
    ∑ j, (2 * starRingEnd ℂ (z j)) • ((1 / 2 : ℂ) • (D (Pi.single j 1) + I • D (Pi.single j I))) := by
  rw [v987712 D z, v987712 D (I • z), Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hz : starRingEnd ℂ (z j) = (z j).re - (z j).im * I := by
    apply Complex.ext <;> simp
  have h1 : ((I • z) j).re = -(z j).im := by simp
  have h2 : ((I • z) j).im = (z j).re := by simp
  rw [hz, h1, h2]
  simp only [← Complex.coe_smul]
  push_cast
  match_scalars
  · ring
  · linear_combination (((z j).im : ℂ)) * I_mul_I

theorem w048632 {ρ : (Fin n → ℂ) → ℝ} (hρ : Differentiable ℝ ρ) (hr : ∀ (u : ℂ) z, ‖u‖ = 1 → ρ (u • z) = ρ z)
    (z : Fin n → ℂ) : fderiv ℝ ρ z (I • z) = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => exp (t * I) • z) (I • z) 0 := by
    have : HasDerivAt (fun t : ℝ => exp (t * I)) I 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const I).cexp
    exact this.smul_const z
  have h2 := (hρ z).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have h3 : (ρ ∘ fun t : ℝ => exp (t * I) • z) = fun _ => ρ z := by
    funext t
    exact hr _ _ (norm_exp_ofReal_mul_I t)
  rw [h3] at h2
  exact h2.unique (hasDerivAt_const _ _)

theorem w030295 {G : (Fin n → ℂ) → F} (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G) :
    ∫ z, fderiv ℝ G z (I • z) = 0 := by
  have hd : Differentiable ℝ G := hG.differentiable (by simp)
  have key : ∀ (l : (Fin n → ℂ) →L[ℝ] ℝ) (v : Fin n → ℂ), l v = 0 →
      Integrable (fun z => l z • fderiv ℝ G z v) ∧ ∫ z, l z • fderiv ℝ G z v = 0 := by
    intro l v w573381
    have h1 : Integrable (fun z => l z • fderiv ℝ G z v) :=
      (l.continuous.smul ((hG.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        ((hc.fderiv_apply ℝ v).smul_left)
    have h2 : Integrable (fun z => l z • G z) :=
      (l.continuous.smul hG.continuous).integrable_of_hasCompactSupport hc.smul_left
    refine ⟨h1, ?_⟩
    rw [integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (f := l) (by simp [w573381]) h1 h2 (by fun_prop) (by fun_prop)]
    simp [w573381]
  have w456038 := fun j : Fin n => key (-(imCLM ∘L ContinuousLinearMap.proj j)) (Pi.single j 1) (by simp)
  have w475049 := fun j : Fin n => key (reCLM ∘L ContinuousLinearMap.proj j) (Pi.single j I) (by simp)
  have e : ∀ z : Fin n → ℂ, fderiv ℝ G z (I • z) =
      ∑ j, ((-(imCLM ∘L ContinuousLinearMap.proj j) : (Fin n → ℂ) →L[ℝ] ℝ) z • fderiv ℝ G z (Pi.single j 1) +
        (reCLM ∘L ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℝ] ℝ) z • fderiv ℝ G z (Pi.single j I)) := by
    intro z
    rw [v987712]
    simp
  simp_rw [e]
  rw [integral_finset_sum]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_add (w456038 j).1 (w475049 j).1, (w456038 j).2, (w475049 j).2, add_zero]
  · exact fun j _ => (w456038 j).1.add (w475049 j).1

theorem w618056 {ρ : (Fin n → ℂ) → ℝ} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ)
    (hr : ∀ (u : ℂ) z, ‖u‖ = 1 → ρ (u • z) = ρ z) {g : (Fin n → ℂ) → F} (hg : ContDiff ℝ 1 g) (y : Fin n → ℂ)
    {s : ℝ} (hs : s ≠ 0) : ∫ z, ρ z • fderiv ℝ g (y - s • z) (I • z) = 0 := by
  have w457600 : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have h := w030295 (G := fun z => ρ z • g (y - s • z)) (by fun_prop) hc.smul_right
  have e : ∀ z, fderiv ℝ (fun z => ρ z • g (y - s • z)) z (I • z) =
      (-s) • (ρ z • fderiv ℝ g (y - s • z) (I • z)) := by
    intro z
    have h1 : HasFDerivAt (fun z : Fin n → ℂ => y - s • z) (-(s • ContinuousLinearMap.id ℝ (Fin n → ℂ))) z :=
      ((hasFDerivAt_id z).const_smul s).const_sub y
    have h2 : HasFDerivAt (fun z => ρ z • g (y - s • z)) _ z :=
      (w457600 z).hasFDerivAt.smul ((hgd _).hasFDerivAt.comp z h1)
    rw [h2.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, w048632 w457600 hr z, zero_smul, add_zero, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.id_apply, map_neg, map_smul]
    module
  simp_rw [e] at h
  rw [integral_smul] at h
  exact (smul_eq_zero.1 h).resolve_left (neg_ne_zero.2 hs)

theorem w355381 : (volume : Measure (Fin n → ℂ)).prod (volume.restrict (Icc (0 : ℝ) 1)) =
    (volume.prod volume).restrict (univ ×ˢ Icc 0 1) := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]

theorem w060453 {W : Type} [NormedAddCommGroup W] {H : (Fin n → ℂ) × ℝ → W} (hH : Continuous H) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) (h0 : ∀ p, p.1 ∉ K → H p = 0) : Integrable H (volume.prod (volume.restrict (Icc 0 1))) := by
  rw [w355381]
  refine IntegrableOn.of_forall_sdiff_eq_zero (s := K ×ˢ Icc 0 1)
    (hH.continuousOn.integrableOn_compact (hK.prod isCompact_Icc)) (MeasurableSet.univ.prod measurableSet_Icc) ?_
  intro p hp
  exact h0 p fun h => hp.2 ⟨h, hp.1.2⟩

theorem w259082 {ρ : (Fin n → ℂ) → ℝ} (hρ : Continuous ρ) (hc : HasCompactSupport ρ) {g : (Fin n → ℂ) → F}
    (hg : Continuous g) (y : Fin n → ℂ) : Integrable fun z => ρ z • g (y - z) :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) hc.smul_right

theorem w244120 (ρ : (Fin n → ℂ) → ℝ) (g : (Fin n → ℂ) → F) (y : Fin n → ℂ) : (ρ ⋆ g) y = ∫ z, ρ z • g (y - z) := rfl

theorem rep [CompleteSpace F] {ρ : (Fin n → ℂ) → ℝ} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ)
    (hr : ∀ (u : ℂ) z, ‖u‖ = 1 → ρ (u • z) = ρ z) (hm : ∫ z, ρ z = 1) {g : (Fin n → ℂ) → F} (hg : ContDiff ℝ 1 g)
    (y : Fin n → ℂ) : g y - (ρ ⋆ g) y = ∫ p : (Fin n → ℂ) × ℝ, ρ p.1 • (fderiv ℝ g (y - p.2 • p.1) p.1 +
      I • fderiv ℝ g (y - p.2 • p.1) (I • p.1)) ∂(volume.prod (volume.restrict (Icc 0 1))) := by
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hD : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have w770969 := hρ.continuous
  have w674330 : Integrable (fun p : (Fin n → ℂ) × ℝ => ρ p.1 • fderiv ℝ g (y - p.2 • p.1) p.1)
      (volume.prod (volume.restrict (Icc 0 1))) :=
    w060453 (by fun_prop) hc fun p hp => by rw [image_eq_zero_of_notMem_tsupport hp, zero_smul]
  have w399631 : Integrable (fun p : (Fin n → ℂ) × ℝ => ρ p.1 • fderiv ℝ g (y - p.2 • p.1) (I • p.1))
      (volume.prod (volume.restrict (Icc 0 1))) :=
    w060453 (by fun_prop) hc fun p hp => by rw [image_eq_zero_of_notMem_tsupport hp, zero_smul]
  have eB : ∫ p : (Fin n → ℂ) × ℝ, ρ p.1 • fderiv ℝ g (y - p.2 • p.1) (I • p.1)
      ∂(volume.prod (volume.restrict (Icc 0 1))) = 0 := by
    rw [integral_prod_symm _ w399631, integral_Icc_eq_integral_Ioc]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => w618056 hρ hc hr hg y hs.1.ne'
  have w932902 : ∀ z : Fin n → ℂ, ∫ s in Icc (0 : ℝ) 1, ρ z • fderiv ℝ g (y - s • z) z = ρ z • g y - ρ z • g (y - z) := by
    intro z
    rw [integral_smul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => -g (y - s • z))]
    · simp only [one_smul, zero_smul, sub_zero]
      module
    · intro s _
      have h1 : HasDerivAt (fun s : ℝ => y - s • z) (-z) s := by
        simpa using ((hasDerivAt_id s).smul_const z).const_sub y
      have h2 := ((hgd (y - s • z)).hasFDerivAt.comp_hasDerivAt s h1).neg
      rw [map_neg, neg_neg] at h2
      exact h2
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have eA : ∫ p : (Fin n → ℂ) × ℝ, ρ p.1 • fderiv ℝ g (y - p.2 • p.1) p.1
      ∂(volume.prod (volume.restrict (Icc 0 1))) = g y - (ρ ⋆ g) y := by
    rw [integral_prod _ w674330]
    simp_rw [w932902]
    rw [integral_sub ((w770969.integrable_of_hasCompactSupport hc).smul_const _) (w259082 w770969 hc hg.continuous y),
      integral_smul_const, hm, one_smul, w244120]
  simp_rw [smul_add, smul_comm (_ : ℝ) I]
  rw [integral_add w674330, integral_smul, eA, eB, smul_zero, add_zero]
  exact w399631.smul I

theorem w127612 [CompleteSpace F] {ρ : (Fin n → ℂ) → ℝ} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ)
    (hr : ∀ (u : ℂ) z, ‖u‖ = 1 → ρ (u • z) = ρ z) (hm : ∫ z, ρ z = 1) {g : (Fin n → ℂ) → F} (hg : ContDiff ℝ 1 g)
    (y : Fin n → ℂ) {h : (Fin n → ℂ) → Fin n → F} (hh : Continuous h)
    (he : ∀ z, ρ z ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, (1 / 2 : ℂ) • (fderiv ℝ g (y - s • z) (Pi.single j 1) +
      I • fderiv ℝ g (y - s • z) (Pi.single j I)) = h (y - s • z) j) :
    ‖g y - (ρ ⋆ g) y‖ ≤ ∫ p : (Fin n → ℂ) × ℝ, (‖ρ p.1‖ * (n * (2 * ‖p.1‖))) * ‖h (y - p.2 • p.1)‖
      ∂(volume.prod (volume.restrict (Icc 0 1))) := by
  have w770969 := hρ.continuous
  rw [rep hρ hc hr hm hg]
  refine norm_integral_le_of_norm_le (w060453 (by fun_prop) hc fun p hp => by
    simp [image_eq_zero_of_notMem_tsupport hp]) ?_
  rw [w355381]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with p hp
  by_cases h0 : ρ p.1 = 0
  · simp [h0]
  rw [norm_smul, mul_assoc, w869470]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  have : ∀ j ∈ (Finset.univ : Finset (Fin n)), ‖(2 * starRingEnd ℂ (p.1 j)) • ((1 / 2 : ℂ) •
      (fderiv ℝ g (y - p.2 • p.1) (Pi.single j 1) + I • fderiv ℝ g (y - p.2 • p.1) (Pi.single j I)))‖ ≤
      2 * ‖p.1‖ * ‖h (y - p.2 • p.1)‖ := by
    intro j _
    rw [he _ h0 _ hp.2, norm_smul, norm_mul, Complex.norm_conj, Complex.norm_ofNat]
    gcongr <;> exact norm_le_pi_norm _ j
  refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
  simp [mul_assoc]

theorem w499261 {W : Type} [NormedAddCommGroup W] {g : (Fin n → ℂ) → W} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable fun z => ‖g z‖ ^ 2 := by
  have h1 : Continuous fun z => ‖g z‖ ^ 2 := by fun_prop
  have h2 : HasCompactSupport fun z => ‖g z‖ ^ 2 :=
    HasCompactSupport.intro hc fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
  exact h1.integrable_of_hasCompactSupport h2

omit [NormedSpace ℂ F] in
theorem v015092 {a : (Fin n → ℂ) → ℝ} (ha : Continuous a) (hc : HasCompactSupport a) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ g : (Fin n → ℂ) → F, Continuous g → HasCompactSupport g → ∫ y, ‖g y‖ ^ 2 ≤ δ →
      ∀ (y : Fin n → ℂ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (c : (Fin n → ℂ) → W),
        (∀ z, ‖c z‖ ≤ a z * ‖g (y - z)‖) → ‖∫ z, c z‖ ≤ η := by
  have ia : Integrable fun z => a z ^ 2 := by simpa using w499261 ha hc
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ z, a z ^ 2 := ⟨_, rfl⟩
  have w671926 : 0 ≤ A := hA ▸ integral_nonneg fun z => sq_nonneg _
  obtain ⟨t, ht⟩ : ∃ t, t = η / (2 * (A + 1)) := ⟨_, rfl⟩
  have w846707 : 0 < t := by rw [ht]; positivity
  have htA : t * (2 * (A + 1)) = η := by rw [ht]; field_simp
  refine ⟨t * (η / 2), by positivity, fun g hg hcg hδ y W _ _ c hcz => ?_⟩
  have w583643 : Integrable fun z => ‖g z‖ ^ 2 := w499261 hg hcg
  have w595825 : Integrable fun z => ‖g (y - z)‖ ^ 2 := w583643.comp_sub_left y
  refine (norm_integral_le_of_norm_le (g := fun z => t * a z ^ 2 + t⁻¹ * ‖g (y - z)‖ ^ 2)
    ((ia.const_mul t).add (w595825.const_mul t⁻¹)) (Eventually.of_forall fun z => (hcz z).trans ?_)).trans ?_
  · obtain ⟨b, hb⟩ : ∃ b, ‖g (y - z)‖ = t * b := ⟨t⁻¹ * ‖g (y - z)‖, by field_simp⟩
    have e : t⁻¹ * (t * b) ^ 2 = t * b ^ 2 := by field_simp
    rw [hb, e]
    nlinarith [mul_nonneg w846707.le (sq_nonneg (a z - b)), mul_nonneg w846707.le (sq_nonneg (a z)),
      mul_nonneg w846707.le (sq_nonneg b)]
  · rw [integral_add (ia.const_mul t) (w595825.const_mul t⁻¹), integral_const_mul, integral_const_mul,
      integral_sub_left_eq_self (fun z => ‖g z‖ ^ 2) volume y, ← hA]
    have : t⁻¹ * ∫ z, ‖g z‖ ^ 2 ≤ η / 2 := by
      rw [inv_mul_le_iff₀ w846707]
      exact hδ
    nlinarith

theorem w243418 {ρ : (Fin n → ℂ) → ℝ} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ) {g : (Fin n → ℂ) → F}
    (hg : Continuous g) : Differentiable ℝ (ρ ⋆ g) := fun y =>
  (hc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ hg.locallyIntegrable y).differentiableAt

theorem w942729 {ρ : (Fin n → ℂ) → ℝ} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ g : (Fin n → ℂ) → F, Continuous g → HasCompactSupport g → ∫ y, ‖g y‖ ^ 2 ≤ δ →
      ∀ y, ‖(ρ ⋆ g) y‖ ≤ η ∧ ‖fderiv ℝ (ρ ⋆ g) y‖ ≤ η := by
  obtain ⟨δ, hδ, H⟩ := v015092 (F := F) (a := fun z => ‖ρ z‖ + ‖fderiv ℝ ρ z‖)
    (hρ.continuous.norm.add (hρ.continuous_fderiv (by simp)).norm) (hc.norm.add (hc.fderiv ℝ).norm) hη
  refine ⟨δ, hδ, fun g hg hcg hi y => ⟨H g hg hcg hi y F (fun z => ρ z • g (y - z)) fun z => ?_, ?_⟩⟩
  · rw [norm_smul]
    gcongr
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [(hc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ hg.locallyIntegrable y).fderiv]
    refine H g hg hcg hi y _ _ fun z => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, norm_smul, mul_right_comm]
    gcongr
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    exact le_add_of_nonneg_left (norm_nonneg _)

theorem w746243 {ρ : (Fin n → ℂ) → ℝ} (hρ : Continuous ρ) (hc : HasCompactSupport ρ) {g g' : (Fin n → ℂ) → F}
    (hg : Continuous g) (hg' : Continuous g') : (ρ ⋆ fun y => g y - g' y) = ρ ⋆ g - ρ ⋆ g' := by
  funext y
  simp only [Pi.sub_apply, w244120, smul_sub]
  exact integral_sub (w259082 hρ hc hg y) (w259082 hρ hc hg' y)

theorem w388148 {ρ : (Fin n → ℂ) → ℝ} (hρ : Continuous ρ) (hc : HasCompactSupport ρ) {g : (Fin n → ℂ) → F}
    (hg : ContDiff ℝ 1 g) (hcg : HasCompactSupport g) (y v w : Fin n → ℂ) :
    (1 / 2 : ℂ) • (fderiv ℝ (ρ ⋆ g) y v + I • fderiv ℝ (ρ ⋆ g) y w) =
      ∫ z, ρ z • ((1 / 2 : ℂ) • (fderiv ℝ g (y - z) v + I • fderiv ℝ g (y - z) w)) := by
  have hD : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have e : ∀ v, fderiv ℝ (ρ ⋆ g) y v = ∫ z, ρ z • fderiv ℝ g (y - z) v := by
    intro v
    rw [(hcg.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hρ.locallyIntegrable hg y).fderiv,
      convolution_precompR_apply _ hρ.locallyIntegrable (hcg.fderiv ℝ) hD]
    rfl
  have i : ∀ v, Integrable fun z => ρ z • fderiv ℝ g (y - z) v := fun v =>
    w259082 hρ hc (g := fun x => fderiv ℝ g x v) (by fun_prop) y
  simp_rw [smul_comm (_ : ℝ) (1 / 2 : ℂ)]
  rw [integral_smul]
  simp_rw [smul_add (_ : ℝ), smul_comm (_ : ℝ) I]
  rw [integral_add (i v), integral_smul, e, e]
  exact (i w).smul I

theorem v054060 {X W : Type} [NormedAddCommGroup W] [CompleteSpace W] (v : ℕ → X → W)
    (h : ∀ η > (0 : ℝ), ∀ᶠ p : ℕ × ℕ in atTop, ∀ y, ‖v p.1 y - v p.2 y‖ ≤ η) : ∃ u, TendstoUniformly v u atTop := by
  have hU : UniformCauchySeqOn v atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨q, hq⟩ := eventually_atTop.1 (h (ε / 2) (half_pos hε))
    refine ⟨max q.1 q.2, fun a ha b hb y _ => ?_⟩
    rw [dist_eq_norm]
    exact (hq (a, b) ⟨(le_max_left _ _).trans ha, (le_max_right _ _).trans hb⟩ y).trans_lt (half_lt_self hε)
  choose u hu using fun y => cauchySeq_tendsto_of_complete (hU.cauchySeq (mem_univ y))
  exact ⟨u, tendstoUniformlyOn_univ.1 (hU.tendstoUniformlyOn_of_tendsto fun y _ => hu y)⟩

theorem v036057 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {y₀ : Fin n → ℂ} (χ : ContDiffBump y₀) {r : ℝ}
    (hr : χ.rOut < r) {φ : (Fin n → ℂ) → W} (hφ : ContDiffOn ℝ ∞ φ (ball y₀ r)) :
    ContDiff ℝ ∞ (fun y => χ y • φ y) ∧ HasCompactSupport (fun y => χ y • φ y) ∧
      ∫ y, ‖χ y • φ y‖ ^ 2 ≤ ∫ y in ball y₀ χ.rOut, ‖φ y‖ ^ 2 := by
  refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, χ.hasCompactSupport.smul_right, ?_⟩
  · by_cases h : y ∈ ball y₀ r
    · exact χ.contDiff.contDiffAt.smul (hφ.contDiffAt (isOpen_ball.mem_nhds h))
    · have : y ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        exact fun h' => h (closedBall_subset_ball hr h')
      refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 this] with x hx
      simp [hx]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball y₀ χ.rOut) fun y hy => by
      rw [χ.zero_of_le_dist (not_lt.1 hy)]; simp]
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _)
      ((((hφ.continuousOn.mono (closedBall_subset_ball hr)).norm.pow 2).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall) (Eventually.of_forall fun y => ?_)
    have : ‖χ y • φ y‖ ≤ ‖φ y‖ := by
      rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    exact pow_le_pow_left₀ (norm_nonneg _) this 2

omit [NormedSpace ℂ F] in
theorem w432880 (x : Fin n → F) : ‖x‖ ^ 2 ≤ ∑ j, ‖x j‖ ^ 2 := by
  have h0 : 0 ≤ ∑ j, ‖x j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have : ‖x‖ ≤ √(∑ j, ‖x j‖ ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j))
  exact (Real.le_sqrt (norm_nonneg _) h0).1 this

omit [NormedSpace ℂ F] in
theorem w762975 {v : ℕ → (Fin n → ℂ) → F} {u : (Fin n → ℂ) → F} (h : TendstoUniformly v u atTop) (y₀ : Fin n → ℂ) (R : ℝ) :
    Tendsto (fun k => ∫ y in ball y₀ R, ‖v k y - u y‖ ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hV : 0 ≤ volume.real (ball y₀ R) := measureReal_nonneg
  have hC : 0 < ε / (volume.real (ball y₀ R) + 1) := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.1 h _ (Real.sqrt_pos.2 hC)] with k hk
  rw [dist_zero_right]
  refine (norm_setIntegral_le_of_norm_le_const (C := ε / (volume.real (ball y₀ R) + 1)) measure_ball_lt_top
    fun y _ => ?_).trans_lt ?_
  · rw [Real.norm_of_nonneg (sq_nonneg _), ← dist_eq_norm, dist_comm]
    exact (Real.le_sqrt dist_nonneg hC.le).1 (hk y).le
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith

theorem v563462 {κ : (Fin n → ℂ) → ℝ} (hκ : ContDiff ℝ ∞ κ) (h0 : ∀ z ∉ closedBall (0 : Fin n → ℂ) 1, κ z = 0)
    (hr : ∀ (u : ℂ) z, ‖u‖ = 1 → κ (u • z) = κ z) (hm : ∫ z, κ z = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : (Fin n → ℂ) → ℝ, ContDiff ℝ 1 ρ ∧ (∀ z, ρ z ≠ 0 → ‖z‖ ≤ ε) ∧ (∀ (u : ℂ) z, ‖u‖ = 1 → ρ (u • z) = ρ z) ∧
      ∫ z, ρ z = 1 := by
  have h1 : ContDiff ℝ 1 κ := hκ.of_le (by simp)
  refine ⟨fun z => (ε ^ Module.finrank ℝ (Fin n → ℂ))⁻¹ * κ (ε⁻¹ • z), by fun_prop, fun z hz => ?_, fun u z hu => ?_, ?_⟩
  · have : ε⁻¹ • z ∈ closedBall (0 : Fin n → ℂ) 1 := by
      by_contra h
      exact hz (by simp only [h0 _ h, mul_zero])
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_le_iff₀ hε, mul_one] at this
    exact this
  · simp only [smul_comm ε⁻¹ u, hr u _ hu]
  · rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg _ _ hε.le, hm, smul_eq_mul, mul_one,
      inv_mul_cancel₀ (by positivity)]

theorem v537254 [CompleteSpace F] {y₀ : Fin n → ℂ} {R : ℝ} (hR : 0 < R) {ρ : (Fin n → ℂ) → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (h0 : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ R / 4) (hr : ∀ (u : ℂ) z, ‖u‖ = 1 → ρ (u • z) = ρ z) (hm : ∫ z, ρ z = 1)
    (P : Fin n → ((Fin n → ℂ) → F) → (Fin n → ℂ) → F)
    (hP : ∀ j f y, P j f y = (1 / 2 : ℂ) • (fderiv ℝ f y (Pi.single j 1) + I • fderiv ℝ f y (Pi.single j I)))
    (hY : ∀ (h : (Fin n → ℂ) → Fin n → F) (m : (Fin n → ℂ) × ℝ → ℝ) (u : (Fin n → ℂ) → F), ContDiff ℝ ∞ h →
      HasCompactSupport h → Integrable m (volume.prod (volume.restrict (Icc 0 1))) → (∀ p, 0 ≤ m p) → Continuous u →
      (∀ y, ‖u y‖ ≤ ∫ p, m p * ‖h (y - p.2 • p.1)‖ ∂(volume.prod (volume.restrict (Icc 0 1)))) →
      √(∫ y, ‖u y‖ ^ 2) ≤ (∫ p, m p ∂(volume.prod (volume.restrict (Icc 0 1)))) * √(∫ y, ‖h y‖ ^ 2))
    {f : ℕ → (Fin n → ℂ) → F} (hf : ∀ k, ContDiffOn ℝ ∞ (f k) (ball y₀ (3 * R)))
    (hC : ∀ ε > (0 : ℝ), ∀ᶠ p : ℕ × ℕ in atTop, ∫ y in ball y₀ (2 * R), ‖f p.1 y - f p.2 y‖ ^ 2 ≤ ε)
    (hB : ∀ j, Tendsto (fun k => ∫ y in ball y₀ (2 * R), ‖P j (f k) y‖ ^ 2) atTop (𝓝 0)) :
    ∃ u : (Fin n → ℂ) → F, Differentiable ℝ u ∧ (∀ y ∈ ball y₀ R, ∀ j, P j u y = 0) ∧
      Tendsto (fun k => ∫ y in ball y₀ R, ‖f k y - u y‖ ^ 2) atTop (𝓝 0) := by
  have w770969 := hρ.continuous
  have hc : HasCompactSupport ρ := HasCompactSupport.intro (isCompact_closedBall 0 (R / 4)) fun z hz => by
    by_contra h
    exact hz (mem_closedBall_zero_iff.2 (h0 z h))
  obtain ⟨χ, hi, ho⟩ : ∃ χ : ContDiffBump y₀, χ.rIn = 3 * R / 2 ∧ χ.rOut = 2 * R :=
    ⟨⟨3 * R / 2, 2 * R, by positivity, by linarith⟩, rfl, rfl⟩
  obtain ⟨ψ, hi', ho'⟩ : ∃ ψ : ContDiffBump y₀, ψ.rIn = R ∧ ψ.rOut = 5 * R / 4 :=
    ⟨⟨R, 5 * R / 4, hR, by linarith⟩, rfl, rfl⟩
  have hlt : χ.rOut < 3 * R := by linarith
  have hPf : ∀ k j, ContDiffOn ℝ ∞ (P j (f k)) (ball y₀ (3 * R)) := by
    intro k j
    have hD : ContDiffOn ℝ ∞ (fderiv ℝ (f k)) (ball y₀ (3 * R)) := (hf k).fderiv_of_isOpen isOpen_ball (by simp)
    rw [funext (hP j (f k))]
    exact ((hD.clm_apply contDiffOn_const).add ((hD.clm_apply contDiffOn_const).const_smul I)).const_smul _
  obtain ⟨g, hg⟩ : ∃ g : ℕ → (Fin n → ℂ) → F, ∀ k, g k = fun y => χ y • f k y := ⟨_, fun _ => rfl⟩
  have g1 : ∀ k, ContDiff ℝ 1 (g k) := fun k => hg k ▸ (v036057 χ hlt (hf k)).1.of_le (by simp)
  have gc : ∀ k, HasCompactSupport (g k) := fun k => hg k ▸ (v036057 χ hlt (hf k)).2.1
  have w305471 : ∀ k j y z, dist y y₀ < 5 * R / 4 → ρ z ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 / 2 : ℂ) • (fderiv ℝ (g k) (y - s • z) (Pi.single j 1) + I • fderiv ℝ (g k) (y - s • z) (Pi.single j I)) =
        χ (y - s • z) • P j (f k) (y - s • z) := by
    intro k j y z hy hz s hs
    have hb : y - s • z ∈ ball y₀ χ.rIn := by
      have h1 : dist (y - s • z) y ≤ R / 4 := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (h0 z hz)
      have h2 := dist_triangle (y - s • z) y y₀
      rw [mem_ball, hi]
      linarith
    have e : g k =ᶠ[𝓝 (y - s • z)] f k := by
      filter_upwards [isOpen_ball.mem_nhds hb] with x hx
      rw [hg]
      simp only [χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_smul]
    rw [e.fderiv_eq, χ.one_of_mem_closedBall (ball_subset_closedBall hb), one_smul, hP]
  have w985925 : ∀ k, Differentiable ℝ (ρ ⋆ g k) := fun k => w243418 hρ hc (g1 k).continuous
  have w504888 : ∀ η > (0 : ℝ), ∀ᶠ p : ℕ × ℕ in atTop, ∀ y, ‖(ρ ⋆ g p.1) y - (ρ ⋆ g p.2) y‖ ≤ η ∧
      ‖fderiv ℝ (ρ ⋆ g p.1) y - fderiv ℝ (ρ ⋆ g p.2) y‖ ≤ η := by
    intro η hη
    obtain ⟨δ, hδ, H⟩ := w942729 (F := F) hρ hc hη
    filter_upwards [hC δ hδ] with p hp y
    have h3 := (v036057 χ hlt ((hf p.1).sub (hf p.2))).2.2
    rw [ho] at h3
    have := H (fun y => g p.1 y - g p.2 y) ((g1 _).continuous.sub (g1 _).continuous) ((gc _).sub (gc _))
      (by simp only [hg, ← smul_sub]; exact h3.trans hp) y
    rw [w746243 w770969 hc (g1 _).continuous (g1 _).continuous, fderiv_sub (w985925 _ y) (w985925 _ y)] at this
    exact this
  obtain ⟨u, hu⟩ := v054060 (fun k => ρ ⋆ g k) fun η hη => (w504888 η hη).mono fun p hp y => (hp y).1
  obtain ⟨D, hD⟩ := v054060 (fun k => fderiv ℝ (ρ ⋆ g k)) fun η hη => (w504888 η hη).mono fun p hp y => (hp y).2
  have hud : ∀ y, HasFDerivAt u (D y) y :=
    hasFDerivAt_of_tendstoUniformly hD (fun k y => (w985925 k y).hasFDerivAt) fun y => hu.tendsto_at y
  have huc : Continuous u := continuous_iff_continuousAt.2 fun y => (hud y).continuousAt
  have hq : ∀ j, Tendsto (fun k => ∫ y, ‖χ y • P j (f k) y‖ ^ 2) atTop (𝓝 0) := fun j =>
    squeeze_zero (fun k => integral_nonneg fun y => sq_nonneg _) (fun k => ho ▸ (v036057 χ hlt (hPf k j)).2.2) (hB j)
  refine ⟨u, fun y => (hud y).differentiableAt, fun y hy j => ?_, ?_⟩
  · have c1 : Continuous fun A : (Fin n → ℂ) →L[ℝ] F => (1 / 2 : ℂ) • (A (Pi.single j 1) + I • A (Pi.single j I)) := by
      fun_prop
    have t1 := (c1.tendsto (D y)).comp (hD.tendsto_at y)
    rw [hP, (hud y).fderiv]
    refine tendsto_nhds_unique t1 (Metric.tendsto_nhds.2 fun ε hε => ?_)
    obtain ⟨δ, hδ, H⟩ := w942729 (F := F) hρ hc (half_pos hε)
    filter_upwards [(hq j).eventually (ge_mem_nhds hδ)] with k hk
    have h1 := (H _ (v036057 χ hlt (hPf k j)).1.continuous (v036057 χ hlt (hPf k j)).2.1 hk y).1
    rw [dist_zero_right, Function.comp_apply, w388148 w770969 hc (g1 k) (gc k)]
    refine lt_of_le_of_lt (le_of_eq_of_le ?_ h1) (half_lt_self hε)
    rw [w244120]
    congr 2
    funext z
    by_cases hz : ρ z = 0
    · simp [hz]
    have := w305471 k j y z (by rw [mem_ball] at hy; linarith) hz 1 ⟨zero_le_one, le_rfl⟩
    rw [one_smul] at this
    rw [this]
  · obtain ⟨w, hw⟩ : ∃ w : ℕ → (Fin n → ℂ) → F, ∀ k, w k = fun y => ψ y • (g k y - (ρ ⋆ g k) y) := ⟨_, fun _ => rfl⟩
    have w127315 : ∀ k, Continuous (w k) := fun k =>
      hw k ▸ ψ.continuous.smul ((g1 k).continuous.sub (w985925 k).continuous)
    have wi : ∀ k, Integrable fun y => ‖w k y‖ ^ 2 := fun k => w499261 (w127315 k) (hw k ▸ ψ.hasCompactSupport.smul_right)
    obtain ⟨M, hM⟩ : ∃ M, M = ∫ p : (Fin n → ℂ) × ℝ, ‖ρ p.1‖ * (n * (2 * ‖p.1‖))
      ∂(volume.prod (volume.restrict (Icc 0 1))) := ⟨_, rfl⟩
    have w821038 : ∀ k, ∫ y, ‖w k y‖ ^ 2 ≤ M ^ 2 * ∑ j, ∫ y, ‖χ y • P j (f k) y‖ ^ 2 := by
      intro k
      obtain ⟨c1, c2, -⟩ := v036057 χ hlt (φ := fun y j => P j (f k) y) (contDiffOn_pi.2 fun j => hPf k j)
      have h1 := hY _ (fun p => ‖ρ p.1‖ * (n * (2 * ‖p.1‖))) (w k) c1 c2
        (w060453 (by fun_prop) hc fun p hp => by simp [image_eq_zero_of_notMem_tsupport hp]) (fun p => by positivity) (w127315 k)
        fun y => by
          rw [hw]
          by_cases hy : dist y y₀ < 5 * R / 4
          · refine le_trans ?_ (w127612 hρ hc hr hm (g1 k) y c1.continuous fun z hz s hs j => w305471 k j y z hy hz s hs)
            simp only [norm_smul, Real.norm_of_nonneg ψ.nonneg]
            exact mul_le_of_le_one_left (norm_nonneg _) ψ.le_one
          · simp only [ψ.zero_of_le_dist (ho' ▸ not_lt.1 hy), zero_smul, norm_zero]
            exact integral_nonneg fun p => by positivity
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _), ← hM] at h2
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      have w842588 : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable fun y => ‖χ y • P j (f k) y‖ ^ 2 := fun j _ =>
        w499261 (v036057 χ hlt (hPf k j)).1.continuous (v036057 χ hlt (hPf k j)).2.1
      rw [← integral_finset_sum _ w842588]
      exact integral_mono (w499261 c1.continuous c2) (integrable_finset_sum _ w842588) fun y => w432880 _
    have t1 : Tendsto (fun k => 2 * (M ^ 2 * ∑ j, ∫ y, ‖χ y • P j (f k) y‖ ^ 2) +
        2 * ∫ y in ball y₀ R, ‖(ρ ⋆ g k) y - u y‖ ^ 2) atTop (𝓝 0) := by
      have := (((tendsto_finset_sum Finset.univ fun j _ => hq j).const_mul (M ^ 2)).const_mul 2).add
        ((w762975 hu y₀ R).const_mul 2)
      simpa only [Finset.sum_const_zero, mul_zero, add_zero] using this
    refine squeeze_zero (fun k => integral_nonneg fun y => sq_nonneg _) (fun k => ?_) t1
    have w399631 : IntegrableOn (fun y => ‖(ρ ⋆ g k) y - u y‖ ^ 2) (ball y₀ R) :=
      (((((w985925 k).continuous.sub huc).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall y₀ R)).mono_set ball_subset_closedBall)
    have w674330 : IntegrableOn (fun y => ‖w k y‖ ^ 2) (ball y₀ R) := (wi k).integrableOn
    refine (integral_mono_of_nonneg (g := fun y => 2 * ‖w k y‖ ^ 2 + 2 * ‖(ρ ⋆ g k) y - u y‖ ^ 2)
      (Eventually.of_forall fun y => sq_nonneg _) ((w674330.const_mul 2).add (w399631.const_mul 2)) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have e : f k y - u y = w k y + ((ρ ⋆ g k) y - u y) := by
        have e1 : ψ y = 1 := ψ.one_of_mem_closedBall (hi' ▸ ball_subset_closedBall hy)
        have e2 : χ y = 1 := χ.one_of_mem_closedBall (by
          rw [mem_ball] at hy
          rw [mem_closedBall, hi]
          linarith)
        have w694113 : g k y = f k y := by simp only [hg, e2, one_smul]
        simp only [hw, e1, one_smul, w694113, sub_add_sub_cancel]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (w k y) ((ρ ⋆ g k) y - u y)) 2
      rw [e]
      nlinarith [sq_nonneg (‖w k y‖ - ‖(ρ ⋆ g k) y - u y‖)]
    · rw [integral_add (w674330.const_mul 2) (w399631.const_mul 2), integral_const_mul, integral_const_mul]
      have := (setIntegral_le_integral (s := ball y₀ R) (wi k) (Eventually.of_forall fun y => sq_nonneg _)).trans (w821038 k)
      linarith

end w675311.w776185.w624112
