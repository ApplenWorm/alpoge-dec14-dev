import P.M61363

noncomputable section

open Complex Filter Topology

namespace w439130.w772194

variable {n : ℕ}

private def w325869 (B : v506607 n →L[ℝ] v506607 n →L[ℝ] ℝ) (u w : v506607 n) : ℂ :=
  ((B u w + B (I • u) (I • w) : ℝ) : ℂ) / 4 + I * ((B (I • u) w - B u (I • w) : ℝ) : ℂ) / 4

private theorem w113709 (c : ℂ) (u : v506607 n) :
    c • u = c.re • u + c.im • (I • u) := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  apply Complex.ext <;> simp; ring

private theorem w546483 (B : v506607 n →L[ℝ] v506607 n →L[ℝ] ℝ) (u₁ w188269 w : v506607 n) :
    w325869 B (u₁ + w188269) w = w325869 B u₁ w + w325869 B w188269 w := by
  simp only [w325869, smul_add, map_add, add_apply]
  push_cast; ring

private theorem w561606 (B : v506607 n →L[ℝ] v506607 n →L[ℝ] ℝ) (u w₁ w₂ : v506607 n) :
    w325869 B u (w₁ + w₂) = w325869 B u w₁ + w325869 B u w₂ := by
  simp only [w325869, smul_add, map_add]
  push_cast; ring

private theorem w121956 (B : v506607 n →L[ℝ] v506607 n →L[ℝ] ℝ) (c : ℂ) (u w : v506607 n) :
    w325869 B (c • u) w = (starRingEnd ℂ) c * w325869 B u w := by
  have h1 := w113709 c u
  have h2 : I • (c • u) = c.re • (I • u) + (-c.im) • u := by
    rw [h1, smul_add, smul_comm I (c.re : ℝ), smul_comm I (c.im : ℝ), smul_smul, I_mul_I]
    simp [neg_smul]
  rw [w325869, w325869, h2, h1]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

private theorem w240289 (B : v506607 n →L[ℝ] v506607 n →L[ℝ] ℝ) (c : ℂ) (u w : v506607 n) :
    w325869 B u (c • w) = c * w325869 B u w := by
  have h1 := w113709 c w
  have h2 : I • (c • w) = c.re • (I • w) + (-c.im) • w := by
    rw [h1, smul_add, smul_comm I (c.re : ℝ), smul_comm I (c.im : ℝ), smul_smul, I_mul_I]
    simp [neg_smul]
  rw [w325869, w325869, h2, h1]
  simp only [map_add, map_smul, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

private theorem w292031 (B : v506607 n →L[ℝ] v506607 n →L[ℝ] ℝ) (hB : ∀ u w, B u w = B w u)
    (u w : v506607 n) : w325869 B w u = (starRingEnd ℂ) (w325869 B u w) := by
  simp only [w325869]
  rw [hB w u, hB (I • w) (I • u), hB (I • w) u, hB w (I • u)]
  apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im] <;> simp
  ring

private theorem w671040 (B : v506607 n →L[ℝ] v506607 n →L[ℝ] ℝ) (v : v506607 n) :
    w325869 B v v = star v ⬝ᵥ (Matrix.of fun j k => w325869 B (Pi.single j 1) (Pi.single k 1)).mulVec v := by
  have w573381 : v = ∑ j, v j • (Pi.single j 1 : v506607 n) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  let L : v506607 n →+ ℂ := AddMonoidHom.mk' (fun u => w325869 B u v) (w546483 B · · v)
  let R : v506607 n → v506607 n →+ ℂ := fun u => AddMonoidHom.mk' (w325869 B u) (w561606 B u)
  have hL : w325869 B v v = ∑ j, (starRingEnd ℂ) (v j) * w325869 B (Pi.single j 1) v := by
    change L v = _
    conv_lhs => rw [w573381]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => w121956 B _ _ _
  have hR : ∀ j, w325869 B (Pi.single j 1) v = ∑ k, v k * w325869 B (Pi.single j 1) (Pi.single k 1) := by
    intro j
    change R _ v = _
    conv_lhs => rw [w573381]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => w240289 B _ _ _
  rw [hL]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem w767655 (n : ℕ) (f : v506607 n → ℝ) (y : v506607 n) (hf : ContDiffAt ℝ 2 f y) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧ ∀ v, w292380 f y v = (star v ⬝ᵥ H.mulVec v).re := by
  set B := fderiv ℝ (fderiv ℝ f) y with w332491
  have hsymm : ∀ u w, B u w = B w u := by
    have := hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
    exact fun u w => this u w
  refine ⟨Matrix.of fun j k => w325869 B (Pi.single j 1) (Pi.single k 1), ?_, fun v => ?_⟩
  · ext j k
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [w292031 B hsymm]
    simp
  · rw [← w671040]
    simp [w325869, w292380, w332491]

private theorem w186351 (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : F → ℝ) (g : E → F) (y v : E) (hf : ContDiffAt ℝ 2 f (g y)) (hg : AnalyticAt ℂ g y) :
    w292380 (f ∘ g) y v = w292380 f (g y) (fderiv ℂ g y v) := by
  have hfE : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f (g x) :=
    hg.continuousAt.eventually ((hf.eventually (by simp)).mono fun p hp =>
      hp.differentiableAt (by norm_num))
  have w090448 : ∀ᶠ x in 𝓝 y, AnalyticAt ℂ g x := hg.eventually_analyticAt
  have hD : fderiv ℝ (f ∘ g) =ᶠ[𝓝 y] fun x =>
      (fderiv ℝ f (g x)).comp ((fderiv ℂ g x).restrictScalars ℝ) := by
    filter_upwards [hfE, w090448] with x hx hgx
    have hgd := hgx.differentiableAt
    rw [fderiv_comp x hx (hgd.restrictScalars ℝ), hgd.fderiv_restrictScalars ℝ]
  have hc : HasFDerivAt (fun x => fderiv ℝ f (g x))
      ((fderiv ℝ (fderiv ℝ f) (g y)).comp ((fderiv ℂ g y).restrictScalars ℝ)) y := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) (g y) :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact h1.hasFDerivAt.comp y (hg.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have hd : HasFDerivAt (fun x => (fderiv ℂ g x).restrictScalars ℝ)
      (((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℂ).comp
        (fderiv ℂ (fderiv ℂ g) y)).restrictScalars ℝ) y :=
    (((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℂ).hasFDerivAt).comp y
      hg.fderiv.differentiableAt.hasFDerivAt).restrictScalars ℝ
  unfold w292380
  rw [hD.fderiv_eq.trans (hc.clm_comp hd).fderiv]
  simp [smul_smul]
  ring

private theorem w779823 (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (χ : ℝ → ℝ)
    (f : E → ℝ) (y v : E) (hf : ContDiffAt ℝ 2 f y) (hχ : ContDiffAt ℝ 2 χ (f y)) :
    w292380 (χ ∘ f) y v =
      deriv χ (f y) * w292380 f y v + deriv (deriv χ) (f y) * ‖v809484 (fun z => (f z : ℂ)) y v‖ ^ 2 := by
  have w436129 : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have w367533 : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ χ (f x) :=
    hf.continuousAt.eventually ((hχ.eventually (by simp)).mono fun t ht => ht.differentiableAt (by norm_num))
  have heq : fderiv ℝ (χ ∘ f) =ᶠ[𝓝 y] fun x => deriv χ (f x) • fderiv ℝ f x := by
    filter_upwards [w436129, w367533] with x hx hx'
    exact (hx'.hasDerivAt.comp_hasFDerivAt x hx.hasFDerivAt).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have w163651 : DifferentiableAt ℝ (deriv χ) (f y) := by
    have h1 := (hχ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact h1.clm_apply (differentiableAt_const (1 : ℝ))
  have hc : HasFDerivAt (fun x => deriv χ (f x)) (deriv (deriv χ) (f y) • fderiv ℝ f y) y :=
    w163651.hasDerivAt.comp_hasFDerivAt y (hf.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : fderiv ℝ (fderiv ℝ (χ ∘ f)) y = deriv χ (f y) • fderiv ℝ (fderiv ℝ f) y +
      (deriv (deriv χ) (f y) • fderiv ℝ f y).smulRight (fderiv ℝ f y) := by
    rw [heq.fderiv_eq]
    exact (hc.smul hd.hasFDerivAt).fderiv
  have w450383 : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y (hf.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hn : ‖v809484 (fun z => (f z : ℂ)) y v‖ ^ 2 =
      ((fderiv ℝ f y v) ^ 2 + (fderiv ℝ f y (I • v)) ^ 2) / 4 := by
    rw [v809484, w450383, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [hn, w292380, w292380, h2]
  simp
  ring

private def w185925 (n : ℕ) : v506607 n →L[ℝ] v506607 n →L[ℝ] ℝ :=
  ∑ i : Fin n, (2 : ℝ) • ((ContinuousLinearMap.compL ℝ (v506607 n) ℂ ℝ).flip
    (ContinuousLinearMap.proj (R := ℝ) i)).comp ((innerSL ℝ (E := ℂ)).comp (ContinuousLinearMap.proj (R := ℝ) i))

private theorem w519724 (n : ℕ) (y v : v506607 n) :
    w185925 n y v = ∑ i, 2 * inner ℝ (y i) (v i) := by
  simp [w185925]

private theorem w903748 (n : ℕ) (y : v506607 n) : HasFDerivAt w142498 (w185925 n y) y := by
  have h : HasFDerivAt (fun z : v506607 n => ∑ i, ‖z i‖ ^ 2)
      (∑ i : Fin n, (2 • innerSL ℝ (y i)).comp (ContinuousLinearMap.proj (R := ℝ) i)) y :=
    HasFDerivAt.fun_sum fun i _ => by
      have := (hasStrictFDerivAt_norm_sq (y i)).hasFDerivAt.comp y
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).hasFDerivAt
      exact this
  refine (show HasFDerivAt w142498 _ y from h).congr_fderiv ?_
  ext v
  simp [w185925, mul_add]

private theorem w193705 (n : ℕ) (y v : v506607 n) :
    w292380 w142498 y v = w142498 v ∧ v809484 (fun z => (w142498 z : ℂ)) y v = star y ⬝ᵥ v := by
  have hd : fderiv ℝ w142498 = w185925 n := funext fun z => (w903748 n z).fderiv
  constructor
  · rw [w292380, hd, ContinuousLinearMap.fderiv, w519724, w519724, w142498]
    simp only [real_inner_self_eq_norm_sq, Pi.smul_apply, smul_eq_mul, norm_mul, norm_I, one_mul]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · have hc : fderiv ℝ (fun z => (w142498 z : ℂ)) y = ofRealCLM.comp (w185925 n y) :=
      (ofRealCLM.hasFDerivAt.comp y (w903748 n y)).fderiv
    rw [v809484, hc]
    simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply, w519724, dotProduct,
      Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.inner, RCLike.star_def]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply Complex.ext <;> simp <;> ring

theorem w124584 : w566298 :=
  ⟨w767655, w186351, w779823, w193705⟩

end w439130.w772194
