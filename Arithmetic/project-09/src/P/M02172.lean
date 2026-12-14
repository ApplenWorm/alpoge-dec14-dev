import P.M61363

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex

namespace w439130.w772194.w285322.w524846

def w923016 (p q : ℂ) : ℂ →L[ℝ] ℂ := p • ContinuousLinearMap.id ℝ ℂ + q • (conjCLE : ℂ →L[ℝ] ℂ)

theorem w286593 (p q h : ℂ) : w923016 p q h = p * h + q * (starRingEnd ℂ) h := by
  simp [w923016]

theorem w378242 (p q p' q' : ℂ) : w923016 p q + w923016 p' q' = w923016 (p + p') (q + q') := by
  ext1 h; simp only [add_apply, w286593]; ring

theorem w221893 (c p q : ℂ) : c • w923016 p q = w923016 (c * p) (c * q) := by
  ext1 h; simp only [smul_apply, w286593, smul_eq_mul]; ring

theorem w912646 {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (w923016 p q) z) : w439130.w772194.v809484 f z 1 = p := by
  simp only [w439130.w772194.v809484, h.fderiv, w286593, smul_eq_mul, mul_one, map_one, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

theorem w211438 {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (w923016 p q) z) : w439130.w772194.w117638 f z 1 = q := by
  simp only [w439130.w772194.w117638, h.fderiv, w286593, smul_eq_mul, mul_one, map_one, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

theorem w843524 {g : ℂ → ℂ} {d z : ℂ} (h : HasDerivAt g d z) :
    HasFDerivAt g (w923016 d 0) z := by
  refine (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
  ext1 k; simp [w286593, mul_comm]

theorem w286124 {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (w923016 p q) z) :
    HasFDerivAt (fun t => (starRingEnd ℂ) (f t)) (w923016 ((starRingEnd ℂ) q) ((starRingEnd ℂ) p)) z := by
  refine ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z h).congr_fderiv ?_
  ext1 k; simp [w286593]; ring

theorem w495394 {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (w923016 p q) z)
    (hg : HasFDerivAt g (w923016 p' q') z) :
    HasFDerivAt (fun t => f t * g t) (w923016 (p * g z + f z * p') (q * g z + f z * q')) z := by
  refine (hf.mul hg).congr_fderiv ?_
  ext1 k; simp only [add_apply, smul_apply, w286593, smul_eq_mul]; ring

theorem w622409 {g f : ℂ → ℂ} {d p q z : ℂ} (hg : HasDerivAt g d (f z)) (hf : HasFDerivAt f (w923016 p q) z) :
    HasFDerivAt (fun t => g (f t)) (w923016 (d * p) (d * q)) z := by
  refine ((w843524 hg).comp z hf).congr_fderiv ?_
  ext1 k; simp only [ContinuousLinearMap.comp_apply, w286593, zero_mul, add_zero]; ring

theorem w806532 {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {p q : ι → ℂ} {z : ℂ}
    (h : ∀ i ∈ s, HasFDerivAt (f i) (w923016 (p i) (q i)) z) :
    HasFDerivAt (fun t => ∑ i ∈ s, f i t) (w923016 (∑ i ∈ s, p i) (∑ i ∈ s, q i)) z := by
  refine (HasFDerivAt.fun_sum h).congr_fderiv ?_
  ext1 k; simp only [sum_apply, w286593, Finset.sum_add_distrib, Finset.sum_mul]

theorem w714716 {N : ℕ} {U Y : ℂ → v506607 N} {z : ℂ} (hU : DifferentiableAt ℂ U z)
    (hY : DifferentiableAt ℂ Y z) :
    HasFDerivAt (fun t => star (U t) ⬝ᵥ Y t)
      (w923016 (star (U z) ⬝ᵥ deriv Y z) (star (deriv U z) ⬝ᵥ Y z)) z := by
  have hU' := hasDerivAt_pi.1 hU.hasDerivAt
  have hY' := hasDerivAt_pi.1 hY.hasDerivAt
  have := w806532 Finset.univ (f := fun i t => (starRingEnd ℂ) (U t i) * Y t i)
    (fun i _ => w495394 (w286124 (w843524 (hU' i)))
      (w843524 (hY' i)))
  convert this using 2 <;> simp [dotProduct, mul_comm]

theorem w714001 {F : ℂ → ℝ} {p q t : ℂ} (h : HasFDerivAt (fun s => (F s : ℂ)) (w923016 p q) t) :
    q = (starRingEnd ℂ) p := by
  have h1 : HasFDerivAt (fun s => ((F s : ℂ)).im) (Complex.imCLM.comp (w923016 p q)) t :=
    Complex.imCLM.hasFDerivAt.comp t h
  have h2 : HasFDerivAt (fun s => ((F s : ℂ)).im) (0 : ℂ →L[ℝ] ℝ) t := by
    simp only [Complex.ofReal_im]; exact hasFDerivAt_const 0 t
  have h3 := h1.unique h2
  have e1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h3
  have e2 := congrArg (fun L : ℂ →L[ℝ] ℝ => L I) h3
  simp [w286593] at e1 e2
  apply Complex.ext <;> simp <;> linarith

def v310132 : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (2 : ℝ) • (Complex.reCLM.smulRight Complex.reCLM - Complex.imCLM.smulRight Complex.imCLM)

theorem w585795 (w h : ℂ) : v310132 w h = 2 * (w * h).re := by
  simp [v310132]

theorem w938073 {F : ℂ → ℝ} {p : ℂ → ℂ} {p₁ q₁ z : ℂ}
    (hF : ∀ᶠ t in 𝓝 z, HasFDerivAt (fun s => (F s : ℂ)) (w923016 (p t) ((starRingEnd ℂ) (p t))) t)
    (hp : HasFDerivAt p (w923016 p₁ q₁) z) : w439130.w772194.w292380 F z 1 = q₁.re := by
  have hd : fderiv ℝ F =ᶠ[𝓝 z] fun t => v310132 (p t) := by
    filter_upwards [hF] with t ht
    have h1 : HasFDerivAt (fun s => ((F s : ℂ)).re) (Complex.reCLM.comp (w923016 (p t) ((starRingEnd ℂ) (p t)))) t :=
      Complex.reCLM.hasFDerivAt.comp t ht
    simp only [Complex.ofReal_re] at h1
    rw [h1.fderiv]
    ext1 h; simp [w286593, w585795]; ring
  have h2 : HasFDerivAt (fun t => v310132 (p t)) (v310132.comp (w923016 p₁ q₁)) z :=
    v310132.hasFDerivAt.comp z hp
  have h3 := (h2.congr_of_eventuallyEq hd).fderiv
  simp only [w439130.w772194.w292380, h3, ContinuousLinearMap.comp_apply, w585795, w286593,
    smul_eq_mul, mul_one, map_one, Complex.conj_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
    Complex.add_im, Complex.mul_im]
  ring

theorem w411787 {N : ℕ} (v : v506607 N) : ((w439130.w772194.w142498 v : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [w439130.w772194.w142498, Complex.ofReal_sum, Complex.ofReal_pow, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

theorem w162029 {N : ℕ} (u w : v506607 N) : (starRingEnd ℂ) (star u ⬝ᵥ w) = star w ⬝ᵥ u := by
  simp [dotProduct, map_sum, mul_comm]

theorem w051799 {N : ℕ} (y V : v506607 N) : ((w439130.w772194.w189011 y V : ℝ) : ℂ) =
    ((star y ⬝ᵥ y) * (star V ⬝ᵥ V) - (star y ⬝ᵥ V) * (star V ⬝ᵥ y)) / (star y ⬝ᵥ y) ^ 2 := by
  simp only [w439130.w772194.w189011, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    w411787]
  rw [← Complex.conj_mul', w162029]; ring

theorem w267468 {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (w923016 p q) z)
    (hg : HasFDerivAt g (w923016 p' q') z) :
    HasFDerivAt (fun t => f t - g t) (w923016 (p - p') (q - q')) z := by
  refine (hf.sub hg).congr_fderiv ?_
  ext1 k; simp only [sub_apply, w286593]; ring

theorem v263774 {f : ℂ → ℂ} {p q z : ℂ} (hf : HasFDerivAt f (w923016 p q) z) (h0 : f z ≠ 0) :
    HasFDerivAt (fun t => (f t)⁻¹) (w923016 (-(f z ^ 2)⁻¹ * p) (-(f z ^ 2)⁻¹ * q)) z :=
  w622409 (hasDerivAt_inv h0) hf

def v137121 {N : ℕ} (U Y : ℂ → v506607 N) (t : ℂ) : ℂ := star (U t) ⬝ᵥ Y t

theorem w256243 {N : ℕ} {U Y : ℂ → v506607 N} {t : ℂ} (hU : AnalyticAt ℂ U t) (hY : AnalyticAt ℂ Y t) :
    HasFDerivAt (v137121 U Y) (w923016 (v137121 U (deriv Y) t) (v137121 (deriv U) Y t)) t :=
  w714716 hU.differentiableAt hY.differentiableAt

theorem w584023 {N : ℕ} {v : v506607 N} (w573381 : v ≠ 0) : 0 < w439130.w772194.w142498 v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 w573381
  have : 0 < ‖v i‖ ^ 2 := by positivity
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
    (Finset.mem_univ i))

theorem w746766 {N : ℕ} {X : ℂ → v506607 N} {t : ℂ} (h : X t ≠ 0) : v137121 X X t ≠ 0 := by
  rw [v137121, ← w411787]; exact_mod_cast (w584023 h).ne'

theorem w777338 {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (w923016 p q) z)
    (hg : HasFDerivAt g (w923016 p' q') z) :
    HasFDerivAt (fun t => f t + g t) (w923016 (p + p') (q + q')) z := by
  refine (hf.add hg).congr_fderiv ?_
  exact w378242 p q p' q'

theorem w462418 (c z : ℂ) : HasFDerivAt (fun _ : ℂ => c) (w923016 0 0) z := by
  refine (hasFDerivAt_const c z).congr_fderiv ?_
  ext1 k; simp [w286593]

theorem w677587 {F : ℂ → ℝ} {p q r t : ℂ} (h : HasFDerivAt (fun s => (F s : ℂ)) (w923016 p q) t)
    (hr : p = r) : HasFDerivAt (fun s => (F s : ℂ)) (w923016 r ((starRingEnd ℂ) r)) t := by
  rw [← hr, ← w714001 h]; exact h

theorem w584610 {N : ℕ} (v : v506607 N) : 0 ≤ w439130.w772194.w142498 v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem w764778 {N : ℕ} (u w : v506607 N) :
    ‖star u ⬝ᵥ w‖ ^ 2 ≤ w439130.w772194.w142498 u * w439130.w772194.w142498 w := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 w)
  have e1 : (inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 w)) = star u ⬝ᵥ w := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have e2 : ∀ v : v506607 N, ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖ ^ 2 = w439130.w772194.w142498 v := by
    intro v; rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [e1] at h
  calc ‖star u ⬝ᵥ w‖ ^ 2 ≤ (‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N))‖ * ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin N))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by rw [mul_pow, e2, e2]

open w439130.w772194 in
theorem w002007 {N : ℕ} (X V : ℂ → v506607 N) (a : ℂ → ℂ) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hV : AnalyticAt ℂ V z) (w966046 : X z ≠ 0) :
    (w142498 (deriv V z - deriv a z • X z - (star (X z) ⬝ᵥ V z / w142498 (X z)) • deriv X z) -
      w189011 (X z) (V z) * w142498 (deriv X z)) / w142498 (X z) =
    ‖v809484 (fun t => star (X t) ⬝ᵥ V t / w142498 (X t)) z 1 - deriv a z‖ ^ 2 +
      w292380 (fun t => w189011 (X t) (V t)) z 1 +
      ‖w117638 (fun t => star (X t) ⬝ᵥ V t / w142498 (X t)) z 1‖ ^ 2 +
      2 * (v809484 (fun t => (w189011 (X t) (V t) : ℂ)) z 1 * w117638 (fun t => (Real.log (w142498 (X t)) : ℂ)) z 1).re := by
  have hP : (fun t => star (X t) ⬝ᵥ V t / (w142498 (X t) : ℂ)) = fun t => v137121 X V t * (v137121 X X t)⁻¹ := by
    funext t; rw [w411787, div_eq_mul_inv]; rfl
  have w401770 := w746766 w966046
  have hρ := w256243 hX hX
  have hi := v263774 hρ w401770
  have w513159 := w495394 (w256243 hX hV) hi
  rw [hP, w912646 w513159, w211438 w513159]
  have hL : (fun t => ((Real.log (w142498 (X t)) : ℝ) : ℂ)) = fun t => Complex.log (v137121 X X t) := by
    funext t; rw [Complex.ofReal_log (w584610 _), w411787]; rfl
  have w295790 : v137121 X X z ∈ Complex.slitPlane := by
    rw [v137121, ← w411787]; exact Complex.ofReal_mem_slitPlane.2 (w584023 w966046)
  have w546845 := w622409 (Complex.hasDerivAt_log w295790) hρ
  rw [hL, w211438 w546845]
  set w567507 : ℂ → ℂ := fun t => ((v137121 X (deriv X) t * v137121 V V t + v137121 X X t * v137121 V (deriv V) t -
      v137121 X (deriv V) t * v137121 V X t - v137121 X V t * v137121 V (deriv X) t) * v137121 X X t -
      2 * (v137121 X X t * v137121 V V t - v137121 X V t * v137121 V X t) * v137121 X (deriv X) t) *
      ((v137121 X X t)⁻¹ * (v137121 X X t)⁻¹ * (v137121 X X t)⁻¹) with w675870
  have w826622 : ∀ᶠ t in 𝓝 z, HasFDerivAt (fun s => (w189011 (X s) (V s) : ℂ))
      (w923016 (w567507 t) ((starRingEnd ℂ) (w567507 t))) t := by
    filter_upwards [hX.eventually_analyticAt, hV.eventually_analyticAt,
      hX.continuousAt.eventually_ne w966046] with t w178899 w509353 w831295
    have w043559 := w746766 w831295
    have w610867 := w256243 w178899 w178899
    have w571671 := v263774 w610867 w043559
    have h := w495394 (w267468 (w495394 w610867 (w256243 w509353 w509353))
      (w495394 (w256243 w178899 w509353) (w256243 w509353 w178899))) (w495394 w571671 w571671)
    have w990265 : (fun s => (w189011 (X s) (V s) : ℂ)) = fun s => (v137121 X X s * v137121 V V s -
        v137121 X V s * v137121 V X s) * ((v137121 X X s)⁻¹ * (v137121 X X s)⁻¹) := by
      funext s; rw [w051799, div_eq_mul_inv, pow_two, mul_inv]; rfl
    rw [← w990265] at h
    refine w677587 h ?_
    simp only [w675870]
    field_simp
    ring
  have w918126 : HasFDerivAt w567507 _ z :=
    w495394 (w267468 (w495394 (w267468 (w267468 (w777338
      (w495394 (w256243 hX hX.deriv) (w256243 hV hV))
      (w495394 hρ (w256243 hV hV.deriv)))
      (w495394 (w256243 hX hV.deriv) (w256243 hV hX)))
      (w495394 (w256243 hX hV) (w256243 hV hX.deriv))) hρ)
      (w495394 (w495394 (w462418 2 z) (w267468
        (w495394 hρ (w256243 hV hV))
        (w495394 (w256243 hX hV) (w256243 hV hX))))
        (w256243 hX hX.deriv)))
      (w495394 (w495394 hi hi) hi)
  rw [w938073 w826622 w918126, w912646 w826622.self_of_nhds]
  have w291838 : ∀ (L : ℝ) (E : ℂ), (L : ℂ) = E → L = E.re := fun L E h => by rw [← h, Complex.ofReal_re]
  have hn : ∀ w : ℂ, ‖w‖ ^ 2 = (w * (starRingEnd ℂ) w).re := fun w => by rw [Complex.mul_conj']; norm_cast
  have h2 : ∀ w : ℂ, 2 * w.re = (w + (starRingEnd ℂ) w).re := fun w => by rw [Complex.add_conj]; simp
  have h4 : ∀ a b c d : ℂ, a.re + b.re + c.re + d.re = (a + b + c + d).re := fun a b c d => by simp
  rw [hn, hn, h2, h4]
  apply w291838
  push_cast [w411787, w051799]
  simp only [w675870, v137121, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, map_sub, map_add, map_mul, map_neg, map_inv₀, map_div₀, map_pow, map_ofNat, w162029,
    Complex.star_def, zero_mul, zero_add]
  have h0 : star (X z) ⬝ᵥ X z ≠ 0 := w401770
  field_simp
  ring

open w439130.w772194 in
theorem w243398 {N : ℕ} (X V : ℂ → v506607 N) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hV : AnalyticAt ℂ V z) (w966046 : X z ≠ 0) :
    ‖w117638 (fun t => star (X t) ⬝ᵥ V t / w142498 (X t)) z 1‖ ^ 2 ≤ w189011 (X z) (deriv X z) * w189011 (X z) (V z) := by
  have hP : (fun t => star (X t) ⬝ᵥ V t / (w142498 (X t) : ℂ)) = fun t => v137121 X V t * (v137121 X X t)⁻¹ := by
    funext t; rw [w411787, div_eq_mul_inv]; rfl
  have w401770 := w746766 w966046
  have w513159 := w495394 (w256243 hX hV) (v263774 (w256243 hX hX) w401770)
  rw [hP, w211438 w513159]
  have hr : 0 < w142498 (X z) := w584023 w966046
  have hρ : star (X z) ⬝ᵥ X z ≠ 0 := w401770
  set u := deriv X z - (star (X z) ⬝ᵥ deriv X z / star (X z) ⬝ᵥ X z) • X z with hu
  set w := V z - (star (X z) ⬝ᵥ V z / star (X z) ⬝ᵥ X z) • X z with hw
  set q := v137121 (deriv X) V z * (v137121 X X z)⁻¹ +
    v137121 X V z * (-(v137121 X X z ^ 2)⁻¹ * v137121 (deriv X) X z) with hq
  have c1 : q * (w142498 (X z) : ℂ) = star u ⬝ᵥ w := by
    simp only [hq, hu, hw, v137121, w411787, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, w162029, Complex.star_def]
    field_simp
    ring
  have c2 : ((w189011 (X z) (deriv X z) * w142498 (X z) : ℝ) : ℂ) = ((w142498 u : ℝ) : ℂ) := by
    push_cast [w411787, w051799]
    simp only [hu, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, w162029, Complex.star_def]
    field_simp
    ring
  have w915672 : ((w189011 (X z) (V z) * w142498 (X z) : ℝ) : ℂ) = ((w142498 w : ℝ) : ℂ) := by
    push_cast [w411787, w051799]
    simp only [hw, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, w162029, Complex.star_def]
    field_simp
    ring
  have w456038 : ‖q‖ * w142498 (X z) = ‖star u ⬝ᵥ w‖ := by
    rw [← c1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have w475049 : w189011 (X z) (deriv X z) * w142498 (X z) = w142498 u := by exact_mod_cast c2
  have w303567 : w189011 (X z) (V z) * w142498 (X z) = w142498 w := by exact_mod_cast w915672
  have cs := w764778 u w
  rw [← w456038, ← w475049, ← w303567] at cs
  have h5 : ‖q‖ ^ 2 * w142498 (X z) ^ 2 ≤ (w189011 (X z) (deriv X z) * w189011 (X z) (V z)) * w142498 (X z) ^ 2 := by
    nlinarith [cs]
  exact le_of_mul_le_mul_right h5 (by positivity)

end w439130.w772194.w285322.w524846
