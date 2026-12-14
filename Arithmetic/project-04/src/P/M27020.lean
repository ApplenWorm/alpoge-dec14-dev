import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w677334

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open w772194 (v506607 w142498 w292380 v809484 w117638 w984732 w553128)

variable {n : ℕ}

lemma w774235 (g : v506607 n → ℂ) (hg : Continuous (fderiv ℝ g)) :
    Continuous (fun p : v506607 n × v506607 n => v809484 g p.1 p.2) := by
  unfold v809484; fun_prop

lemma w541419 (f : v506607 n → ℝ) (hf : Continuous (fderiv ℝ (fderiv ℝ f))) :
    Continuous (fun p : v506607 n × v506607 n => w292380 f p.1 p.2) := by
  unfold w292380; fun_prop

lemma w754383 {E : Type} [TopologicalSpace E] (F : v506607 n → v506607 n → E)
    (hF : Continuous (fun p : v506607 n × v506607 n => F p.1 p.2)) {a : v506607 n → v506607 n}
    (ha : AEStronglyMeasurable a volume) : AEStronglyMeasurable (fun y => F y (a y)) volume :=
  hF.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk ha)

lemma w767320 (f : v506607 n → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z => (f z : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

lemma w186218 (f : v506607 n → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fderiv ℝ (fderiv ℝ f)) :=
  (contDiff_infty_iff_fderiv.1 hf).2.continuous_fderiv (by simp)

lemma w287609 (g : v506607 n → ℂ) (y v : v506607 n) : ‖v809484 g y v‖ ≤ ‖fderiv ℝ g y‖ * ‖v‖ := by
  unfold v809484
  have h1 := (fderiv ℝ g y).le_opNorm v
  have h2 := (fderiv ℝ g y).le_opNorm (Complex.I • v)
  have h3 : ‖(Complex.I • v : v506607 n)‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h4 := norm_sub_le (fderiv ℝ g y v) (Complex.I * fderiv ℝ g y (Complex.I • v))
  rw [norm_mul, Complex.norm_I, one_mul] at h4
  rw [h3] at h2
  have h5 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [norm_div, h5, div_le_iff₀ (by norm_num)]
  linarith

lemma w308377 {E : Type} [NormedAddCommGroup E] {R C : ℝ} (Q : v506607 n → ℝ)
    (hQ : Integrable Q) (g : v506607 n → E) (hg : AEStronglyMeasurable g volume)
    (hout : ∀ y, R < ‖y‖ → g y = 0) (w660186 : ∀ y, ‖y‖ ≤ R → ‖g y‖ ≤ C * (1 + Q y)) :
    Integrable g := by
  have hI : Integrable ((closedBall (0 : v506607 n) R).indicator (fun y => C * (1 + Q y))) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_closedBall
    exact Integrable.const_mul
      ((integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne).add hQ.integrableOn) C
  refine hI.mono' hg (Eventually.of_forall fun y => ?_)
  by_cases hy : ‖y‖ ≤ R
  · rw [indicator_of_mem (by simpa using hy)]
    exact w660186 y hy
  · rw [hout y (lt_of_not_ge hy)]
    simp [indicator, hy]

lemma w728179 {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {R C : ℝ}
    (h : v506607 n → F) (hh : MemLp h 2) (g : v506607 n → E) (hg : AEStronglyMeasurable g volume)
    (hout : ∀ y, R < ‖y‖ → g y = 0) (w660186 : ∀ y, ‖y‖ ≤ R → ‖g y‖ ≤ C * ‖h y‖) :
    MemLp g 2 := by
  refine (hh.norm.const_smul |C|).of_le hg (Eventually.of_forall fun y => ?_)
  have hC : C * ‖h y‖ ≤ |C| * ‖h y‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_abs, abs_norm]
  by_cases hy : ‖y‖ ≤ R
  · exact (w660186 y hy).trans hC
  · rw [hout y (lt_of_not_ge hy), norm_zero]; positivity

lemma w675446 {E : Type} [NormedAddCommGroup E] (R : ℝ) (f : v506607 n → E) (hf : Continuous f) :
    ∃ c, 0 ≤ c ∧ ∀ y, ‖y‖ ≤ R → ‖f y‖ ≤ c := by
  obtain ⟨c, hc⟩ := (isCompact_closedBall (0 : v506607 n) R).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max c 0, le_max_right _ _, fun y hy => (hc y (by simpa using hy)).trans (le_max_left _ _)⟩

lemma v784864 (T E L M P Q Γ : ℝ) (B r : ℂ) (hs : T + E ≠ 0) (hPQ : P * Q = 1) (hΓ : T * Γ = 0) :
    (L - ((T + E)⁻¹ * M + -((T + E) ^ 2)⁻¹ * ‖r‖ ^ 2)) * ((T + E) * P) -
      (‖(Q : ℂ) * B + ((T + E)⁻¹ : ℝ) * r‖ ^ 2 + Γ / 2) * ((T + E) * P) =
    ((T * L - M) * P - T * ‖B‖ ^ 2 * Q - 2 * (B * conj r).re) +
      E * (L * P - ‖B‖ ^ 2 * Q - Γ / 2 * P) := by
  set s := T + E with w039754
  set u := s⁻¹ with w657862
  have hu : u * s = 1 := inv_mul_cancel₀ hs
  have hu2 : (s ^ 2)⁻¹ = u ^ 2 := by rw [w657862, inv_pow]
  rw [hu2]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  linear_combination (-M * P - 2 * (B.re * r.re + B.im * r.im) * Q * P) * hu +
    (-s * (B.re * B.re + B.im * B.im) * Q - 2 * (B.re * r.re + B.im * r.im)) * hPQ +
    (-P / 2) * hΓ

end w677334

namespace w677334

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open w772194 (v506607 w142498 w292380 v809484 w117638 w984732 w553128)

variable {n : ℕ}

lemma w821169 (g : v506607 n → ℂ) (y : v506607 n) : v809484 g y 0 = 0 := by simp [v809484]

lemma w620516 (f : v506607 n → ℝ) (y : v506607 n) : w292380 f y 0 = 0 := by simp [w292380]

lemma w298521 (x : ℝ) : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]

lemma w176046 (ε : ℝ) : deriv (fun t => Real.log (t + ε)) = fun t => (t + ε)⁻¹ :=
  funext fun t => by rw [deriv_comp_add_const Real.log ε t, Real.deriv_log]

lemma w998189 (ε t : ℝ) : deriv (fun t => (t + ε)⁻¹) t = -((t + ε) ^ 2)⁻¹ := by
  have h := deriv_comp_add_const (fun x : ℝ => x⁻¹) ε t
  beta_reduce at h
  rw [h, deriv_inv]

lemma w276341 (w537204 : w032377) (φ τ : v506607 n → ℝ) (ε : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hτ : ContDiff ℝ ∞ τ) (hpos : ∀ z, 0 < τ z + ε) (y v : v506607 n) :
    w292380 (fun z => φ z - Real.log (τ z + ε)) y v =
      w292380 φ y v - ((τ y + ε)⁻¹ * w292380 τ y v + -((τ y + ε) ^ 2)⁻¹ * ‖w302613 τ y v‖ ^ 2) := by
  have hg : ContDiff ℝ ∞ (fun z => Real.log (τ z + ε)) :=
    (hτ.add contDiff_const).log fun z => (hpos z).ne'
  have h1 := (w537204.second.w074797 n φ (fun z => Real.log (τ z + ε)) 0 y v
    (hφ.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))).2.1
  rw [h1]
  congr 1
  have hl : ContDiffAt ℝ 2 Real.log (τ y + ε) := Real.contDiffAt_log.2 (hpos y).ne'
  have hχ : ContDiffAt ℝ 2 (fun t => Real.log (t + ε)) (τ y) :=
    hl.comp (τ y) (contDiffAt_id.add contDiffAt_const)
  have h2 := w537204.w292380.2.2.1 (v506607 n) (fun t => Real.log (t + ε)) τ y v
    (hτ.contDiffAt.of_le (by simp)) hχ
  rw [w176046, w998189] at h2
  exact h2

lemma w647887 (w537204 : w032377) (φ τ : v506607 n → ℝ) (ε : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hτ : ContDiff ℝ ∞ τ) (hpos : ∀ z, 0 < τ z + ε) (y v : v506607 n) :
    v809484 (fun z => ((φ z - Real.log (τ z + ε) : ℝ) : ℂ)) y v =
      w302613 φ y v - (((τ y + ε)⁻¹ : ℝ) : ℂ) * w302613 τ y v := by
  have hg : ContDiff ℝ ∞ (fun z => Real.log (τ z + ε)) :=
    (hτ.add contDiff_const).log fun z => (hpos z).ne'
  have e : (fun z => ((φ z - Real.log (τ z + ε) : ℝ) : ℂ)) =
      fun z => (φ z : ℂ) - (Real.log (τ z + ε) : ℂ) := funext fun z => by push_cast; ring
  rw [e, (w537204.first.ring n _ _ y v ((w767320 φ hφ).differentiable (by simp) y)
    ((w767320 _ hg).differentiable (by simp) y)).2.2.1]
  have h3 := w537204.first.real n (fun t => Real.log (t + ε)) τ y v (hτ.differentiable (by simp) y)
    ((differentiableAt_id.add_const ε).log (hpos y).ne')
  rw [w176046] at h3
  have w977972 : v809484 (fun z => ((Real.log (τ z + ε) : ℝ) : ℂ)) y v =
      (((τ y + ε)⁻¹ : ℝ) : ℂ) * w302613 τ y v := h3
  rw [w977972]
  rfl

lemma w599148 (w537204 : w032377) (φ : v506607 n → ℝ) (α : v506607 n → v506607 n) (b θ : v506607 n → ℂ)
    (R : ℝ) (hφ : ContDiff ℝ ∞ φ) (hα : MemLp α 2) (hb : MemLp b 2)
    (hR : ∀ y, R < ‖y‖ → α y = 0 ∧ b y = 0)
    (w157548 : w376660 univ (fun y => Real.exp (-φ y) • α y) b) (hθ : w553128 univ θ) :
    ∫ y, ((Real.exp (φ y) : ℂ) * b y + w302613 φ y (α y)) * θ y =
      -∫ y, ∑ j, α y j * v809484 θ y (w984732 j) := by
  have hE : ContDiff ℝ ∞ (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) :=
    w767320 _ (Real.contDiff_exp.comp hφ)
  have w374571 := w537204.second.parts n univ (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) θ 0 isOpen_univ
    hE.contDiffOn hθ
  have w794449 : ContDiff ℝ ∞ θ := hθ.1
  have h1 := w157548 _ w374571.1
  rw [Measure.restrict_univ] at h1
  beta_reduce at h1
  have w160903 : ∀ y v, v809484 θ y v = ∑ j, v j * v809484 θ y (w984732 j) :=
    fun y v => (w537204.first.coords n θ y v).1
  have w167635 : ∀ y, ∑ j, (Real.exp (-φ y) • α y) j *
      v809484 (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) y (w984732 j) =
      ∑ j, α y j * v809484 θ y (w984732 j) + θ y * w302613 φ y (α y) := by
    intro y
    have hm : ∀ v, v809484 (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) y v =
        (Real.exp (φ y) : ℂ) * v809484 θ y v + v809484 (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) y v * θ y :=
      fun v => (w537204.first.ring n _ θ y v (hE.differentiable (by simp) y)
        (w794449.differentiable (by simp) y)).2.2.2.2.1
    have hr : ∀ v, v809484 (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) y v =
        (Real.exp (φ y) : ℂ) * w302613 φ y v := fun v => by
      have := w537204.first.real n Real.exp φ y v (hφ.differentiable (by simp) y)
        Real.differentiableAt_exp
      rw [Real.deriv_exp] at this
      exact this
    have hc : w302613 φ y (α y) = ∑ j, α y j * w302613 φ y (w984732 j) :=
      (w537204.first.coords n (fun z => (φ z : ℂ)) y (α y)).1
    have w354342 : ((Real.exp (-φ y) : ℝ) : ℂ) * ((Real.exp (φ y) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    simp only [hm, hr, Pi.smul_apply, Complex.real_smul]
    rw [hc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (α y j * v809484 θ y (w984732 j) +
      α y j * w302613 φ y (w984732 j) * θ y) * w354342
  have hS : ∀ y, ∑ j, α y j * v809484 θ y (w984732 j) = v809484 θ y (α y) := fun y => (w160903 y _).symm
  set Q : v506607 n → ℝ := fun y => ‖α y‖ ^ 2 + ‖b y‖ ^ 2 with w880091
  have hQ : Integrable Q := ((memLp_two_iff_integrable_sq_norm hα.aestronglyMeasurable).1 hα).add
    ((memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).1 hb)
  have w350689 : ∀ y, ‖α y‖ ≤ 1 + Q y := fun y => by
    have := w298521 ‖α y‖; have := sq_nonneg ‖b y‖; simp only [w880091]; linarith
  have hb1 : ∀ y, ‖b y‖ ≤ 1 + Q y := fun y => by
    have := w298521 ‖b y‖; have := sq_nonneg ‖α y‖; simp only [w880091]; linarith
  have w215395 : Continuous (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) := w374571.1.1.continuous
  obtain ⟨w456038, w578897, w215903⟩ := w675446 R _ w215395
  obtain ⟨w475049, w053627, w396551⟩ := w675446 R _ w794449.continuous
  obtain ⟨w303567, w809222, w471488⟩ := w675446 R _ (hφ.continuous_fderiv (by simp))
  obtain ⟨w824431, w963490, w624178⟩ := w675446 R _ (w794449.continuous_fderiv (by simp))
  have hI1 : Integrable (fun y => b y * (((Real.exp (φ y) : ℝ) : ℂ) * θ y)) := by
    refine w308377 (R := R) (C := w456038) Q hQ _
      (hb.aestronglyMeasurable.mul w215395.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2]) (fun y hy => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (w215903 y hy) (hb1 y) (norm_nonneg _) w578897
  have w489367 : Continuous (fun p : v506607 n × v506607 n => w302613 φ p.1 p.2) :=
    w774235 _ ((w767320 φ hφ).continuous_fderiv (by simp))
  have hI2 : Integrable (fun y => θ y * w302613 φ y (α y)) := by
    refine w308377 (R := R) (C := w475049 * w303567) Q hQ _ (by
        have h1 := w754383 (w302613 φ) w489367 hα.aestronglyMeasurable
        exact w794449.continuous.aestronglyMeasurable.mul h1)
      (fun y hy => by simp [(hR y hy).1, w302613, w821169]) (fun y hy => ?_)
    rw [norm_mul, mul_assoc]
    refine mul_le_mul (w396551 y hy) ?_ (norm_nonneg _) w053627
    calc ‖w302613 φ y (α y)‖ ≤ ‖fderiv ℝ φ y‖ * ‖α y‖ := (w537204.first.bound n φ y (α y) 0).1
      _ ≤ w303567 * (1 + Q y) := mul_le_mul (w471488 y hy) (w350689 y) (norm_nonneg _) w809222
  have w568827 : Integrable (fun y => ∑ j, α y j * v809484 θ y (w984732 j)) := by
    refine Integrable.congr ?_ (Eventually.of_forall fun y => (hS y).symm)
    refine w308377 (R := R) (C := w824431) Q hQ _
      (w754383 (v809484 θ) (w774235 θ (w794449.continuous_fderiv (by simp))) hα.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, w821169]) (fun y hy => ?_)
    exact (w287609 θ y (α y)).trans (mul_le_mul (w624178 y hy) (w350689 y) (norm_nonneg _) w963490)
  have w153396 : ∀ y, ((Real.exp (φ y) : ℂ) * b y + w302613 φ y (α y)) * θ y =
      b y * (((Real.exp (φ y) : ℝ) : ℂ) * θ y) + θ y * w302613 φ y (α y) := fun y => by ring
  rw [integral_congr_ae (Eventually.of_forall w153396), integral_add hI1 hI2, h1,
    integral_congr_ae (Eventually.of_forall w167635)]
  rw [integral_add w568827 hI2]
  ring

end w677334

namespace w677334

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open w772194 (v506607 w142498 w292380 v809484 w117638 w984732 w553128)

theorem v044035 : w264612 := by
  intro w537204 hW n φ τ α b γ R hφ hτ w551961 hα hb hγ hR w311129 w710622 w157548
  have w683209 := hα.aestronglyMeasurable
  have w367314 := hb.aestronglyMeasurable
  have w229893 : Integrable (fun y => ‖α y‖ ^ 2) := (memLp_two_iff_integrable_sq_norm w683209).1 hα
  have w521748 : Integrable (fun y => ‖b y‖ ^ 2) := (memLp_two_iff_integrable_sq_norm w367314).1 hb
  have w584385 : Integrable (fun y => ∑ j, ∑ k, ‖γ j k y‖ ^ 2) :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      (memLp_two_iff_integrable_sq_norm (hγ j k).aestronglyMeasurable).1 (hγ j k)
  set Q : v506607 n → ℝ := fun y => ‖α y‖ ^ 2 + ‖b y‖ ^ 2 + ∑ j, ∑ k, ‖γ j k y‖ ^ 2 with w880091
  have hQ : Integrable Q := (w229893.add w521748).add w584385
  have w782111 : ∀ y, 0 ≤ ∑ j, ∑ k, ‖γ j k y‖ ^ 2 := fun y =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hA : ∀ y, ‖α y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖b y‖; have := w782111 y; simp only [w880091]; linarith
  have hB : ∀ y, ‖b y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖α y‖; have := w782111 y; simp only [w880091]; linarith
  have hG : ∀ y, ∑ j, ∑ k, ‖γ j k y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖α y‖; have := sq_nonneg ‖b y‖; simp only [w880091]; linarith
  have hAB : ∀ y, ‖b y‖ * ‖α y‖ ≤ 1 + Q y := fun y => by
    have := w782111 y; simp only [w880091]; nlinarith [sq_nonneg (‖α y‖ - ‖b y‖)]
  have hφ2 := w186218 φ hφ
  have hτ2 := w186218 τ hτ
  have hPc : Continuous (fun y => Real.exp (-φ y)) := Real.continuous_exp.comp hφ.continuous.neg
  have w131366 : Continuous (fun y => Real.exp (φ y)) := Real.continuous_exp.comp hφ.continuous
  obtain ⟨c1, hc1, w780043⟩ := w675446 R _ hφ2
  obtain ⟨c2, w009678, w730691⟩ := w675446 R _ hτ2
  obtain ⟨w915672, hc3, w090149⟩ := w675446 R _ (hτ.continuous_fderiv (by simp))
  obtain ⟨w905775, w148024, w052456⟩ := w675446 R _ hτ.continuous
  obtain ⟨w383179, w377287, w150789⟩ := w675446 R _ w131366
  obtain ⟨w550517, w833170, w427025⟩ := w675446 R _ hPc
  have w843468 : ∀ y, ‖y‖ ≤ R → |τ y| ≤ w905775 := fun y hy => by
    have := w052456 y hy; rwa [Real.norm_eq_abs] at this
  have hPb : ∀ y, ‖y‖ ≤ R → Real.exp (-φ y) ≤ w550517 := fun y hy => by
    have := w427025 y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
  have w148147 : ∀ y, ‖y‖ ≤ R → Real.exp (φ y) ≤ w383179 := fun y hy => by
    have := w150789 y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
  have w836084 : ∀ y, ‖y‖ ≤ R → |w292380 φ y (α y)| ≤ c1 * ‖α y‖ ^ 2 := fun y hy =>
    (w537204.second.w048799 n φ φ y (α y)).1.trans
      (mul_le_mul_of_nonneg_right (w780043 y hy) (sq_nonneg _))
  have hMb : ∀ y, ‖y‖ ≤ R → |w292380 τ y (α y)| ≤ c2 * ‖α y‖ ^ 2 := fun y hy =>
    (w537204.second.w048799 n τ τ y (α y)).1.trans
      (mul_le_mul_of_nonneg_right (w730691 y hy) (sq_nonneg _))
  have w877478 : ∀ y, ‖y‖ ≤ R → ‖w302613 τ y (α y)‖ ≤ w915672 * ‖α y‖ := fun y hy =>
    (w537204.first.bound n τ y (α y) 0).1.trans
      (mul_le_mul_of_nonneg_right (w090149 y hy) (norm_nonneg _))
  have w169742 := w754383 (w292380 φ) (w541419 φ hφ2) w683209
  have w426712 := w754383 (w292380 τ) (w541419 τ hτ2) w683209
  have hrm := w754383 (w302613 τ)
    (w774235 _ ((w767320 τ hτ).continuous_fderiv (by simp))) w683209
  have w674330 : Integrable (fun y => τ y * w292380 φ y (α y) * Real.exp (-φ y)) := by
    refine w308377 (R := R) (C := w905775 * c1 * w550517) Q hQ _
      ((hτ.continuous.aestronglyMeasurable.mul w169742).mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, w620516]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |τ y| * |w292380 φ y (α y)| * Real.exp (-φ y) ≤ w905775 * (c1 * ‖α y‖ ^ 2) * w550517 :=
          mul_le_mul (mul_le_mul (w843468 y hy) (w836084 y hy) (abs_nonneg _) w148024) (hPb y hy)
            (Real.exp_pos _).le (mul_nonneg w148024 (mul_nonneg hc1 (sq_nonneg _)))
      _ = w905775 * c1 * w550517 * ‖α y‖ ^ 2 := by ring
      _ ≤ w905775 * c1 * w550517 * (1 + Q y) :=
          mul_le_mul_of_nonneg_left (hA y) (mul_nonneg (mul_nonneg w148024 hc1) w833170)
  have w399631 : Integrable (fun y => w292380 τ y (α y) * Real.exp (-φ y)) := by
    refine w308377 (R := R) (C := c2 * w550517) Q hQ _ (w426712.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, w620516]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |w292380 τ y (α y)| * Real.exp (-φ y) ≤ (c2 * ‖α y‖ ^ 2) * w550517 :=
          mul_le_mul (hMb y hy) (hPb y hy) (Real.exp_pos _).le (mul_nonneg w009678 (sq_nonneg _))
      _ = c2 * w550517 * ‖α y‖ ^ 2 := by ring
      _ ≤ c2 * w550517 * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg w009678 w833170)
  have w514551 : Integrable (fun y => τ y * ‖b y‖ ^ 2 * Real.exp (φ y)) := by
    refine w308377 (R := R) (C := w905775 * w383179) Q hQ _
      ((hτ.continuous.aestronglyMeasurable.mul (w367314.norm.pow 2)).mul w131366.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (sq_nonneg ‖b y‖)]
    calc |τ y| * ‖b y‖ ^ 2 * Real.exp (φ y) ≤ w905775 * ‖b y‖ ^ 2 * w383179 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (w843468 y hy) (sq_nonneg _)) (w148147 y hy)
            (Real.exp_pos _).le (mul_nonneg w148024 (sq_nonneg _))
      _ = w905775 * w383179 * ‖b y‖ ^ 2 := by ring
      _ ≤ w905775 * w383179 * (1 + Q y) := mul_le_mul_of_nonneg_left (hB y) (mul_nonneg w148024 w377287)
  have w532452 : Integrable (fun y => (b y * conj (w302613 τ y (α y))).re) := by
    refine w308377 (R := R) (C := w915672) Q hQ _
      (Complex.continuous_re.comp_aestronglyMeasurable
        (w367314.mul (Complex.continuous_conj.comp_aestronglyMeasurable hrm)))
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs]
    calc |(b y * conj (w302613 τ y (α y))).re| ≤ ‖b y * conj (w302613 τ y (α y))‖ :=
          Complex.abs_re_le_norm _
      _ = ‖b y‖ * ‖w302613 τ y (α y)‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ ‖b y‖ * (w915672 * ‖α y‖) := mul_le_mul_of_nonneg_left (w877478 y hy) (norm_nonneg _)
      _ = w915672 * (‖b y‖ * ‖α y‖) := by ring
      _ ≤ w915672 * (1 + Q y) := mul_le_mul_of_nonneg_left (hAB y) hc3
  have w760360 : Integrable (fun y => w292380 φ y (α y) * Real.exp (-φ y)) := by
    refine w308377 (R := R) (C := c1 * w550517) Q hQ _ (w169742.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, w620516]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |w292380 φ y (α y)| * Real.exp (-φ y) ≤ (c1 * ‖α y‖ ^ 2) * w550517 :=
          mul_le_mul (w836084 y hy) (hPb y hy) (Real.exp_pos _).le (mul_nonneg hc1 (sq_nonneg _))
      _ = c1 * w550517 * ‖α y‖ ^ 2 := by ring
      _ ≤ c1 * w550517 * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg hc1 w833170)
  have w852352 : Integrable (fun y => ‖b y‖ ^ 2 * Real.exp (φ y)) := by
    refine w308377 (R := R) (C := w383179) Q hQ _
      ((w367314.norm.pow 2).mul w131366.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg ‖b y‖)]
    calc ‖b y‖ ^ 2 * Real.exp (φ y) ≤ (1 + Q y) * w383179 :=
          mul_le_mul (hB y) (w148147 y hy) (Real.exp_pos _).le (by linarith [hB y, sq_nonneg ‖b y‖])
      _ = w383179 * (1 + Q y) := by ring
  have w771264 : Integrable (fun y => (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 * Real.exp (-φ y)) := by
    refine w308377 (R := R) (C := w550517) Q hQ _
      ((w584385.div_const 2).aestronglyMeasurable.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.2]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (w782111 y) zero_le_two)
      (Real.exp_pos _).le)]
    nlinarith [mul_le_mul_of_nonneg_left (hPb y hy) (w782111 y),
      mul_le_mul_of_nonneg_right (hG y) w833170, Real.exp_pos (-φ y), w782111 y]
  set D : v506607 n → ℝ := fun y => w316019 τ φ y (α y) (b y) with w134855
  set Y : v506607 n → ℝ := fun y => w292380 φ y (α y) * Real.exp (-φ y) - ‖b y‖ ^ 2 * Real.exp (φ y) -
    (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 * Real.exp (-φ y) with w850221
  have w793388 : Integrable D := by
    refine (((w674330.sub w399631).sub w514551).sub (w532452.const_mul 2)).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, w134855, w316019]
    ring
  have w413901 : Integrable Y := ((w760360.sub w852352).sub w771264).congr (Eventually.of_forall fun y => rfl)
  have w840696 : Continuous (fun p : v506607 n × v506607 n => w302613 φ p.1 p.2) :=
    w774235 _ ((w767320 φ hφ).continuous_fderiv (by simp))
  obtain ⟨w548892, w704080, w866927⟩ := w675446 R _ (hφ.continuous_fderiv (by simp))
  set β : v506607 n → ℂ := fun y => ((Real.exp (φ y) : ℝ) : ℂ) * b y + w302613 φ y (α y) with w499597
  have hβ : MemLp β 2 := by
    have h1 : MemLp (fun y => ((Real.exp (φ y) : ℝ) : ℂ) * b y) 2 :=
      w728179 (R := R) (C := w383179) b hb _
        ((Complex.continuous_ofReal.comp w131366).aestronglyMeasurable.mul w367314)
        (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (w148147 y hy) (norm_nonneg _))
    have h2 : MemLp (fun y => w302613 φ y (α y)) 2 :=
      w728179 (R := R) (C := w548892) α hα _ (w754383 (w302613 φ) w840696 w683209)
        (fun y hy => by simp [(hR y hy).1, w302613, w821169])
        (fun y hy => (w537204.first.bound n φ y (α y) 0).1.trans
          (mul_le_mul_of_nonneg_right (w866927 y hy) (norm_nonneg _)))
    exact h1.add h2
  have hα' : ∀ j, MemLp (fun y => α y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' hα
  have hsupp : ∀ y, R < ‖y‖ → β y = 0 ∧ ∀ j, α y j = 0 ∧ ∀ k, γ j k y = 0 := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := hR y hy
    exact ⟨by simp [w499597, h1, h2, w302613, w821169], fun j => ⟨by simp [h1], fun k => h3 j k⟩⟩
  have w492371 : ∀ θ, w553128 univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α y j * v809484 θ y (w984732 j) ∧
      ∀ j k, ∫ y, γ j k y * θ y =
        -∫ y, (α y k * w117638 θ y (w984732 j) - α y j * w117638 θ y (w984732 k)) := by
    intro θ hθ
    refine ⟨w599148 w537204 φ α b θ R hφ hα hb (fun y hy => ⟨(hR y hy).1, (hR y hy).2.1⟩) w157548 hθ,
      fun j k => ?_⟩
    have h := w710622 θ hθ j k
    rw [Measure.restrict_univ] at h
    exact h
  have step : ∀ ε > (0 : ℝ), ∫ y, D y ≤ -(ε * ∫ y, Y y) := by
    intro ε hε
    have hpos : ∀ z, 0 < τ z + ε := fun z => by linarith [w551961 z]
    obtain ⟨ψ, w712321⟩ : ∃ ψ : v506607 n → ℝ, ψ = fun z => φ z - Real.log (τ z + ε) := ⟨_, rfl⟩
    have hψ : ContDiff ℝ ∞ ψ := by
      rw [w712321]; exact hφ.sub ((hτ.add contDiff_const).log fun z => (hpos z).ne')
    set fL : v506607 n → ℝ := fun y => w292380 ψ y (α y) * Real.exp (-ψ y) with w239990
    set w971688 : v506607 n → ℝ := fun y => (‖β y - ∑ j, v809484 (fun z => (ψ z : ℂ)) y (w984732 j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-ψ y) with w192365
    have w445303 : ∫ y, fL y ≤ ∫ y, w971688 y := hW n ψ (fun j y => α y j) β γ R hψ hα' hβ hγ hsupp w492371
    have w167635 : ∀ y, fL y - w971688 y = D y + ε * Y y := by
      intro y
      have hsum : ∑ j, v809484 (fun z => (ψ z : ℂ)) y (w984732 j) * α y j =
          v809484 (fun z => (ψ z : ℂ)) y (α y) := by
        rw [(w537204.first.coords n _ y (α y)).1]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have w354342 : Real.exp (-ψ y) = (τ y + ε) * Real.exp (-φ y) := by
        rw [w712321, show -(φ y - Real.log (τ y + ε)) = Real.log (τ y + ε) + -φ y by ring,
          Real.exp_add, Real.exp_log (hpos y)]
      have w450383 : v809484 (fun z => (ψ z : ℂ)) y (α y) =
          w302613 φ y (α y) - (((τ y + ε)⁻¹ : ℝ) : ℂ) * w302613 τ y (α y) := by
        rw [w712321]; exact w647887 w537204 φ τ ε hφ hτ hpos y (α y)
      have w052155 : w292380 ψ y (α y) = w292380 φ y (α y) - ((τ y + ε)⁻¹ * w292380 τ y (α y) +
          -((τ y + ε) ^ 2)⁻¹ * ‖w302613 τ y (α y)‖ ^ 2) := by
        rw [w712321]; exact w276341 w537204 φ τ ε hφ hτ hpos y (α y)
      have w185832 : β y - (w302613 φ y (α y) - (((τ y + ε)⁻¹ : ℝ) : ℂ) * w302613 τ y (α y)) =
          ((Real.exp (φ y) : ℝ) : ℂ) * b y + (((τ y + ε)⁻¹ : ℝ) : ℂ) * w302613 τ y (α y) := by
        simp only [w499597]; ring
      have hPQ : Real.exp (-φ y) * Real.exp (φ y) = 1 := by rw [← Real.exp_add]; simp
      have hΓ : τ y * (∑ j, ∑ k, ‖γ j k y‖ ^ 2) = 0 := by
        by_cases h : τ y = 0
        · rw [h, zero_mul]
        · simp [w311129 y h]
      simp only [w239990, w192365]
      rw [hsum, w450383, w185832, w052155, w354342]
      exact v784864 (τ y) ε (w292380 φ y (α y)) (w292380 τ y (α y)) (Real.exp (-φ y)) (Real.exp (φ y))
        (∑ j, ∑ k, ‖γ j k y‖ ^ 2) (b y) (w302613 τ y (α y)) (hpos y).ne' hPQ hΓ
    have w100110 := w186218 ψ hψ
    have w363611 : Continuous (fun y => Real.exp (-ψ y)) := Real.continuous_exp.comp hψ.continuous.neg
    obtain ⟨d1, w110546, w850461⟩ := w675446 R _ w100110
    obtain ⟨d2, w469865, w973044⟩ := w675446 R _ w363611
    have w524057 : Integrable fL := by
      refine w308377 (R := R) (C := d1 * d2) Q hQ _
        ((w754383 (w292380 ψ) (w541419 ψ w100110) w683209).mul w363611.aestronglyMeasurable)
        (fun y hy => by simp [w239990, (hR y hy).1, w620516]) (fun y hy => ?_)
      simp only [w239990]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |w292380 ψ y (α y)| ≤ d1 * ‖α y‖ ^ 2 := (w537204.second.w048799 n ψ ψ y (α y)).1.trans
        (mul_le_mul_of_nonneg_right (w850461 y hy) (sq_nonneg _))
      have h2 : Real.exp (-ψ y) ≤ d2 := by
        have := w973044 y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
      calc |w292380 ψ y (α y)| * Real.exp (-ψ y) ≤ (d1 * ‖α y‖ ^ 2) * d2 :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg w110546 (sq_nonneg _))
        _ = d1 * d2 * ‖α y‖ ^ 2 := by ring
        _ ≤ d1 * d2 * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg w110546 w469865)
    have hfR : Integrable w971688 := by
      refine (w524057.sub (w793388.add (w413901.const_mul ε))).congr (Eventually.of_forall fun y => ?_)
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith [w167635 y]
    have e1 : ∫ y, D y = ∫ y, ((fL y - w971688 y) - ε * Y y) :=
      integral_congr_ae (Eventually.of_forall fun y => by simp only; linarith [w167635 y])
    have e2 := integral_sub (w524057.sub hfR) (w413901.const_mul ε)
    have w694113 := integral_sub w524057 hfR
    try simp only [Pi.sub_apply] at e2
    rw [e1, e2, w694113, integral_const_mul]
    linarith
  refine ⟨w793388, ?_⟩
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hq : 0 < |∫ y, Y y| + 1 := by positivity
  have h1 := step (δ / (|∫ y, Y y| + 1)) (by positivity)
  have h2 : -(δ / (|∫ y, Y y| + 1) * ∫ y, Y y) ≤ δ := by
    rw [div_mul_eq_mul_div, ← neg_div, div_le_iff₀ hq]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (∫ y, Y y)) hδ.le]
  linarith

end w677334

theorem w677334 : w264612 := by
  exact w677334.v044035

end w439130.w705092.v651840
