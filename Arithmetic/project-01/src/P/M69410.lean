import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w439130.w772194.w285322.w650819

open w439130.w772194

variable {f g : ℂ → ℂ} {z : ℂ}

private lemma w211438 (f : ℂ → ℂ) (z : ℂ) : w117638 f z 1 = (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2 := by
  simp [w117638]

private lemma w912646 (f : ℂ → ℂ) (z : ℂ) : v809484 f z 1 = (fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2 := by
  simp [v809484]

private lemma w207628 {L : ℂ →L[ℝ] ℂ} (h : HasFDerivAt f L z) : w117638 f z 1 = (L 1 + I * L I) / 2 := by
  rw [w211438, h.fderiv]

private lemma w069676 {L : ℂ →L[ℝ] ℂ} (h : HasFDerivAt f L z) : v809484 f z 1 = (L 1 - I * L I) / 2 := by
  rw [w912646, h.fderiv]

private lemma w548956 (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    w117638 (fun t => f t * g t) z 1 = w117638 f z 1 * g z + f z * w117638 g z 1 := by
  rw [w207628 (f := fun t => f t * g t) (hf.hasFDerivAt.mul hg.hasFDerivAt), w211438, w211438]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma w611181 (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    w117638 (fun t => f t - g t) z 1 = w117638 f z 1 - w117638 g z 1 := by
  rw [w207628 (f := fun t => f t - g t) (hf.hasFDerivAt.sub hg.hasFDerivAt), w211438, w211438]
  simp only [sub_apply]
  ring

private lemma w203328 (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    v809484 (fun t => f t - g t) z 1 = v809484 f z 1 - v809484 g z 1 := by
  rw [w069676 (f := fun t => f t - g t) (hf.hasFDerivAt.sub hg.hasFDerivAt), w912646, w912646]
  simp only [sub_apply]
  ring

private lemma w992936 (f : ℂ → ℂ) (z : ℂ) : w117638 (fun t => star (f t)) z 1 = star (v809484 f z 1) := by
  simp only [w211438, w912646, fderiv_star]
  simp

private lemma w068406 (f : ℂ → ℂ) (z : ℂ) : v809484 (fun t => star (f t)) z 1 = star (w117638 f z 1) := by
  simp only [w211438, w912646, fderiv_star]
  simp
  ring

private lemma w918710 (h : DifferentiableAt ℂ f z) (v : ℂ) : fderiv ℝ f z v = v * deriv f z := by
  rw [(h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp

private lemma w699681 (c : ℂ) : I * (I * c) = -c := by
  rw [← mul_assoc, I_mul_I]; ring

private lemma w877760 (h : DifferentiableAt ℂ f z) : w117638 f z 1 = 0 := by
  rw [w211438, w918710 h, w918710 h, w699681]
  ring

private lemma w914154 (h : DifferentiableAt ℂ f z) : v809484 f z 1 = deriv f z := by
  rw [w912646, w918710 h, w918710 h, w699681]
  ring

private lemma w448306 (h : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (fun t => w117638 f t 1) z := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) z := h.fderiv_right (m := 1) (by norm_num)
  simp only [w117638]
  exact ((hc.clm_apply contDiffAt_const).add (contDiffAt_const.mul (hc.clm_apply contDiffAt_const))).div_const 2

private lemma w449519 (h : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (fun t => v809484 f t 1) z := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) z := h.fderiv_right (m := 1) (by norm_num)
  simp only [v809484]
  exact ((hc.clm_apply contDiffAt_const).sub (contDiffAt_const.mul (hc.clm_apply contDiffAt_const))).div_const 2

private lemma w933581 (h : ContDiffAt ℝ 1 f z) : ContinuousAt (fun t => w117638 f t 1) z := by
  have hc : ContinuousAt (fderiv ℝ f) z := (h.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [w117638]
  exact ((hc.clm_apply continuousAt_const).add (continuousAt_const.mul (hc.clm_apply continuousAt_const))).div_const 2

private lemma w369113 (h : ContDiffAt ℝ 1 f z) : ContinuousAt (fun t => v809484 f t 1) z := by
  have hc : ContinuousAt (fderiv ℝ f) z := (h.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [v809484]
  exact ((hc.clm_apply continuousAt_const).sub (continuousAt_const.mul (hc.clm_apply continuousAt_const))).div_const 2

private lemma w204130 {n : WithTop ℕ∞} (h : ContDiffAt ℝ n f z) : ContDiffAt ℝ n (fun t => star (f t)) z :=
  ((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp z h

private lemma w518562 (h : ContDiffAt ℝ 2 f z) :
    w117638 (fun t => v809484 f t 1) z 1 = v809484 (fun t => w117638 f t 1) z 1 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs : IsSymmSndFDerivAt ℝ f z := h.isSymmSndFDerivAt (by simp)
  have key : ∀ u, HasFDerivAt (fun t => fderiv ℝ f t u) ((fderiv ℝ (fderiv ℝ f) z).flip u) z := fun u => by
    simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const u z)
  have e1 : (fun t => v809484 f t 1) = fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 - I * fderiv ℝ f t I) := by
    funext t; rw [w912646]; ring
  have e2 : (fun t => w117638 f t 1) = fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 + I * fderiv ℝ f t I) := by
    funext t; rw [w211438]; ring
  rw [e1, e2, w207628 (f := fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 - I * fderiv ℝ f t I))
      (((key 1).sub ((key I).const_mul I)).const_mul (1 / 2 : ℂ)),
    w069676 (f := fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 + I * fderiv ℝ f t I))
      (((key 1).add ((key I).const_mul I)).const_mul (1 / 2 : ℂ))]
  simp only [smul_apply, sub_apply, add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [hs I 1]
  ring

private lemma w312527 {h : ℂ → ℂ} (hh : ∀ z ∈ sphere (0 : ℂ) 1, h z = 0) :
    Real.circleAverage h 0 1 = 0 := by
  have : ∀ θ, h (circleMap 0 1 θ) = 0 := fun θ => hh _ (by simp)
  simp [Real.circleAverage, this]

private lemma w609836 {E : Type} [NormedAddCommGroup E] {h : ℂ → E}
    (hc : ∀ z ∈ closedBall (0 : ℂ) 1, ContinuousAt h z) : IntegrableOn h (ball 0 1) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    (fun z hz => (hc z hz).continuousWithinAt)).mono_set ball_subset_closedBall

private lemma w341923 (u v c m ω : ℂ) :
    ‖u‖ ^ 2 ≤ ‖v + star c‖ ^ 2 +
      ((m * star ω + u * star u) - (v * star v + ω * star m) - v * (2 * c)).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  norm_num
  nlinarith [sq_nonneg c.re, sq_nonneg c.im]

theorem w196562 (hG : w010338) (P a b : ℂ → ℂ)
    (hP : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 P z)
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (w888126 : ∀ z ∈ sphere (0 : ℂ) 1, P z = a z + star (b z)) :
    ∫ z in ball (0 : ℂ) 1, ‖v809484 P z 1 - deriv a z‖ ^ 2 ≤ ∫ z in ball (0 : ℂ) 1, ‖w117638 P z 1‖ ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ → ℂ, w = fun t => P t - a t - star (b t) := ⟨_, rfl⟩
  obtain ⟨G, w779249⟩ : ∃ G : ℂ → ℂ, G = fun t =>
      v809484 w t 1 * star (w t) - w t * star (w117638 w t 1) - w t * (2 * deriv b t) := ⟨_, rfl⟩
  have w158765 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 a z := fun z hz =>
    ((ha z hz).contDiffAt).restrict_scalars ℝ
  have hb2 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 b z := fun z hz =>
    ((hb z hz).contDiffAt).restrict_scalars ℝ
  have w503105 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 w z := fun z hz => by
    rw [hw]; exact ((hP z hz).sub (w158765 z hz)).sub (w204130 (hb2 z hz))
  have hb' : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun t => 2 * deriv b t) z := fun z hz =>
    analyticAt_const.mul (hb z hz).deriv
  have w469865 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 (fun t => 2 * deriv b t) z := fun z hz =>
    ((hb' z hz).contDiffAt).restrict_scalars ℝ
  have w417284 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 G z := fun z hz => by
    have h1 := w449519 (w503105 z hz)
    have h2 := w448306 (w503105 z hz)
    have h3 : ContDiffAt ℝ 1 w z := (w503105 z hz).of_le (by norm_num)
    rw [w779249]
    exact ((h1.mul (w204130 h3)).sub (h3.mul (w204130 h2))).sub (h3.mul (w469865 z hz))
  have key : ∀ z ∈ ball (0 : ℂ) 1, ‖v809484 P z 1 - deriv a z‖ ^ 2 ≤ ‖w117638 P z 1‖ ^ 2 + (w117638 G z 1).re := by
    intro z hz'
    have hz := ball_subset_closedBall hz'
    have w237790 : DifferentiableAt ℝ P z := (hP z hz).differentiableAt (by norm_num)
    have w015032 : DifferentiableAt ℂ a z := (ha z hz).differentiableAt
    have w271599 : DifferentiableAt ℂ b z := (hb z hz).differentiableAt
    have w126856 : DifferentiableAt ℝ a z := w015032.restrictScalars ℝ
    have w851329 : DifferentiableAt ℝ (fun t => star (b t)) z :=
      (w204130 (hb2 z hz)).differentiableAt (by norm_num)
    have w080424 : DifferentiableAt ℝ w z := (w503105 z hz).differentiableAt (by norm_num)
    have D1 : DifferentiableAt ℝ (fun t => v809484 w t 1) z :=
      (w449519 (w503105 z hz)).differentiableAt (by norm_num)
    have w317635 : DifferentiableAt ℝ (fun t => star (w t)) z :=
      (w204130 (w503105 z hz)).differentiableAt (by norm_num)
    have w833002 : DifferentiableAt ℝ (fun t => star (w117638 w t 1)) z :=
      (w204130 (w448306 (w503105 z hz))).differentiableAt (by norm_num)
    have w116641 : DifferentiableAt ℂ (fun t => 2 * deriv b t) z := (hb' z hz).differentiableAt
    have w465880 : DifferentiableAt ℝ (fun t => 2 * deriv b t) z := w116641.restrictScalars ℝ
    have w727804 : v809484 w z 1 = v809484 P z 1 - deriv a z := by
      rw [hw, w203328 (f := fun t => P t - a t) (g := fun t => star (b t)) (w237790.sub w126856) w851329,
        w203328 w237790 w126856, w914154 w015032, w068406, w877760 w271599, star_zero, sub_zero]
    have w522444 : w117638 w z 1 = w117638 P z 1 - star (deriv b z) := by
      rw [hw, w611181 (f := fun t => P t - a t) (g := fun t => star (b t)) (w237790.sub w126856) w851329,
        w611181 w237790 w126856, w877760 w015032, w992936, w914154 w271599, sub_zero]
    have w382075 : w117638 G z 1 = (w117638 (fun t => v809484 w t 1) z 1 * star (w z) + v809484 w z 1 * star (v809484 w z 1)) -
        (w117638 w z 1 * star (w117638 w z 1) + w z * star (v809484 (fun t => w117638 w t 1) z 1)) -
        w117638 w z 1 * (2 * deriv b z) := by
      rw [w779249, w611181 (f := fun t => v809484 w t 1 * star (w t) - w t * star (w117638 w t 1))
          (g := fun t => w t * (2 * deriv b t)) ((D1.mul w317635).sub (w080424.mul w833002)) (w080424.mul w465880),
        w611181 (f := fun t => v809484 w t 1 * star (w t)) (g := fun t => w t * star (w117638 w t 1))
          (D1.mul w317635) (w080424.mul w833002),
        w548956 D1 w317635, w548956 w080424 w833002, w548956 w080424 w465880, w992936, w992936, w877760 w116641]
      ring
    rw [w518562 (w503105 z hz)] at w382075
    have hP' : w117638 P z 1 = w117638 w z 1 + star (deriv b z) := by rw [w522444]; ring
    rw [w382075, ← w727804, hP']
    exact w341923 _ _ _ _ _
  have w945463 : ∀ z ∈ sphere (0 : ℂ) 1, w z = 0 := fun z hz => by
    rw [hw]; simp [w888126 z hz]
  have w130404 : Real.circleAverage (fun z => G z * z) 0 1 = 0 :=
    w312527 fun z hz => by rw [w779249]; simp [w945463 z hz]
  have w674330 : IntegrableOn (fun z => ‖v809484 P z 1 - deriv a z‖ ^ 2) (ball 0 1) := w609836 fun z hz =>
    ((w369113 ((hP z hz).of_le (by norm_num))).sub (ha z hz).deriv.continuousAt).norm.pow 2
  have w399631 : IntegrableOn (fun z => ‖w117638 P z 1‖ ^ 2) (ball 0 1) := w609836 fun z hz =>
    (w933581 ((hP z hz).of_le (by norm_num))).norm.pow 2
  have w514551 : IntegrableOn (fun z => w117638 G z 1) (ball 0 1) := w609836 fun z hz =>
    w933581 (w417284 z hz)
  have w532452 : IntegrableOn (fun z => (w117638 G z 1).re) (ball 0 1) := w609836 fun z hz =>
    Complex.continuous_re.continuousAt.comp (w933581 (w417284 z hz))
  have w795422 := integral_re (𝕜 := ℂ) w514551
  simp only [RCLike.re_to_complex] at w795422
  calc ∫ z in ball (0 : ℂ) 1, ‖v809484 P z 1 - deriv a z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, (‖w117638 P z 1‖ ^ 2 + (w117638 G z 1).re) :=
        setIntegral_mono_on w674330 (w399631.add w532452) measurableSet_ball key
    _ = ∫ z in ball (0 : ℂ) 1, ‖w117638 P z 1‖ ^ 2 := by
        rw [integral_add w399631 w532452, w795422, hG.2 G w417284, w130404]
        simp

end w439130.w772194.w285322.w650819
