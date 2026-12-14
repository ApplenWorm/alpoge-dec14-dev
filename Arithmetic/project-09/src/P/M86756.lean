import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w439130.w772194.w285322.w479331

open w439130.w772194

variable {N : ℕ}

theorem w584023 {y : v506607 N} (hy : y ≠ 0) : 0 < w142498 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

theorem w069511 : ContDiff ℝ 2 (w142498 : v506607 N → ℝ) := by
  unfold w142498
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem w732397 {Y W : ℂ → v506607 N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z)
    (hW : ContDiffAt ℝ 2 W z) : ContDiffAt ℝ 2 (fun t => star (Y t) ⬝ᵥ W t) z := by
  simp only [dotProduct]
  refine ContDiffAt.sum fun i _ => ?_
  have h1 : ContDiffAt ℝ 2 (fun t => Y t i) z := (contDiff_apply ℝ ℂ i).contDiffAt.comp z hY
  have h2 : ContDiffAt ℝ 2 (fun t => W t i) z := (contDiff_apply ℝ ℂ i).contDiffAt.comp z hW
  have h3 : ContDiffAt ℝ 2 (fun t => starRingEnd ℂ (Y t i)) z :=
    conjCLE.contDiff.contDiffAt.comp z h1
  exact h3.mul h2

theorem w322086 {Y W : ℂ → v506607 N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z)
    (hW : ContDiffAt ℝ 2 W z) (h0 : Y z ≠ 0) : ContDiffAt ℝ 2 (fun t => w189011 (Y t) (W t)) z := by
  unfold w189011
  have w594193 : ContDiffAt ℝ 2 (fun t => w142498 (Y t)) z := w069511.contDiffAt.comp z hY
  have w390048 : ContDiffAt ℝ 2 (fun t => w142498 (W t)) z := w069511.contDiffAt.comp z hW
  have hd : ContDiffAt ℝ 2 (fun t => ‖star (Y t) ⬝ᵥ W t‖ ^ 2) z :=
    (contDiff_norm_sq ℝ).contDiffAt.comp z (w732397 hY hW)
  exact ((w594193.mul w390048).sub hd).div (w594193.pow 2) (pow_ne_zero 2 (w584023 h0).ne')

theorem w171340 {Y : ℂ → v506607 N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z) (h0 : Y z ≠ 0) :
    ContDiffAt ℝ 2 (fun t => Real.log (w142498 (Y t))) z :=
  (w069511.contDiffAt.comp z hY).log (w584023 h0).ne'

theorem w106344 {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun t => (f t : ℂ)) z v = (fderiv ℝ f z v : ℂ) := by
  have h := (ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [show (fun t => (f t : ℂ)) = ofRealCLM ∘ f from rfl, h]
  simp

theorem w179041 {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    w117638 (fun t => (f t : ℂ)) z 1 = starRingEnd ℂ (v809484 (fun t => (f t : ℂ)) z 1) := by
  simp only [w117638, v809484, w106344 hf, smul_eq_mul, mul_one, map_div₀, map_sub, map_mul,
    conj_ofReal, conj_I, map_ofNat]
  ring


theorem w231690 {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    w117638 (fun t => v809484 (fun s => (f s : ℂ)) t 1) z 1 = (w292380 f z 1 : ℂ) := by
  have w000881 : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f t :=
    (hf.eventually (by simp)).mono fun t ht => ht.differentiableAt (by simp)
  have heq : (fun t => v809484 (fun s => (f s : ℂ)) t 1) =ᶠ[𝓝 z]
      fun t => (2⁻¹ : ℂ) * (((fderiv ℝ f t 1 : ℝ) : ℂ) - I * ((fderiv ℝ f t I : ℝ) : ℂ)) := by
    filter_upwards [w000881] with t ht
    simp only [v809484, w106344 ht, smul_eq_mul, mul_one]
    ring
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hA : ∀ w : ℂ, HasFDerivAt (fun t => ((fderiv ℝ f t w : ℝ) : ℂ))
      (ofRealCLM.comp ((fderiv ℝ f z).comp (0 : ℂ →L[ℝ] ℂ) + (fderiv ℝ (fderiv ℝ f) z).flip w)) z :=
    fun w => ofRealCLM.hasFDerivAt.comp z (hD.clm_apply (hasFDerivAt_const w z))
  have hB : HasFDerivAt (fun t => (2⁻¹ : ℂ) * (((fderiv ℝ f t 1 : ℝ) : ℂ) - I * ((fderiv ℝ f t I : ℝ) : ℂ))) _ z :=
    ((hA 1).sub ((hA I).const_mul I)).const_mul (2⁻¹ : ℂ)
  have hsymm := (hf.isSymmSndFDerivAt (by simp)) 1 I
  simp only [w117638, heq.fderiv_eq, hB.fderiv, w292380]
  simp only [FunLike.coe_smul, FunLike.coe_sub, ContinuousLinearMap.coe_comp,
    Function.comp_apply, add_apply, zero_apply, map_zero,
    ContinuousLinearMap.flip_apply, ofRealCLM_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    zero_add, mul_one]
  rw [hsymm]
  push_cast
  linear_combination (-((fderiv ℝ (fderiv ℝ f) z I I : ℝ) : ℂ) / 4) * I_mul_I

theorem w614763 (hL : w566298) (hR : w915377) {X : ℂ → v506607 N} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (h0 : X z ≠ 0) : w292380 (fun t => Real.log (w142498 (X t))) z 1 = w189011 (X z) (deriv X z) := by
  have h2 : ContDiffAt ℝ 2 (fun y : v506607 N => Real.log (w142498 y)) (X z) :=
    w069511.contDiffAt.log (w584023 h0).ne'
  have h := hL.2.1 ℂ (v506607 N) (fun y => Real.log (w142498 y)) X z 1 h2 hX
  rw [show (fun t => Real.log (w142498 (X t))) = (fun y : v506607 N => Real.log (w142498 y)) ∘ X from rfl, h]
  exact ((hR N 0).2 (X z) h0).2 (fderiv ℂ X z 1) |>.1

theorem w369113 {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 1 g z) :
    ContinuousAt (fun t => v809484 g t 1) z := by
  have h := (hg.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [v809484]
  exact ((h.clm_apply continuousAt_const).sub
    (continuousAt_const.mul (h.clm_apply continuousAt_const))).div_const 2

theorem w933581 {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 1 g z) :
    ContinuousAt (fun t => w117638 g t 1) z := by
  have h := (hg.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [w117638]
  exact ((h.clm_apply continuousAt_const).add
    (continuousAt_const.mul (h.clm_apply continuousAt_const))).div_const 2

theorem w449519 {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 2 g z) :
    ContDiffAt ℝ 1 (fun t => v809484 g t 1) z := by
  have h := hg.fderiv_right (m := 1) (by norm_num)
  simp only [v809484]
  exact ((h.clm_apply contDiffAt_const).sub
    (contDiffAt_const.mul (h.clm_apply contDiffAt_const))).div_const 2


theorem w584610 (y : v506607 N) : 0 ≤ w142498 y := Finset.sum_nonneg fun _ _ => by positivity

theorem w846535 {X : ℂ → v506607 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, w142498 (X z) = 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    w142498 (X z) ≤ 1 := by
  set L := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N => ℂ)).symm
  have hn : ∀ t, ‖L (X t)‖ ^ 2 = w142498 (X t) := fun t => by
    rw [EuclideanSpace.norm_sq_eq]
    simp [L, w142498]
  have hd : DiffContOnCl ℂ (fun t => L (X t)) (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact fun t ht => (L.differentiableAt.comp t (hX t ht).differentiableAt).differentiableWithinAt
  have hC : ∀ t ∈ frontier (ball (0 : ℂ) 1), ‖L (X t)‖ ≤ 1 := by
    intro t ht
    rw [frontier_ball (0 : ℂ) one_ne_zero] at ht
    have h1 := hS t ht
    rw [← hn] at h1
    nlinarith [norm_nonneg (L (X t))]
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hC
    (by rwa [closure_ball (0 : ℂ) one_ne_zero])
  rw [← hn]
  nlinarith [norm_nonneg (L (X z))]

theorem w408758 {X : ℂ → v506607 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (w966046 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0) (hS : ∀ z ∈ sphere (0 : ℂ) 1, w142498 (X z) = 1)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : 0 ≤ fderiv ℝ (fun t => Real.log (w142498 (X t))) z z := by
  have w769612 : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  have hmax : IsMaxOn (fun t => Real.log (w142498 (X t))) (closedBall 0 1) z := by
    refine isMaxOn_iff.2 fun t ht => ?_
    rw [hS z hz, Real.log_one]
    exact Real.log_nonpos (w584610 _) (w846535 hX hS ht)
  have hdiff : DifferentiableAt ℝ (fun t => Real.log (w142498 (X t))) z :=
    (w171340 ((hX z w769612).contDiffAt.restrict_scalars ℝ) (w966046 z w769612)).differentiableAt
      (by norm_num)
  have hcone : -z ∈ posTangentConeAt (closedBall (0 : ℂ) 1) z := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [add_neg_cancel]
    exact (convex_closedBall 0 1).segment_subset w769612 (mem_closedBall_self zero_le_one)
  have h := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hdiff.hasFDerivAt.hasFDerivWithinAt hcone
  rw [map_neg] at h
  linarith


theorem w283169 (c : ℝ) {l : ℂ → ℝ} {z : ℂ} (hl : DifferentiableAt ℝ l z) :
    ((c : ℂ) * v809484 (fun t => (l t : ℂ)) z 1 * z).re = c * fderiv ℝ l z z / 2 := by
  have w745081 : z = z.re • (1 : ℂ) + z.im • I := by apply Complex.ext <;> simp
  have hz : fderiv ℝ l z z = z.re * fderiv ℝ l z 1 + z.im * fderiv ℝ l z I := by
    rw [congrArg (fderiv ℝ l z) w745081, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hz]
  simp only [v809484, w106344 hl, smul_eq_mul, mul_one, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  norm_num
  ring

theorem w527233 (hL : w566298) (hG : w010338) (hR : w915377)
    (X V : ℂ → v506607 N) (A : ℝ) (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (w966046 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, w142498 (X z) = 1 ∧ w189011 (X z) (V z) ≤ A) :
    ∫ z in ball (0 : ℂ) 1, 2 * (v809484 (fun t => (w189011 (X t) (V t) : ℂ)) z 1 *
        w117638 (fun t => (Real.log (w142498 (X t)) : ℂ)) z 1).re ≤
      2 * A * (∫ z in ball (0 : ℂ) 1, w189011 (X z) (deriv X z)) -
        2 * ∫ z in ball (0 : ℂ) 1, w189011 (X z) (V z) * w189011 (X z) (deriv X z) := by
  set F : ℂ → ℝ := fun t => w189011 (X t) (V t) with w517647
  set l : ℂ → ℝ := fun t => Real.log (w142498 (X t)) with w004168
  set e : ℂ → ℝ := fun t => w189011 (X t) (deriv X t) with w768611
  set G : ℂ → ℂ := fun t => v809484 (fun s => (l s : ℂ)) t 1 with w281082
  set R : ℂ → ℝ := fun t => (v809484 (fun s => (F s : ℂ)) t 1 * w117638 (fun s => (l s : ℂ)) t 1).re
    with w726349
  have w978978 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 X z :=
    fun z hz => (hX z hz).contDiffAt.restrict_scalars ℝ
  have hVr : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 V z :=
    fun z hz => (hV z hz).contDiffAt.restrict_scalars ℝ
  have w392273 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 F z :=
    fun z hz => w322086 (w978978 z hz) (hVr z hz) (w966046 z hz)
  have w667311 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 l z :=
    fun z hz => w171340 (w978978 z hz) (w966046 z hz)
  have w441559 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 e z :=
    fun z hz => w322086 (w978978 z hz) ((hX z hz).deriv.contDiffAt.restrict_scalars ℝ) (w966046 z hz)
  have w988991 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => (F t : ℂ)) z :=
    fun z hz => ofRealCLM.contDiff.contDiffAt.comp z (w392273 z hz)
  have w741650 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => (l t : ℂ)) z :=
    fun z hz => ofRealCLM.contDiff.contDiffAt.comp z (w667311 z hz)
  have w417284 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 G z := fun z hz => w449519 (w741650 z hz)
  have hg1 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z :=
    fun z hz => (contDiffAt_const.sub ((w988991 z hz).of_le (by norm_num))).mul (w417284 z hz)
  have w167635 : ∀ z ∈ closedBall (0 : ℂ) 1,
      (w117638 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re = (A - F z) * e z - R z := by
    intro z hz
    have hu : HasFDerivAt (fun t => (A : ℂ) - (F t : ℂ)) (-(fderiv ℝ (fun t => (F t : ℂ)) z)) z :=
      ((w988991 z hz).differentiableAt (by norm_num)).hasFDerivAt.const_sub (A : ℂ)
    have w573381 : HasFDerivAt G (fderiv ℝ G z) z := ((w417284 z hz).differentiableAt (by norm_num)).hasFDerivAt
    have w375690 : w117638 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1 =
        ((A : ℂ) - F z) * w117638 G z 1 - G z * w117638 (fun t => (F t : ℂ)) z 1 := by
      have hm : HasFDerivAt (fun t => ((A : ℂ) - (F t : ℂ)) * G t) _ z := hu.mul w573381
      unfold w117638
      rw [hm.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul,
        neg_apply]
      ring
    have w378092 : w117638 G z 1 = (e z : ℂ) := by
      rw [w281082, w231690 (w667311 z hz), w614763 hL hR (hX z hz) (w966046 z hz)]
    have w995398 := w179041 ((w392273 z hz).differentiableAt (by norm_num))
    have w760782 : G z = starRingEnd ℂ (w117638 (fun t => (l t : ℂ)) z 1) := by
      rw [w179041 ((w667311 z hz).differentiableAt (by norm_num)), Complex.conj_conj]
    rw [w375690, w378092, w995398, w760782, ← map_mul]
    simp only [w726349, Complex.sub_re, Complex.conj_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im]
    ring
  have hI : ∀ f : ℂ → ℝ, ContinuousOn f (closedBall 0 1) → IntegrableOn f (ball 0 1) :=
    fun f hf => (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have w682459 : ContinuousOn e (closedBall 0 1) := fun z hz => (w441559 z hz).continuousAt.continuousWithinAt
  have hFc : ContinuousOn F (closedBall 0 1) := fun z hz => (w392273 z hz).continuousAt.continuousWithinAt
  have w797648 : ContinuousOn R (closedBall 0 1) := fun z hz =>
    (Complex.continuous_re.continuousAt.comp ((w369113 ((w988991 z hz).of_le (by norm_num))).mul
      (w933581 ((w741650 z hz).of_le (by norm_num))))).continuousWithinAt
  have hS2 := hG.2 _ hg1
  have hci : CircleIntegrable (fun t => ((A : ℂ) - (F t : ℂ)) * G t * t) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one fun z hz =>
      (((hg1 z (sphere_subset_closedBall hz)).continuousAt).mul continuousAt_id).continuousWithinAt
  have hdc : ContinuousOn (fun z => w117638 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1) (closedBall 0 1) :=
    fun z hz => (w933581 (hg1 z hz)).continuousWithinAt
  have hdi : IntegrableOn (fun z => w117638 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1) (ball 0 1) :=
    (hdc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have w201631 : 0 ≤ ∫ z in ball (0 : ℂ) 1, (w117638 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re := by
    have w795422 := integral_re hdi
    simp only [RCLike.re_to_complex] at w795422
    rw [w795422, hS2, Complex.re_ofReal_mul]
    apply mul_nonneg Real.pi_pos.le
    rw [← Complex.reCLM_apply, ← reCLM.circleAverage_comp_comm hci]
    apply Real.circleAverage_nonneg_of_nonneg
    intro t ht
    rw [abs_one] at ht
    simp only [Function.comp_apply, Complex.reCLM_apply]
    rw [show ((A : ℂ) - (F t : ℂ)) = ((A - F t : ℝ) : ℂ) by push_cast; rfl]
    rw [w283169 _ ((w667311 t (sphere_subset_closedBall ht)).differentiableAt (by norm_num))]
    have h1 := w408758 hX w966046 (fun z hz => (hS z hz).1) ht
    have h2 := sub_nonneg.2 (hS t ht).2
    exact div_nonneg (mul_nonneg h2 h1) zero_le_two
  have w963259 : ∫ z in ball (0 : ℂ) 1, (w117638 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re =
      ∫ z in ball (0 : ℂ) 1, ((A - F z) * e z - R z) :=
    setIntegral_congr_fun measurableSet_ball fun z hz => w167635 z (ball_subset_closedBall hz)
  have hsplit : ∫ z in ball (0 : ℂ) 1, ((A - F z) * e z - R z) =
      A * (∫ z in ball (0 : ℂ) 1, e z) - (∫ z in ball (0 : ℂ) 1, F z * e z) -
        ∫ z in ball (0 : ℂ) 1, R z := by
    have w190548 : ContinuousOn (fun z => (A - F z) * e z) (closedBall 0 1) :=
      (continuousOn_const.sub hFc).mul w682459
    rw [integral_sub (hI _ w190548) (hI _ w797648)]
    have w990265 : (fun z => (A - F z) * e z) = fun z => A * e z - F z * e z := by
      funext z
      ring
    rw [w990265, integral_sub (hI (fun z => A * e z) (continuousOn_const.mul w682459))
      (hI (fun z => F z * e z) (hFc.mul w682459)), integral_const_mul]
  show ∫ z in ball (0 : ℂ) 1, 2 * R z ≤ 2 * A * (∫ z in ball (0 : ℂ) 1, e z) -
    2 * ∫ z in ball (0 : ℂ) 1, F z * e z
  rw [integral_const_mul]
  linarith

end w439130.w772194.w285322.w479331
