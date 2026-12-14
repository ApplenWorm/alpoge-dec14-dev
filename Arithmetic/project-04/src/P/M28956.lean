import P.M98322
import P.M73876
import P.M89577
import P.M65134
import P.M47531
import P.M43547

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.v795747.w681939

open w439130.w772194.w782822 w439130.w772194.w243892 w439130.w772194.w767960 w834107

variable {N n R : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem w069511 {k : ℕ} : ContDiff ℝ 2 (w142498 : v506607 k → ℝ) := by
  unfold w142498
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem w584023 {y : v506607 N} (hy : y ≠ 0) : 0 < w142498 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

private theorem w204130 {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 2 (fun y => star (f y)) x :=
  conjCLE.contDiff.contDiffAt.comp x hf

private theorem w436905 {m : ℕ} (p : MvPolynomial (Fin m) ℂ) {f : E → Fin m → ℂ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 2 (fun y => MvPolynomial.eval (f y) p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiffAt_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiffAt_pi.1 hf i)

private theorem w285302 {k : ℕ} {f g : E → v506607 k} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) : ContDiffAt ℝ 2 (fun y => f y ⬝ᵥ g y) x := by
  unfold dotProduct
  exact ContDiffAt.sum fun i _ => (contDiffAt_pi.1 hf i).mul (contDiffAt_pi.1 hg i)

private theorem w916361 {k : ℕ} {M : E → Matrix (Fin k) (Fin k) ℂ} {v : E → v506607 k} {x : E}
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun y => M y i j) x) (w573381 : ContDiffAt ℝ 2 v x) :
    ContDiffAt ℝ 2 (fun y => w098123 (M y) (v y)) x := by
  unfold w098123
  have hs : ContDiffAt ℝ 2 (fun y => star (v y)) x := contDiffAt_pi.2 fun i => w204130 (contDiffAt_pi.1 w573381 i)
  have hm : ContDiffAt ℝ 2 (fun y => (M y).mulVec (v y)) x := by
    refine contDiffAt_pi.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffAt.sum fun j _ => (hM i j).mul (contDiffAt_pi.1 w573381 j)
  exact reCLM.contDiff.contDiffAt.comp x (w285302 hs hm)

private theorem w485185 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : v506607 N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (v668546 σ c) y := by
  have hc : ContDiffAt ℝ 2 (fun y : v506607 N => fun i j => w177019 c y i j) y :=
    ((w177090 c).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
  have w493305 : ∀ i j, ContDiffAt ℝ 2 (fun y => w177019 c y i j) y := fun i j =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hc i) j
  have hn : ContDiffAt ℝ 2 (fun y : v506607 N => (w142498 y : ℂ)) y := ofRealCLM.contDiff.contDiffAt.comp y w069511.contDiffAt
  have w424751 : ∀ l, ContDiffAt ℝ 2 (fun y : v506607 N => w892567 y l) y := by
    intro l
    unfold w892567
    refine contDiffAt_pi.2 fun k => contDiffAt_const.sub ?_
    simp only [div_eq_mul_inv]
    refine (((contDiff_apply ℝ ℂ l).contDiffAt).mul (w204130 (contDiff_apply ℝ ℂ k).contDiffAt)).mul (hn.inv ?_)
    exact_mod_cast (w584023 hy).ne'
  unfold v668546
  refine ContDiffAt.div (ContDiffAt.sum fun l _ => w916361 w493305 ?_) w069511.contDiffAt (w584023 hy).ne'
  exact contDiffAt_pi.2 fun i => w285302 (w424751 l)
    (contDiffAt_pi.2 fun k => w436905 _ contDiffAt_id)

private theorem w322086 {f g : E → v506607 N} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (w713276 : f x ≠ 0) : ContDiffAt ℝ 2 (fun y => w189011 (f y) (g y)) x := by
  unfold w189011
  have hs : ContDiffAt ℝ 2 (fun y => star (f y)) x := contDiffAt_pi.2 fun i => w204130 (contDiffAt_pi.1 hf i)
  exact ContDiffAt.div (((w069511.contDiffAt.comp x hf).mul (w069511.contDiffAt.comp x hg)).sub
      ((contDiff_norm_sq ℝ).contDiffAt.comp x (w285302 hs hg)))
    ((w069511.contDiffAt.comp x hf).pow 2) (pow_ne_zero 2 (w584023 w713276).ne')

private theorem w211992 (y V : v506607 N) (a : ℂ) : w189011 y (a • V) = ‖a‖ ^ 2 * w189011 y V := by
  unfold w189011 w142498
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, dotProduct_smul, ← Finset.mul_sum]
  ring

private theorem w165605 {ι : Type} (s : Finset ι) {f : ι → ℂ → ℝ} {z : ℂ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) z) : w292380 (fun t => ∑ i ∈ s, f i t) z 1 = ∑ i ∈ s, w292380 (f i) z 1 := by
  have w000881 : fderiv ℝ (fun t => ∑ i ∈ s, f i t) =ᶠ[𝓝 z] fun t => ∑ i ∈ s, fderiv ℝ (f i) t := by
    have h : ∀ᶠ t in 𝓝 z, ∀ i ∈ s, ContDiffAt ℝ 2 (f i) t :=
      (eventually_all_finset s).2 fun i hi => (hf i hi).eventually (by simp)
    filter_upwards [h] with t ht
    exact fderiv_fun_sum fun i hi => (ht i hi).differentiableAt (by norm_num)
  have hd : ∀ i ∈ s, DifferentiableAt ℝ (fderiv ℝ (f i)) z := fun i hi =>
    ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold w292380
  rw [w000881.fderiv_eq, fderiv_fun_sum hd]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [← Finset.sum_add_distrib, Finset.sum_div]

private theorem w312976 {u : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    IntegrableOn (fun z => w292380 u z 1) (ball (0 : ℂ) 1) := by
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_).mono_set ball_subset_closedBall
  intro z hz
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
    (((hu z hz).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have : ContinuousAt (fun x => w292380 u x 1) z := by
    unfold w292380
    exact (((h2.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((h2.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 4
  exact this.continuousWithinAt

theorem w003306 (hG : w010338) {C : Pair N n} {T : ℝ}
    (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ)
    {X : ℂ → v506607 N} {c : ℂ → Fin n → v506607 C.R} {L : ℂ → Fin (n + 1) → v506607 C.P} (hX : C.w362971 T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} (hU : AnalyticOnNhd ℂ U (closedBall 0 1)) {β : ℕ}
    (w660186 : ∀ z ∈ ball (0 : ℂ) 1,
      w142498 (X z) ^ β * v668546 C.field h (X z) ≤ ∑ j, w189011 (X z) (v279246 C.field (X z) (w291105 U c z j)))
    (hon : ∀ z ∈ sphere (0 : ℂ) 1,
      w142498 (X z) ^ β * v668546 C.field h (X z) = ∑ j, w189011 (X z) (v279246 C.field (X z) (w291105 U c z j))) :
    ∑ j, ∫ z in ball (0 : ℂ) 1, w292380 (fun t => w189011 (X t) (t • v279246 C.field (X t) (w291105 U c t j))) z 1 ≤
      ∫ z in ball (0 : ℂ) 1, w292380 (fun t => ‖t‖ ^ 2 * (w142498 (X t) ^ β * v668546 C.field h (X t))) z 1 := by
  have w822548 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hX.1 z hz).1.1
  have w660390 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 X z := fun z hz =>
    ((hX.2.1.1 z hz).contDiffAt).restrict_scalars ℝ
  have hcd : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 c z := fun z hz =>
    ((hX.2.2.1.1 z hz).contDiffAt).restrict_scalars ℝ
  have w563258 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 U z := fun z hz => ((hU z hz).contDiffAt).restrict_scalars ℝ
  have w700477 : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => t • v279246 C.field (X t) (w291105 U c t j)) z := by
    intro j z hz
    refine contDiffAt_id.smul ?_
    unfold v279246 w291105
    refine contDiffAt_pi.2 fun l => ContDiffAt.sum fun i _ => ?_
    refine ContDiffAt.mul ?_ (w436905 _ (w660390 z hz))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact ContDiffAt.sum fun a _ =>
      (contDiffAt_pi.1 (contDiffAt_pi.1 (w563258 z hz) j) a).mul (contDiffAt_pi.1 (contDiffAt_pi.1 (hcd z hz) a) i)
  have hF : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => w189011 (X t) (t • v279246 C.field (X t) (w291105 U c t j))) z :=
    fun j z hz => w322086 (w660390 z hz) (w700477 j z hz) (w822548 z hz)
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      w292380 (fun t => ∑ j, w189011 (X t) (t • v279246 C.field (X t) (w291105 U c t j))) z 1 =
        ∑ j, w292380 (fun t => w189011 (X t) (t • v279246 C.field (X t) (w291105 U c t j))) z 1 := fun z hz =>
    w165605 Finset.univ fun j _ => hF j z (ball_subset_closedBall hz)
  rw [← integral_finsetSum _ fun j _ => w312976 (hF j),
    ← setIntegral_congr_fun measurableSet_ball hsum]
  refine w604942.w969281 hG (fun z hz => ContDiffAt.sum fun j _ => hF j z hz) (fun z hz => ?_)
    (fun z hz => ?_) (fun z hz => ?_)
  · exact (contDiff_norm_sq ℝ).contDiffAt.mul (((w069511.contDiffAt.comp z (w660390 z hz)).pow β).mul
      ((w485185 C.field h (w822548 z hz)).comp z (w660390 z hz)))
  · simp only [w211992, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (w660186 z hz) (sq_nonneg _)
  · simp only [w211992, ← hon z hz, mem_sphere_zero_iff_norm.1 hz, one_pow, one_mul]

end w439130.w772194.v795747.w681939
