import P.M61363

noncomputable section

open Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff

namespace w439130.w772194.w438592.w322583.w099634

open w439130.w772194

variable {n : ℕ}

theorem w584610 (v : v506607 n) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem w827006 (c : ℝ) (w : v506607 n) : w142498 (fun j => (c : ℂ) * w j) = c ^ 2 * w142498 w := by
  unfold w142498
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem w069511 : ContDiff ℝ ∞ (w142498 : v506607 n → ℝ) := by
  unfold w142498
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem w931118 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    w292380 (fun z => f z + g z) y v = w292380 f y v + w292380 g y v := by
  have w000881 : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz w101753
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (w101753.differentiableAt (by norm_num))
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold w292380
  have hs : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    (hf1.hasFDerivAt.add hg1.hasFDerivAt).fderiv
  rw [w000881.fderiv_eq, hs]
  simp only [add_apply]
  ring

theorem w534181 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℝ} {χ : ℝ → ℝ}
    {y : E} {c : ℝ} (hf : DifferentiableAt ℝ f y) (hχ : HasDerivAt χ c (f y)) (v : E) :
    v809484 (fun z => (χ (f z) : ℂ)) y v = c * v809484 (fun z => (f z : ℂ)) y v := by
  have h1 : fderiv ℝ (fun z => (χ (f z) : ℂ)) y = ofRealCLM.comp (c • fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y (hχ.comp_hasFDerivAt y hf.hasFDerivAt)).fderiv
  have h2 : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y hf.hasFDerivAt).fderiv
  unfold v809484
  rw [h1, h2]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, ofRealCLM_apply,
    ofReal_mul]
  ring

theorem w217687 {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {f : v506607 n → ℂ}
    (hf : ContDiffOn ℝ ∞ f Ω) :
    ContinuousOn (fun y => w142498 fun j => v809484 f y (w984732 j)) Ω ∧
      ContinuousOn (fun y => w142498 fun j => w117638 f y (w984732 j)) Ω := by
  have hd : ContinuousOn (fderiv ℝ f) Ω := hf.continuousOn_fderiv_of_isOpen w976298 (by simp)
  have w573381 : ∀ w : v506607 n, ContinuousOn (fun y => fderiv ℝ f y w) Ω := fun w =>
    hd.clm_apply continuousOn_const
  unfold w142498 v809484 w117638
  constructor
  · exact continuousOn_finsetSum _ fun j _ =>
      ((((w573381 _).sub (continuousOn_const.mul (w573381 _))).div_const 2).norm).pow 2
  · exact continuousOn_finsetSum _ fun j _ =>
      ((((w573381 _).add (continuousOn_const.mul (w573381 _))).div_const 2).norm).pow 2

end w439130.w772194.w438592.w322583.w099634
