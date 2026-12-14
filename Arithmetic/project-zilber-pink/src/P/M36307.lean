import Mathlib
import P.M61171

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K

open Metric Set Module

noncomputable section

namespace w153466

theorem v818318 (h0 : w847787) {z : ℂ} (h1 : 7 / 10 ≤ z.im) (h2 : z.im ≤ 21) :
    1 / 10 ^ 11 ≤ ‖w763186 z‖ ∧ ‖w763186 z‖ ≤ 2 ∧ ‖w188036 z‖ ≤ 7 ∧ ‖v113116 z‖ ≤ 10 ^ 24 ∧ ‖w731638 z‖ ≤ 10 ^ 36 ∧
      ‖v153280 z‖ ≤ 10 ^ 12 := by
  obtain ⟨a1, a2, a3, w560602⟩ := h0.2 z h1
  have w042049 := Real.pi_gt_three
  have w182631 := Real.pi_lt_d4
  have q : ‖w099071.w221971 z‖ ≤ 1 / 20 := by
    rw [w682405, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have w033666 : Real.exp 4 ≤ Real.exp (2 * Real.pi * z.im) := Real.exp_le_exp.2 (by nlinarith)
    have e1 : (5 / 2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
    rw [Real.exp_one_pow] at e1
    norm_num at e1
    linarith
  have t1 : ‖w099071.w221971 (z / 6)‖ ≤ 1 := by
    rw [w682405, Real.exp_le_one_iff]
    have : (z / 6).im = z.im / 6 := by simp
    rw [this]
    nlinarith
  have t2 : 1 / 3 ^ 22 ≤ ‖w099071.w221971 (z / 6)‖ := by
    rw [w682405, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos _)
    have : (z / 6).im = z.im / 6 := by simp
    rw [this]
    have w033666 : Real.exp (2 * Real.pi * (z.im / 6)) ≤ Real.exp ((22 : ℕ) : ℝ) :=
      Real.exp_le_exp.2 (by push_cast; nlinarith)
    rw [← Real.exp_one_pow] at w033666
    exact w033666.trans (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 22)
  have t0 : w099071.w221971 (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have w410163 : ‖w763186 z‖ = ‖w763186 z / w099071.w221971 (z / 6)‖ * ‖w099071.w221971 (z / 6)‖ := by
    rw [← norm_mul, div_mul_cancel₀ _ t0]
  have w747348 := w372190 w560602
  have w583709 := w496622 w560602
  have s1 : 1 / 10 ^ 11 ≤ ‖w763186 z‖ := by
    rw [w410163]
    calc (1 : ℝ) / 10 ^ 11 ≤ 1 / 2 * (1 / 3 ^ 22) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) t2 (by norm_num) (norm_nonneg _)
  have s2 : ‖w763186 z‖ ≤ 2 := by
    rw [w410163]
    calc _ ≤ (2 : ℝ) * 1 := mul_le_mul (by linarith) t1 (norm_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  have w624511 : ‖(w763186 z)⁻¹‖ ≤ 10 ^ 11 := by
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [inv_eq_one_div]; exact s1)
  have P : ‖w188036 z‖ ≤ 7 := by linarith [w372190 a1]
  have Q : ‖w137746 z‖ ≤ 100 := by linarith [w372190 a2]
  have R : ‖w316332 z‖ ≤ 1000 := by linarith [w372190 a3]
  refine ⟨s1, s2, P, ?_, ?_, ?_⟩
  · rw [show v113116 z = w137746 z * (w763186 z)⁻¹ * (w763186 z)⁻¹ by rw [v113116]; ring]
    exact (w479395 (w479395 Q w624511) w624511).trans (by norm_num)
  · rw [show w731638 z = w316332 z * (w763186 z)⁻¹ * (w763186 z)⁻¹ * (w763186 z)⁻¹ by rw [w731638]; ring]
    exact (w479395 (w479395 (w479395 R w624511) w624511) w624511).trans (by norm_num)
  · rw [show v153280 z = w188036 z * (w763186 z)⁻¹ by rw [v153280]; ring]
    exact (w479395 P w624511).trans (by norm_num)

theorem w301483 {f : ℂ → ℂ} {z₀ z : ℂ} {M : ℝ} (hd : DifferentiableOn ℂ f (ball z₀ (1 / 20)))
    (hM : ∀ w ∈ ball z₀ (1 / 20), ‖f w‖ ≤ M) (hz : z ∈ closedBall z₀ (1 / 10 ^ 62)) :
    ‖f z - f z₀‖ ≤ 40 * M / 10 ^ 62 := by
  have m0 := hM z₀ (mem_ball_self (by norm_num))
  have k := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * M) hd (fun w hw => by
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (f w) (f z₀), hM w hw]) (closedBall_subset_ball (by norm_num) hz)
  rw [dist_eq_norm] at k
  have := mul_le_mul_of_nonneg_left (mem_closedBall.1 hz)
    (show 0 ≤ 2 * M / (1 / 20) by linarith [norm_nonneg (f z₀)])
  linarith

theorem w667821 {x x' : ℂ → ℂ} {z₀ : ℂ} (hx : ∀ z ∈ ball z₀ (1 / 20), HasDerivAt x (x' z) z)
    (hd : DifferentiableOn ℂ x' (ball z₀ (1 / 20))) (hM : ∀ z ∈ ball z₀ (1 / 20), ‖x' z‖ ≤ 10 ^ 49)
    (hm : 1 / 10 ^ 11 ≤ ‖x' z₀‖) {z : ℂ} (hz : z ∈ closedBall z₀ (1 / 10 ^ 62)) :
    1 / 10 ^ 12 ≤ ‖x' z‖ ∧ ‖x z - x z₀‖ ≤ 10 ^ 49 * ‖z - z₀‖ ∧
      ∀ w ∈ closedBall z₀ (1 / 10 ^ 62), ‖z - w‖ ≤ 10 ^ 12 * ‖x z - x w‖ := by
  have w582664 : closedBall z₀ (1 / 10 ^ 62) ⊆ ball z₀ (1 / 20) := closedBall_subset_ball (by norm_num)
  refine ⟨?_, ?_, fun w hw => ?_⟩
  · have := w301483 hd hM hz
    have := norm_sub_norm_le (x' z₀) (x' z)
    rw [norm_sub_rev] at this
    linarith
  · exact (convex_ball z₀ (1 / 20)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hx w hw).hasDerivWithinAt) hM (mem_ball_self (by norm_num)) (w582664 hz)
  · have k := (convex_closedBall z₀ (1 / 10 ^ 62)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => x v - x' z₀ * v) (f' := fun v => x' v - x' z₀)
      (fun v w573381 => ((hx v (w582664 w573381)).fun_sub (hasDerivAt_const_mul (x' z₀))).hasDerivWithinAt)
      (fun v w573381 => w301483 hd hM w573381) hw hz
    have w475049 := norm_sub_le (x z - x w) (x z - x' z₀ * z - (x w - x' z₀ * w))
    rw [show x z - x w - (x z - x' z₀ * z - (x w - x' z₀ * w)) = x' z₀ * (z - w) by ring, norm_mul] at w475049
    have := mul_le_mul_of_nonneg_right hm (norm_nonneg (z - w))
    linarith [norm_nonneg (z - w)]

theorem w189907 (h0 : w847787) (hd : w207047) {z₀ : ℂ} (h1 : 3 / 4 ≤ z₀.im) (h2 : z₀.im ≤ 20) {x x' : ℂ → ℂ}
    (hx : ∀ z ∈ w099071.v017302, HasDerivAt x (x' z) z ∧ DifferentiableAt ℂ x' z)
    (hM : ∀ z : ℂ, 7 / 10 ≤ z.im → z.im ≤ 21 → ‖x' z‖ ≤ 10 ^ 49) (hm : 1 / 10 ^ 11 ≤ ‖x' z₀‖)
    (hp : ∀ U, w858669 (w688291 U) 1 x)
    (w574403 : ∀ U, InjOn x U → (∀ z ∈ U, x' z ≠ 0) →
      (InjOn v113116 U ∧ ∀ z ∈ U, w731638 z ≠ 0) ∨ (InjOn w731638 U ∧ ∀ z ∈ U, v113116 z ≠ 0)) :
    ∃ D, w719490 D ∧ ball z₀ (1 / 10 ^ 224) ⊆ D.U := by
  have w582664 : closedBall z₀ (1 / 10 ^ 62) ⊆ ball z₀ (1 / 20) := closedBall_subset_ball (by norm_num)
  have im : ∀ z ∈ ball z₀ (1 / 20), 7 / 10 ≤ z.im ∧ z.im ≤ 21 := by
    intro z hz
    have := abs_le.1 ((Complex.abs_im_le_norm (z - z₀)).trans (mem_ball_iff_norm.1 hz).le)
    rw [Complex.sub_im] at this
    constructor <;> linarith
  have hc : ∀ z ∈ ball z₀ (1 / 20), z ∈ w099071.v017302 := fun z hz => by
    show 0 < z.im
    linarith [(im z hz).1]
  have ch := fun z hz => w667821 (z := z) (fun z hz => (hx z (hc z hz)).1)
    (fun z hz => (hx z (hc z hz)).2.differentiableWithinAt) (fun z hz => hM z (im z hz).1 (im z hz).2) hm hz
  let u : ℂ → ℂ := fun z => (x z - x z₀) * 10 ^ 74
  let h : ℂ → ℝ := fun z => 1 - ((u z).re * (u z).re + (u z).im * (u z).im)
  have nu : ∀ z, ‖u z‖ = ‖x z - x z₀‖ * 10 ^ 74 := fun z => by simp [u]
  have hh : ∀ z, 0 < h z ↔ ‖u z‖ < 1 := fun z => by
    simp only [h]
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sub_pos, sq_lt_one_iff₀ (norm_nonneg _)]
  have du : ∀ z ∈ w099071.v017302, HasDerivAt u (x' z * 10 ^ 74) z :=
    fun z hz => ((hx z hz).1.sub_const _).mul_const _
  have w144888 : ContinuousOn u (closedBall z₀ (1 / 10 ^ 62)) :=
    fun z hz => (du z (hc z (w582664 hz))).continuousAt.continuousWithinAt
  have chh : ContinuousOn h (closedBall z₀ (1 / 10 ^ 62)) := by
    have a := Complex.continuous_re.comp_continuousOn w144888
    have b := Complex.continuous_im.comp_continuousOn w144888
    exact continuousOn_const.sub ((a.mul a).add (b.mul b))
  let U : Set ℂ := {z | z ∈ ball z₀ (1 / 10 ^ 62) ∧ 0 < h z}
  have hU : IsOpen U := w955998 isOpen_ball (chh.mono ball_subset_closedBall)
  have w424517 : ∀ z ∈ U, z ∈ closedBall z₀ (1 / 10 ^ 62) := fun z hz => ball_subset_closedBall hz.1
  have pre : v930451 (w688291 U) 5 := by
    refine w203736 h0 hd hU (fun z hz => hc z (w582664 (w424517 z hz))) (w574403 U ?_ fun z hz => ?_)
    · intro z hz w hw e
      have := (ch z (w424517 z hz)).2.2 w (w424517 w hw)
      rw [e, sub_self, norm_zero, mul_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    · exact norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (ch z (w424517 z hz)).1)
  have pu : w858669 (w688291 U) 1 u := v500393 (w989892 (hp U) (w365441 1 _)) (w365441 0 _)
  obtain ⟨pr, pi⟩ := w979908.1 pu
  have c := w115587 (O := ball z₀ (1 / 10 ^ 62)) (nn := fun _ => 0) isClosed_closedBall ball_subset_closedBall chh
    continuousOn_const (fun z hz k => by
      have a := (ch z hz).2.2 z₀ (mem_closedBall_self (by norm_num))
      rw [hh, nu] at k
      rw [mem_ball_iff_norm]
      linarith) (fun R => isBounded_closedBall.subset fun z hz => hz.1)
  obtain ⟨D, hD, w121947⟩ := v038025 h0 hd pre (by norm_num) (h := h) (nn := fun _ => 0)
    (v121055 (w220534 2 1) ((pr.mul pr).add (pi.mul pi))) (w220534 2 0) (fun z hz => hz.2) (fun _ => le_rfl) c (by
    refine ⟨fun _ => v153280 z₀, fun _ => 1, fun _ => 1, z₀, ![fun z => (u z).re, fun z => (u z).im, fun _ => 0],
      w365441 2 _, w365441 2 _, w365441 2 _, differentiableOn_const _, differentiableOn_const _, ?_, fun z hz => ?_⟩
    · intro i
      fin_cases i
      exacts [pr.mono (by norm_num), pi.mono (by norm_num), w220534 2 0]
    have w965372 := w582664 (w424517 z hz)
    obtain ⟨-, s2, P, G2, -, w492462⟩ := v818318 h0 (im z w965372).1 (im z w965372).2
    obtain ⟨-, -, -, -, w398810, -, -, w726233, -⟩ := h0.1 z (hc z w965372)
    have r1 : ‖v153280 z - v153280 z₀‖ ≤ 1 / 2 := (w301483
      (fun w hw => (h0.1 w (hc w hw)).2.2.2.2.2.2.2.1.differentiableAt.differentiableWithinAt)
      (fun w hw => (v818318 h0 (im w hw).1 (im w hw).2).2.2.2.2.2) (w424517 z hz)).trans (by norm_num)
    have u1 := ((hh z).1 hz.2).le
    have w617143 : ‖z - z₀‖ ≤ 1 / 20 := (mem_ball_iff_norm.1 w965372).le
    have o : ‖(1 : ℂ)‖ ≤ 1 := by simp
    refine ⟨by simp, by rw [mul_one]; linarith, ?_, (w479395 (w479395 w617143 s2) o).trans (by norm_num), fun e => ?_⟩
    · intro i
      fin_cases i
      exacts [(Complex.abs_re_le_norm _).trans u1, (Complex.abs_im_le_norm _).trans u1, by simp]
    have w450000 := ((hasDerivAt_id' z).sub_const z₀).fun_mul w398810
    have w456038 := (w450000.mul_const 1).deriv
    have w475049 := (w450000.fun_mul (w726233.sub_const (v153280 z₀))).deriv
    have w539055 : ‖w763186 z * v153280 z / 6‖ ≤ 2 * 10 ^ 12 := by
      have := w479395 s2 w492462
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
    have w829801 : ‖-(v153280 z ^ 2 + v113116 z) / 12‖ ≤ 10 ^ 24 := by
      have := w550453 (w479395 w492462 w492462) G2
      rw [norm_div, norm_neg, sq]; simp only [Complex.norm_ofNat]; linarith
    have w277002 := w550453 (w479395 o s2) (w479395 w617143 (w479395 (w479395 w294146 s2) w539055))
    have w747348 := w479395 w277002 o
    have w583709 := w550453 (w479395 w277002 r1) (w479395 (w479395 w617143 s2) (w479395 (w479395 w294146 s2) w829801))
    rw [← w456038] at w747348
    rw [← w475049] at w583709
    have w462446 : |(w520537 * w188036 z / 6 * e).im| ≤ 9 * ‖e‖ := by
      refine (Complex.abs_im_le_norm _).trans (w479395 ?_ le_rfl)
      have := w479395 w294146 P
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
    have w810668 : 10 ^ 62 * ‖e‖ ≤ ‖x' z * 10 ^ 74 * e‖ := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := (ch z (w424517 z hz)).1
      simp only [norm_pow, Complex.norm_ofNat]
      linarith
    have w623347 := Complex.norm_le_abs_re_add_abs_im (x' z * 10 ^ 74 * e)
    rw [← w187008 (du z (hc z w965372)), ← w848789 (du z (hc z w965372))] at w623347
    have w355749 := mul_le_mul_of_nonneg_right (add_le_add w747348 w583709) (norm_nonneg e)
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [abs_nonneg (fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z e), norm_nonneg e])
  refine ⟨D, hD, fun z hz => ?_⟩
  rw [w121947]
  have w965372 : z ∈ ball z₀ (1 / 10 ^ 62) := ball_subset_ball (by norm_num) hz
  refine ⟨w965372, ?_⟩
  have := (ch z (ball_subset_closedBall w965372)).2.1
  have := mem_ball_iff_norm.1 hz
  rw [hh, nu]
  linarith

end w153466

open w153466 in
theorem w496619 : w847787 → v575289 → w207047 → w153466 := by
  intro h0 _ hd z₀ h1 h2
  obtain ⟨s1, -⟩ := v818318 h0 (z := z₀) (by linarith) (by linarith)
  have w684822 : 6 * (1 / 10 ^ 11) ≤ ‖w520537‖ * ‖w763186 z₀‖ := mul_le_mul w239037 s1 (by norm_num) (norm_nonneg _)
  by_cases k : 1 ≤ ‖w731638 z₀‖
  · refine w189907 h0 hd h1 h2 (x := v113116) (x' := fun z => w520537 * w763186 z * (-w731638 z / 3)) (fun z hz => ?_)
      (fun z a b => ?_) ?_ v638756 fun U hi hn => Or.inl ⟨hi, fun z hz e => hn z hz (by simp [e])⟩
    · obtain ⟨-, -, -, -, w398810, d2, d3, -⟩ := h0.1 z hz
      exact ⟨d2, (w398810.differentiableAt.const_mul _).fun_mul (d3.differentiableAt.fun_neg.div_const _)⟩
    · obtain ⟨-, s2, -, -, w792351, -⟩ := v818318 h0 a b
      have : ‖-w731638 z / 3‖ ≤ 10 ^ 36 := by
        rw [norm_div, norm_neg]; simp only [Complex.norm_ofNat]; linarith
      exact (w479395 (w479395 w294146 s2) this).trans (by norm_num)
    · simp only [norm_mul, norm_div, norm_neg, Complex.norm_ofNat]
      nlinarith
  · have w475049 : 1 ≤ ‖v113116 z₀‖ := by
      by_contra w475049
      push Not at k w475049
      have w620992 := (h0.1 z₀ (by show 0 < z₀.im; linarith)).2.2.1
      have a := norm_sub_le (v113116 z₀ ^ 3) (w731638 z₀ ^ 2)
      rw [w620992, norm_pow, norm_pow] at a
      simp only [Complex.norm_ofNat] at a
      linarith [pow_le_one₀ (n := 3) (norm_nonneg _) w475049.le, pow_le_one₀ (n := 2) (norm_nonneg _) k.le]
    refine w189907 h0 hd h1 h2 (x := w731638) (x' := fun z => w520537 * w763186 z * (-v113116 z ^ 2 / 2)) (fun z hz => ?_)
      (fun z a b => ?_) ?_ w042049 fun U hi hn => Or.inr ⟨hi, fun z hz e => hn z hz (by simp [e])⟩
    · obtain ⟨-, -, -, -, w398810, d2, d3, -⟩ := h0.1 z hz
      exact ⟨d3, (w398810.differentiableAt.const_mul _).fun_mul
        ((d2.differentiableAt.fun_pow 2).fun_neg.div_const _)⟩
    · obtain ⟨-, s2, -, G2, -⟩ := v818318 h0 a b
      have : ‖-v113116 z ^ 2 / 2‖ ≤ 10 ^ 48 / 2 := by
        have := w479395 G2 G2
        rw [norm_div, norm_neg, sq]; simp only [Complex.norm_ofNat]; linarith
      exact (w479395 (w479395 w294146 s2) this).trans (by norm_num)
    · have := one_le_pow₀ (n := 2) w475049
      simp only [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_ofNat]
      nlinarith

end

end w160848.K
