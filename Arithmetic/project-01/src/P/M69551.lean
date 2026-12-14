import Mathlib

open Metric Set Filter Topology Complex

namespace w439130.w772194.w438592.w813177.w461547

private lemma w865916 {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (w588651 : ∀ z ∈ sphere (0 : ℂ) 1, (f z).im = 0) :
    ∀ z ∈ closedBall (0 : ℂ) 1, (f z).im = 0 := by
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR
  have w700477 : Bornology.IsBounded (ball (0 : ℂ) 1) := isBounded_ball
  have hfr : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball 0 one_ne_zero
  have w005232 : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  intro z hz
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → Real.exp (-(s * (f z).im)) ≤ 1 := by
    intro s hs
    have hd : DiffContOnCl ℂ (fun w => exp ((s : ℂ) * I * f w)) (ball 0 1) :=
      ((differentiable_exp.comp_differentiableOn
        ((differentiableOn_const _).mul hf))).diffContOnCl_ball hsub
    have h := Complex.norm_le_of_forall_mem_frontier_norm_le w700477 hd (C := 1)
      (fun w hw => by
        rw [hfr] at hw
        rw [Complex.norm_exp]
        have : ((s : ℂ) * I * f w).re = -(s * (f w).im) := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [this, w588651 w hw, mul_zero, neg_zero, Real.exp_zero]) (w005232 ▸ hz)
    rw [Complex.norm_exp] at h
    have : ((s : ℂ) * I * f z).re = -(s * (f z).im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rwa [this] at h
  have h1 := key 1 (Or.inl rfl)
  have h2 := key (-1) (Or.inr rfl)
  rw [Real.exp_le_one_iff] at h1 h2
  linarith

theorem w097707 {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (w588651 : ∀ z ∈ sphere (0 : ℂ) 1, (f z).im = 0) :
    ∀ z ∈ closedBall (0 : ℂ) 1, f z = f 0 := by
  have w221876 : (0 : ℝ) < R := zero_lt_one.trans hR
  have han : AnalyticOnNhd ℂ f (ball 0 R) := hf.analyticOnNhd isOpen_ball
  have w688553 := w865916 hR hf w588651
  have w000881 : ∀ᶠ z in 𝓝 (0 : ℂ), f z = f 0 := by
    rcases (han 0 (mem_ball_self w221876)).eventually_constant_or_nhds_le_map_nhds with h | h
    · exact h
    · exfalso
      have hS : {w : ℂ | w.im = 0} ∈ Filter.map f (𝓝 (0 : ℂ)) := by
        rw [Filter.mem_map]
        filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
        exact w688553 w (ball_subset_closedBall hw)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (h hS)
      have hmem : f 0 + ((ε / 2 : ℝ) : ℂ) * I ∈ ball (f 0) ε := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      have w553783 := hball hmem
      simp only [Set.mem_ofPred_eq, add_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero,
        add_zero, mul_one] at w553783
      rw [w688553 0 (mem_closedBall_self zero_le_one)] at w553783
      linarith [half_pos hε]
  have heq := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self w221876) w000881
  exact fun z hz => heq (closedBall_subset_ball hR hz)

theorem w059741 {k : ℕ} {P : ℂ → Fin k → Fin k → ℂ} {R : ℝ} (hR : 1 < R)
    (hP : DifferentiableOn ℂ P (ball 0 R))
    (hh : ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (P z)).IsHermitian) :
    ∀ z ∈ closedBall (0 : ℂ) 1, P z = P 0 := by
  have hd : ∀ i j, DifferentiableOn ℂ (fun z => P z i j) (ball 0 R) := fun i j =>
    differentiableOn_pi.1 (differentiableOn_pi.1 hP i) j
  have hconj : ∀ z ∈ sphere (0 : ℂ) 1, ∀ i j, P z i j = starRingEnd ℂ (P z j i) := by
    intro z hz i j
    have := (hh z hz).apply i j
    simpa using this.symm
  intro z hz
  funext i j
  have hs := w097707 hR ((hd i j).add (hd j i)) (by
    intro w hw
    show (P w i j + P w j i).im = 0
    rw [add_im, hconj w hw i j, conj_im]
    ring) z hz
  have ht := w097707 hR
    ((differentiableOn_const I).mul ((hd i j).sub (hd j i))) (by
    intro w hw
    show (I * (P w i j - P w j i)).im = 0
    rw [hconj w hw i j]
    simp only [mul_im, I_re, I_im, sub_re, sub_im, conj_re, conj_im]
    ring) z hz
  change P z i j + P z j i = P 0 i j + P 0 j i at hs
  change I * (P z i j - P z j i) = I * (P 0 i j - P 0 j i) at ht
  have ht' : P z i j - P z j i = P 0 i j - P 0 j i :=
    mul_left_cancel₀ I_ne_zero ht
  linear_combination (hs + ht') / 2

end w439130.w772194.w438592.w813177.w461547
