import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

theorem w938090 : w784534 := by
  intro w537204 n s y v L hs hs0
  set χ : ℝ → ℝ := fun x => 3 - x - Real.exp x with hχ
  have w163651 : deriv χ = fun x => -1 - Real.exp x := by
    funext x
    have h : HasDerivAt χ (0 - 1 - Real.exp x) x :=
      (((hasDerivAt_const x (3 : ℝ)).sub (hasDerivAt_id x)).sub (Real.hasDerivAt_exp x))
    rw [h.deriv]; ring
  have w144839 : deriv (deriv χ) = fun x => -Real.exp x := by
    rw [w163651]
    funext x
    have h : HasDerivAt (fun x => -1 - Real.exp x) (0 - Real.exp x) x :=
      (hasDerivAt_const x (-1 : ℝ)).sub (Real.hasDerivAt_exp x)
    rw [h.deriv]; ring
  have hχs : ContDiff ℝ 2 χ := (contDiff_const.sub contDiff_id).sub Real.contDiff_exp
  have w361782 : DifferentiableAt ℝ s y := hs.differentiableAt (by norm_num)
  have w052155 : w772194.w292380 (fun z => 3 - s z - Real.exp (s z)) y v =
      (-1 - Real.exp (s y)) * w772194.w292380 s y v + (-Real.exp (s y)) * ‖w302613 s y v‖ ^ 2 := by
    have h := w537204.w292380.2.2.1 (w772194.v506607 n) χ s y v hs hχs.contDiffAt
    rw [w144839, w163651] at h
    exact h
  have w777118 : w302613 (fun z => 3 - s z - Real.exp (s z)) y v =
      ((-1 - Real.exp (s y) : ℝ) : ℂ) * w302613 s y v := by
    have h := w537204.first.real n χ s y v w361782 (hχs.differentiable (by norm_num) _)
    rw [w163651] at h
    exact h
  set σ := s y with hσ
  set E := Real.exp σ with hE
  have w076856 : 0 < E := Real.exp_pos σ
  have w400209 : E ≤ 1 := Real.exp_le_one_iff.mpr hs0
  have hinv : Real.exp (-σ) = E⁻¹ := Real.exp_neg σ
  have hmul : E * Real.exp (-σ) = 1 := by rw [hinv]; exact mul_inv_cancel₀ w076856.ne'
  have w036893 : -σ * E ≤ 1 - E := by
    have h1 := Real.add_one_le_exp (-σ)
    have h2 := mul_le_mul_of_nonneg_left h1 w076856.le
    nlinarith [hmul]
  refine ⟨?_, ?_⟩
  · have : E * (3 - σ - E + 4 * Real.exp (-σ)) = 3 * E + (-σ * E) - E ^ 2 + 4 := by
      have := hmul; ring_nf; ring_nf at this; linarith
    rw [this]; nlinarith
  · intro hL w068228
    rw [w052155, w777118, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hinv]
    set t := ‖w302613 s y v‖ ^ 2 with ht
    have w846707 : 0 ≤ t := sq_nonneg _
    have w157548 : (-1 - E) ^ 2 * t / (4 * E⁻¹) = (1 + E) ^ 2 * t * E / 4 := by
      field_simp; ring
    rw [w157548]
    have hq : 0 ≤ E * t * (1 - (1 + E) ^ 2 / 4) := by
      apply mul_nonneg (mul_nonneg w076856.le w846707); nlinarith
    have w732630 : 0 ≤ -σ := by linarith
    nlinarith [mul_nonneg (show 0 ≤ 2 - σ - 2 * E by linarith) hL, mul_nonneg w076856.le w068228]

end w439130.w705092.v651840
