import Mathlib
import P.M16618
set_option autoImplicit false

namespace w230523

private lemma w682405 (x : ℝ) : ‖w221971 x‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [w221971, h, Complex.norm_exp_ofReal_mul_I]

private lemma w107947 {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (y : ι → ℝ)
    {f : (ι → ℝ) → ℂ} {β : ℝ} (hb : ∀ x, ‖f x‖ ≤ β) (p : ι → ℝ) : ‖w062698 E y f p‖ ≤ β := by
  rw [w062698, norm_mul, w682405, one_mul]
  exact hb _

private lemma w177858 {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ) (t : ℝ)
    (w : ι → ℝ) : v015092 J (t : ℂ) w = t • w := by
  simp [v015092]

theorem w640855 : v011509 → w800264 := by
  intro hA2 ι _ _ E J f β q w hf hb hs hz t
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun z => w062698 E (q + (⌊t⌋ : ℝ) • w) f (v015092 J z w) *
      Complex.exp ((Real.pi * ‖z‖ ^ 2 * w142498 E J w / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have w995398 : Differentiable ℂ F := hF ▸ hf.w536605 (q + (⌊t⌋ : ℝ) • w) w
  have w172889 : ∀ z, ‖F z‖ ≤ β * Real.exp (Real.pi * ‖z‖ ^ 2 * w142498 E J w / 2) := by
    intro z
    rw [hF, norm_mul, Complex.norm_exp_ofReal]
    exact mul_le_mul_of_nonneg_right (w107947 E _ hb _) (Real.exp_pos _).le
  have hF0 : ∀ j : ℤ, F j = 0 := by
    intro j
    have hc : v015092 J ((j : ℤ) : ℂ) w = (j : ℝ) • w := by
      rw [← w177858 J (j : ℝ) w]; norm_cast
    have hp : (j : ℝ) • w + (q + (⌊t⌋ : ℝ) • w) = q + (((j + ⌊t⌋ : ℤ) : ℝ)) • w := by
      push_cast; rw [add_smul]; abel
    rw [hF]
    simp only [hc, w062698, hp, hz, mul_zero, zero_mul]
  have key := hA2 F β (w142498 E J w) hs w995398 w172889 hF0 (Int.fract t) (Int.fract_nonneg t)
    (Int.fract_lt_one t).le
  have w261015 : ‖F ((Int.fract t : ℝ) : ℂ)‖ =
      ‖f (q + t • w)‖ * Real.exp (Real.pi * Int.fract t ^ 2 * w142498 E J w / 2) := by
    have hp : Int.fract t • w + (q + (⌊t⌋ : ℝ) • w) = q + t • w := by
      rw [add_left_comm, ← add_smul, Int.fract_add_floor]
    rw [hF]
    simp only [w177858, w062698, hp, norm_mul, w682405, one_mul, Complex.norm_exp_ofReal,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [w261015] at key
  exact le_of_mul_le_mul_right key (Real.exp_pos _)

end w230523
