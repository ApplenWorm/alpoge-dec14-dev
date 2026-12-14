import Mathlib
import P.M33870
import P.M62015
import P.M67446
import P.M40338

namespace v648205
namespace Core
namespace v359570

open Complex Filter Topology MeasureTheory

private lemma w237506 (x : ℝ) (hx : 2 ≤ x) : ‖(x : ℂ) - 2‖ = x - 2 := by
  rw [show (x : ℂ) - 2 = ((x - 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg (by linarith)]

private lemma w022921 (x : ℝ) (hx : 2 ≤ x) : ‖(x : ℂ) - 1‖ = x - 1 := by
  rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg (by linarith)]

private lemma w553787 (s : ℂ) : ‖(2 : ℂ) ^ (s + 1)‖ = (2 : ℝ) ^ (s.re + 1) := by
  have h := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (s + 1)
  simpa using h

private lemma w747202 (x : ℝ) (hx : 2 ≤ x) (s : ℂ) :
    ‖(x : ℂ) ^ (s + 1)‖ = x ^ (s.re + 1) := by
  have h := Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0 : ℝ) < x) (s + 1)
  simpa using h

private lemma w138300 (x : ℝ) (hx : 2 ≤ x) (s : ℂ) :
    ‖((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)‖ ≤
      (x - 2) + (x - 1) * (2 : ℝ) ^ (s.re + 1) + x ^ (s.re + 1) := by
  calc ‖((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)‖
      ≤ ‖((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1)‖ + ‖(x : ℂ) ^ (s + 1)‖ :=
        norm_add_le _ _
    _ ≤ ‖(x : ℂ) - 2‖ + ‖((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1)‖ + ‖(x : ℂ) ^ (s + 1)‖ := by
        gcongr
        exact norm_sub_le _ _
    _ = (x - 2) + (x - 1) * (2 : ℝ) ^ (s.re + 1) + x ^ (s.re + 1) := by
        rw [norm_mul, w237506 x hx, w022921 x hx, w553787,
          w747202 x hx]

private lemma w439641 (x : ℝ) (hx : 2 ≤ x) (s : ℂ) (h₀ : s ≠ 0) (h₁ : s ≠ -1) :
    ‖w262424 x s‖ ≤ ((x - 2) + (x - 1) * (2 : ℝ) ^ (s.re + 1) + x ^ (s.re + 1)) /
      ‖s * (s + 1)‖ := by
  rw [w348371 x hx s h₀ h₁, norm_div]
  gcongr
  exact w138300 x hx s

theorem w023455 (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ‖w262424 x ρ‖ ≤ (x ^ (3 / 2 : ℝ) + 4 * x) / ‖ρ * (ρ + 1)‖ := by
  have h₀ : ρ ≠ 0 := by
    rintro rfl
    norm_num at hρ
  have h₁ : ρ ≠ -1 := by
    rintro rfl
    norm_num at hρ
  have e : ρ.re + 1 = 3 / 2 := by rw [hρ]; norm_num
  have h := w439641 x hx ρ h₀ h₁
  rw [e] at h
  refine h.trans ?_
  gcongr ?_ / _
  have h32 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hs : Real.sqrt 2 < 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rw [h32]
  nlinarith [mul_le_mul_of_nonneg_left hs.le (show (0 : ℝ) ≤ x - 1 by linarith)]

private lemma w031317 (y : ℝ) : y ^ (3 : ℝ) = y ^ 3 := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma w039841 (x : ℝ) (hx : 2 ≤ x) (σ : ℝ) (hσ : σ ≤ 2) :
    (x - 2) + (x - 1) * (2 : ℝ) ^ (σ + 1) + x ^ (σ + 1) ≤ x ^ 3 + 9 * x := by
  have h2 : (2 : ℝ) ^ (σ + 1) ≤ 8 := by
    calc (2 : ℝ) ^ (σ + 1) ≤ (2 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 8 := by rw [w031317]; norm_num
  have hxx : x ^ (σ + 1) ≤ x ^ 3 := by
    calc x ^ (σ + 1) ≤ x ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x ^ 3 := w031317 x
  nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ x - 1 by linarith)]

theorem w384759 (x : ℝ) (hx : 2 ≤ x) (t : ℝ) :
    ‖w262424 x (2 + t * I)‖ ≤ (x ^ 3 + 9 * x) / (1 + t ^ 2) := by
  set s : ℂ := 2 + t * I with w333378
  have w795422 : s.re = 2 := by simp [w333378]
  have h₀ : s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [w795422] at this
    norm_num at this
  have h₁ : s ≠ -1 := by
    intro h
    have := congrArg Complex.re h
    rw [w795422] at this
    norm_num at this
  have h := w439641 x hx s h₀ h₁
  have hnum := w039841 x hx s.re (by rw [w795422])
  have hden : 1 + t ^ 2 ≤ ‖s * (s + 1)‖ := by
    have hsq : ‖s * (s + 1)‖ ^ 2 = (4 + t ^ 2) * (9 + t ^ 2) := by
      rw [Complex.sq_norm, Complex.normSq_mul, Complex.normSq_apply, Complex.normSq_apply]
      simp [w333378]
      ring
    nlinarith [norm_nonneg (s * (s + 1)), sq_nonneg t]
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hx3 : (0 : ℝ) ≤ x ^ 3 + 9 * x := by
    have : (0 : ℝ) ≤ x := by linarith
    positivity
  calc ‖w262424 x s‖ ≤ ((x - 2) + (x - 1) * (2 : ℝ) ^ (s.re + 1) + x ^ (s.re + 1)) /
        ‖s * (s + 1)‖ := h
    _ ≤ (x ^ 3 + 9 * x) / ‖s * (s + 1)‖ := by gcongr ?_ / _
    _ ≤ (x ^ 3 + 9 * x) / (1 + t ^ 2) := by gcongr

theorem w395902 (x : ℝ) (hx : 2 ≤ x) (s : ℂ) (hs : s.re ≤ 2) (h₀ : s ≠ 0)
    (h₁ : s ≠ -1) : ‖w262424 x s‖ ≤ (x ^ 3 + 9 * x) / ‖s * (s + 1)‖ := by
  refine (w439641 x hx s h₀ h₁).trans ?_
  gcongr ?_ / _
  exact w039841 x hx s.re hs

end v359570
end Core
end v648205
