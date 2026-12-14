module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace w920300.v468098.v426013.w681378

theorem w343505 {x A₁ η : ℝ} (hx : 3 ≤ x) (hA₁ : 0 ≤ A₁) (w458178 : 0 < η) (w387727 : η ≤ 1) :
    Real.exp (-((⌊Real.log (x ^ (-A₁)) / η⌋ : ℤ) * η)) ≤ x ^ (A₁ + 2) := by
  have hx0 : 0 < x := by linarith
  have w463900 : Real.log (x ^ (-A₁)) = -A₁ * Real.log x := Real.log_rpow hx0 _
  set a := Real.log (x ^ (-A₁)) / η with ha
  have hfl : a - 1 < ((⌊a⌋ : ℤ) : ℝ) := Int.sub_one_lt_floor a
  have h2 : (a - 1) * η < ((⌊a⌋ : ℤ) : ℝ) * η := mul_lt_mul_of_pos_right hfl w458178
  have h3 : a * η = -A₁ * Real.log x := by rw [ha, div_mul_cancel₀ _ w458178.ne', w463900]
  have w667311 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have w437485 : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  rw [Real.rpow_def_of_pos hx0]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem w587554 {x A ℓ n : ℝ} {k : ℕ} (hk : (2 : ℝ) ^ k ≤ x ^ (2 * A + 2)) (w848249 : 4 ≤ A)
    (hL : 1 ≤ Real.log x) (hℓ : 1 ≤ ℓ) (hn : 100 * (6 * A + 8) * Real.log x ^ 2 * ℓ ^ 2 ≤ n) :
    100 * (((k + 1 : ℕ) : ℝ) + 1) * ℓ ≤ n := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hL
    linarith
  have hax : 0 < |x| := abs_pos.mpr hx0
  have h1 : (2 : ℝ) ^ k ≤ |x| ^ (2 * A + 2) :=
    hk.trans ((le_abs_self _).trans (Real.abs_rpow_le_abs_rpow _ _))
  have h2 : (k : ℝ) * Real.log 2 ≤ (2 * A + 2) * Real.log x := by
    have h := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow, Real.log_rpow hax, Real.log_abs] at h
  have w667311 : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w809222 : (k : ℝ) ≤ 3 * (A + 1) * Real.log x := by
    nlinarith [mul_le_mul_of_nonneg_left w667311.le w532320,
      mul_nonneg (by linarith : (0 : ℝ) ≤ A + 1) (by linarith : (0 : ℝ) ≤ Real.log x)]
  have w053627 : (k : ℝ) + 2 ≤ (3 * A + 5) * Real.log x := by nlinarith
  have hu : 1 ≤ Real.log x * ℓ := by nlinarith
  have hs1 : ((k : ℝ) + 2) * ℓ ≤ (3 * A + 5) * (Real.log x * ℓ) := by
    have h := mul_le_mul_of_nonneg_right w053627 (by linarith : (0 : ℝ) ≤ ℓ)
    linarith
  have w470346 : (6 * A + 8) * 1 ≤ (6 * A + 8) * (Real.log x * ℓ) :=
    mul_le_mul_of_nonneg_left hu (by linarith)
  have w344415 : (3 * A + 5) * (Real.log x * ℓ) ≤ (6 * A + 8) * (Real.log x * ℓ) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (6 * A + 8) * (Real.log x * ℓ) - (3 * A + 5))
      (by linarith : (0 : ℝ) ≤ Real.log x * ℓ)]
  push_cast
  nlinarith

theorem w943696 {x A T y n : ℝ} (hT : 100 ≤ T) (w083031 : T ≤ y) (hL : 2 ≤ Real.log x) (w848249 : 4 ≤ A)
    (hn : 100 * (6 * A + 8) * Real.log x ^ 2 * Real.log y ^ 2 ≤ n) :
    (100 * Real.log T) ^ 2 ≤ n := by
  have w404670 : 0 < T := by linarith
  have h1 : Real.log T ≤ Real.log y := Real.log_le_log w404670 w083031
  have h0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hsq : Real.log T * Real.log T ≤ Real.log y * Real.log y :=
    mul_le_mul h1 h1 h0 (le_trans h0 h1)
  have hL2 : 4 ≤ Real.log x ^ 2 := by nlinarith
  have hc : (10000 : ℝ) ≤ 100 * (6 * A + 8) * Real.log x ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 6 * A + 8 - 32)
      (by linarith : (0 : ℝ) ≤ Real.log x ^ 2 - 4)]
  have hy2 : 0 ≤ Real.log y ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hc hy2]

end w920300.v468098.v426013.w681378
