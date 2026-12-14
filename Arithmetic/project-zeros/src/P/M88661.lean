module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace w883580.v820467

open Filter

theorem w220287 {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, ∀ Y₀ ζ : ℝ, x ^ A ≤ Y₀ → x ^ (-(A / (3 * d))) ≤ ζ →
      Real.log (2 * Y₀) ≤ ε * Y₀ * ζ ^ (d + 1) := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have h1 : ∀ᶠ Y : ℝ in atTop, Real.log Y ≤ ε / 2 * Y ^ ((1 : ℝ) / 3) := by
    have hb := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).bound hε2
    filter_upwards [hb, eventually_ge_atTop 1] with Y hY w722820
    have hl : 0 ≤ Real.log Y := Real.log_nonneg w722820
    have hp : 0 ≤ Y ^ ((1 : ℝ) / 3) := by positivity
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg hp] at hY
  have h2 : ∀ᶠ Y : ℝ in atTop, Real.log 2 ≤ ε / 2 * Y ^ ((1 : ℝ) / 3) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul_atTop hε2).eventually_ge_atTop _
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h1.and (h2.and (eventually_gt_atTop 0)))
  filter_upwards [(tendsto_rpow_atTop hA).eventually_ge_atTop T, eventually_ge_atTop 1]
    with x w254762 hx1 Y₀ ζ hY hζ
  obtain ⟨w108215, w667311, w597482⟩ := hT Y₀ (w254762.trans hY)
  have hx0 : 0 ≤ x := by linarith
  have hxp : 0 < x := by linarith
  have w463900 : Real.log (2 * Y₀) ≤ ε * Y₀ ^ ((1 : ℝ) / 3) := by
    rw [Real.log_mul two_ne_zero w597482.ne']
    linarith
  have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have w354342 : -(2 * A / 3) ≤ -(A / (3 * d)) * ((d : ℝ) + 1) := by
    have e1 : A / (3 * d) * d = A / 3 := by field_simp
    have e2 : A / (3 * d) ≤ A / 3 :=
      div_le_div_of_nonneg_left hA.le (by norm_num) (by linarith)
    have w694113 : -(A / (3 * d)) * ((d : ℝ) + 1) = -(A / (3 * d) * d) - A / (3 * d) := by ring
    rw [w694113, e1]
    linarith
  have hz : x ^ (-(2 * A / 3)) ≤ ζ ^ (d + 1) := by
    have w462571 : (x ^ (-(A / (3 * d)))) ^ (d + 1) ≤ ζ ^ (d + 1) := by gcongr
    have hrw : (x ^ (-(A / (3 * d)))) ^ (d + 1) = x ^ (-(A / (3 * d)) * ((d : ℝ) + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
      push_cast
      ring_nf
    rw [hrw] at w462571
    exact (Real.rpow_le_rpow_of_exponent_le hx1 w354342).trans w462571
  have w570746 : Y₀ ^ ((1 : ℝ) / 3) ≤ Y₀ * x ^ (-(2 * A / 3)) := by
    have hxa : 0 < x ^ (2 * A / 3) := Real.rpow_pos_of_pos hxp _
    rw [Real.rpow_neg hx0, ← div_eq_mul_inv, le_div_iff₀ hxa]
    have w033666 : x ^ (2 * A / 3) = (x ^ A) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_mul hx0]
      ring_nf
    have w574061 : (x ^ A) ^ ((2 : ℝ) / 3) ≤ Y₀ ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hY (by norm_num)
    have w727708 : Y₀ ^ ((1 : ℝ) / 3) * Y₀ ^ ((2 : ℝ) / 3) = Y₀ := by
      rw [← Real.rpow_add w597482]
      norm_num
    have hc : 0 ≤ Y₀ ^ ((1 : ℝ) / 3) := by positivity
    calc Y₀ ^ ((1 : ℝ) / 3) * x ^ (2 * A / 3)
        ≤ Y₀ ^ ((1 : ℝ) / 3) * Y₀ ^ ((2 : ℝ) / 3) := by
          rw [w033666]; exact mul_le_mul_of_nonneg_left w574061 hc
      _ = Y₀ := w727708
  calc Real.log (2 * Y₀) ≤ ε * Y₀ ^ ((1 : ℝ) / 3) := w463900
    _ ≤ ε * (Y₀ * x ^ (-(2 * A / 3))) := mul_le_mul_of_nonneg_left w570746 hε.le
    _ ≤ ε * (Y₀ * ζ ^ (d + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz w597482.le) hε.le
    _ = ε * Y₀ * ζ ^ (d + 1) := by ring


end w883580.v820467
