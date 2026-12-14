module
public import P.M47972

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580

theorem w205811 {x : ℝ} (h0 : 0 ≤ x) : x * Real.log x⁻¹ ≤ 2 * √x := by
  rcases h0.eq_or_lt with rfl | hx
  · simp
  · have hs : 0 < √x := Real.sqrt_pos.2 hx
    have hxs : x = √x ^ 2 := (Real.sq_sqrt h0).symm
    have w463900 : Real.log x⁻¹ = 2 * Real.log (√x)⁻¹ := by
      conv_lhs => rw [hxs]
      rw [← inv_pow, Real.log_pow]
      push_cast
      ring
    have h1 : Real.log (√x)⁻¹ ≤ (√x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
    have hss : √x ^ 2 * (√x)⁻¹ = √x := by field_simp
    have hss' : x * (√x)⁻¹ = √x := by
      calc x * (√x)⁻¹ = √x ^ 2 * (√x)⁻¹ := by rw [← hxs]
        _ = √x := hss
    rw [w463900]
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]

theorem w409189 {x : ℝ} (h1 : x < 1) : (1 - x) * Real.log (1 - x)⁻¹ ≤ x := by
  have hp : 0 < 1 - x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 hp)
  have hmul : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  nlinarith [mul_le_mul_of_nonneg_left h hp.le]

private theorem w116633 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.binEntropy x ≤ 3 * √x := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  have ha := w205811 h0
  have hb := w409189 (x := x) (by linarith)
  rw [Real.log_inv] at ha hb
  have hsq : √x ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.mul_self_sqrt h0, Real.sqrt_nonneg x]

theorem w101608 {x T u : ℝ} (h0 : 0 ≤ x) (hu : 0 ≤ u) (h12 : x ≤ 1 / 2) (hx : x ≤ 2 * u ^ 4)
    (w254762 : x * T ≤ √x) : w176568 x T ≤ 3 * u := by
  unfold w176568
  have hb := w116633 h0 h12
  have hsx : √x ≤ 2 * u ^ 2 := by
    rw [show 2 * u ^ 2 = √((2 * u ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u ^ 2)])
  rw [show 3 * u = √((3 * u) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith)

theorem w067379 {x T : ℝ} (h0 : 0 ≤ x) (hT : 0 ≤ T) (h : x * T ^ 2 ≤ 1) : x * T ≤ √x := by
  have hs : √x * T ≤ 1 := by
    rw [← Real.sqrt_one, ← Real.sqrt_sq hT, ← Real.sqrt_mul h0]
    exact Real.sqrt_le_sqrt h
  calc x * T = √x * (√x * T) := by rw [← mul_assoc, Real.mul_self_sqrt h0]
    _ ≤ √x * 1 := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg x)
    _ = √x := mul_one _

end w883580
