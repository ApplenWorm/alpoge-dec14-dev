import P.M75211
import P.M01568

noncomputable section
namespace w439130.w906888.w042895.v999155
open NumberField Module w439130.v896959 w439130.w906888

namespace w226634

variable {F : Type} [Field F] [NumberField F]

theorem w500956 (x : 𝓞 F) (hx : x ≠ 0) :
    w439130.v023688 (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 := w439130.F.w315140.w630491 x hx
  unfold w439130.v023688
  rw [max_eq_right h1]

theorem v934052 (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * w370835 x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold w370835
  rw [w500956 x hx, mul_div_cancel₀ _ hd.ne']

theorem w262823 (x : 𝓞 F) (hx : x ≠ 0) :
    w370835 x = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| / finrank ℚ F := by
  unfold w370835
  rw [w500956 x hx]

end w226634

open w226634 in
theorem w091134 : w226634 := by
  intro F _ _ x y hx hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlo, hhi⟩ := (w439130.F.w220073 F x y).2.2.2.2.2.1 hx
  refine ⟨?_, ?_, ?_, ?_, v934052 x hx⟩
  · rw [w262823 x hx]
    exact div_nonneg hlo hd.le
  · rw [w262823 x hx, div_le_iff₀ hd, mul_comm]
    exact hhi
  · rw [w262823 x hx, w262823 y hy, w262823 (x * y) (mul_ne_zero hx hy), ← add_div, map_mul,
      Int.cast_mul, abs_mul, Real.log_mul]
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx))
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hy))
  · intro k
    rw [w262823 x hx, w262823 (x ^ k) (pow_ne_zero k hx), map_pow, Int.cast_pow, abs_pow, Real.log_pow,
      mul_div_assoc]

end w439130.w906888.w042895.v999155
