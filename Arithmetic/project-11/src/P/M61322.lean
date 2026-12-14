import P.M92681
import P.M11322

section

noncomputable section
namespace w403962.w233010.w619976
open w357961

theorem w361870 : w157601 = 3 := by
  have h := w357961.w462433 2
  norm_num [Nat.doubleFactorial] at h
  simpa [w357961.w157601] using h

theorem w394891 : (3 + 4 * √w157601) * Real.pi ≤ 2000 := by
  rw [w361870]
  have s0 : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg 3
  have s2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s : √(3 : ℝ) ≤ 2 := by nlinarith
  have h := mul_le_mul (by linarith : 3 + 4 * √(3 : ℝ) ≤ 11) Real.pi_le_four
                             Real.pi_pos.le (by norm_num)
  linarith

theorem w196616 {A : v746865} (d : v622112 A) : d.w339979 2000 :=
  w303371 d w394891 (by norm_num)

end w403962.w233010.w619976
