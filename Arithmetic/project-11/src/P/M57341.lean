import P.M79287

section

namespace w403962.w179356
open w702762 w403962.w179356.v534810

def w932337 (C : ℕ → ℕ) : Prop :=
    w848634 C ∧ w687192 C ∧ w156827 C ∧
  w921125 C ∧ w547393 C

theorem w024301 {a b : ℕ} (h : a ≤ b) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : a * x ^ t ≤ b * x ^ t :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.rpow_nonneg hx t)

end w403962.w179356

end
