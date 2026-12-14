module
public import P.M39924

@[expose] public section

namespace w387988.v622112


theorem w968383 {p : ℕ} (hp : 10 ^ 40 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 4 ≤ (⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - 10 ^ 8 := by
  set x : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) with hx
  have w560937 : (10 : ℝ) ^ 10 = ((10 : ℝ) ^ 40) ^ (1 / 4 : ℝ) := by
    rw [show (10 : ℝ) ^ 40 = ((10 : ℝ) ^ 10) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have w709511 : (10 : ℝ) ^ 10 ≤ x := by
    rw [w560937, hx]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp) (by norm_num)
  have hfl : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
  norm_num at w709511 ⊢
  linarith

end w387988.v622112
