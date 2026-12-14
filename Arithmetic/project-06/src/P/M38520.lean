import P.M99069
import P.M34273
import P.M87355

namespace w461327

theorem w332822 {a e b : ℕ} (h : w908563.w403962 (w351061.w719260 2 a) (2 ^ e)) (h₁ : 9 ≤ e) (h₂ : e ≤ a)
    (h₃ : a + e + 36 ≤ b) : w908563.v419420 (2 ^ 2 ^ b) := mono (v118388 _ _ h) (v159485 h₁ h₂ h₃)

theorem v656763 : w908563.v419420 (2 ^ 2 ^ 2 ^ 20) :=
  w332822 (w968402 (w439130.w906888.v992012.w783305.w737428 10)) (by norm_num) (by norm_num) (by norm_num)

end w461327
