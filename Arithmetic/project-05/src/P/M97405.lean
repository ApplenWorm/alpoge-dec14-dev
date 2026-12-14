import P.M51804

namespace w439130.v262029.w451509.w139836.w042895
open w439130.w000119

namespace w490228

theorem w067068 (q t : ℕ) : w596753 q t = 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
  simp only [w596753, w246861, v692232.w697493, v692232.w606390, v692232.w030278, v692232.w521774]
  ring

theorem w782286 (q : ℕ) : 6 * (q + 1) * (7 * q + 41) ≤ 50 * (q + 6) ^ 2 := by
  nlinarith [Nat.zero_le q]

end w490228

theorem w370675 : w490228 := by
  intro d q t
  have h1 := w490228.w782286 q
  have h2 : (t + 1) * (6 * (q + 1) * (7 * q + 41)) ≤ (t + 1) * (50 * (q + 6) ^ 2) :=
    Nat.mul_le_mul_left _ h1
  have h3 : q + 300 ≤ 50 * (q + 6) ^ 2 := by nlinarith [Nat.zero_le q]
  rw [w413758, w490228.w067068]
  nlinarith [h2, h3]

end w439130.v262029.w451509.w139836.w042895
