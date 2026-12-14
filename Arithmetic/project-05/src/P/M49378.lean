import P.M51804

namespace w439130.v262029.w451509.w139836.w042895

private theorem w922581 {k n : ℕ} (h : 2 * k ≤ n) :
    2 * (4 ^ k - 1) ≤ 2 ^ (n + 1) := by
  have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  have hle : 2 ^ (2 * k) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
  rw [pow_succ]
  omega

theorem w918872 : w348103 := by
  intro d q t _
  unfold w697623 w413758 w000119.v692232.w671148 w000119.v692232.w030278
  calc 2 * (4 ^ ((w596753 q t + (q + 4) + 1) / 2) - 1)
      ≤ 2 ^ (w596753 q t + q + 5 + 1) := w922581 (by omega)
    _ ≤ 2 ^ (d + q + w596753 q t + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)

end w439130.v262029.w451509.w139836.w042895
