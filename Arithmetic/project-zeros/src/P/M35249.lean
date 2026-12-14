module
public import P.M96641

@[expose] public section

noncomputable section

namespace w920300.v468098.w784141.w408135

theorem w434919 {h N M L P C D w725258 w007838 n T w553964 : ℝ} (hP : 1 ≤ P) (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 2 ≤ n)
    (hC : 1 ≤ C) (hh : 0 < h) (hD0 : 0 ≤ D) (hD : D ≤ h * M * w725258) (w148147 : 0 ≤ w725258) (w640605 : 0 ≤ w007838)
    (hL : M * (1200 * n + 1) * P ≤ 640000 * L) (hlg : 0 ≤ w553964) (hT : T ^ 6 * w553964 * 10 ^ 12 ≤ h) :
    N * (P * ((1200 * n + 1) * D + C * h * (M * (1200 * n + 1)) * (1202 * n) * (w007838 + 1) + h) + T ^ 6 * w553964) +
        3 * T ^ 6 * w553964 ≤ h * (N * L) * (10 ^ 12 * (C + 1) * (w725258 + n * w007838 + n)) := by
  have w595136 : 0 ≤ N := by linarith
  have hP0 : 0 ≤ P := by linarith
  have w646646 : 0 ≤ M := by linarith
  have hK0 : 0 ≤ 1200 * n + 1 := by linarith
  have w819175 : 0 ≤ C := by linarith
  have w143865 : 0 ≤ n := by linarith
  have w307765 : 0 ≤ h * N * M * (1200 * n + 1) * P :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hh.le w595136) w646646) hK0) hP0
  have h1 : N * (P * ((1200 * n + 1) * D)) ≤ h * N * M * (1200 * n + 1) * P * w725258 := by
    have w937162 : 0 ≤ N * P * (1200 * n + 1) := mul_nonneg (mul_nonneg w595136 hP0) hK0
    have := mul_le_mul_of_nonneg_left hD w937162
    calc N * (P * ((1200 * n + 1) * D)) = N * P * (1200 * n + 1) * D := by ring
      _ ≤ N * P * (1200 * n + 1) * (h * M * w725258) := this
      _ = h * N * M * (1200 * n + 1) * P * w725258 := by ring
  have w315479 : 1 ≤ M * (1200 * n + 1) := by nlinarith
  have w918801 : 1 ≤ M * (1200 * n + 1) * P := by nlinarith
  have h3 : N * (P * h) ≤ h * N * M * (1200 * n + 1) * P := by
    have w410857 : 0 ≤ N * P * h := mul_nonneg (mul_nonneg w595136 hP0) hh.le
    have := mul_le_mul_of_nonneg_left w315479 w410857
    calc N * (P * h) = N * P * h * 1 := by ring
      _ ≤ N * P * h * (M * (1200 * n + 1)) := this
      _ = h * N * M * (1200 * n + 1) * P := by ring
  have w240912 : 0 ≤ T ^ 6 * w553964 := mul_nonneg (by positivity) hlg
  have w294159 : T ^ 6 * w553964 ≤ h / 10 ^ 12 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have w789137 : 0 ≤ h / 10 ^ 12 := div_nonneg hh.le (by norm_num)
  have h4 : N * (T ^ 6 * w553964) + 3 * (T ^ 6 * w553964) ≤ h * N * M * (1200 * n + 1) * P := by
    have w807147 : N * h ≤ h * N * M * (1200 * n + 1) * P := by
      have := mul_le_mul_of_nonneg_left w918801 (mul_nonneg w595136 hh.le)
      calc N * h = N * h * 1 := by ring
        _ ≤ N * h * (M * (1200 * n + 1) * P) := this
        _ = h * N * M * (1200 * n + 1) * P := by ring
    have a1 : N * (T ^ 6 * w553964) ≤ N * (h / 10 ^ 12) := mul_le_mul_of_nonneg_left w294159 w595136
    have a2 : h / 10 ^ 12 ≤ N * (h / 10 ^ 12) := le_mul_of_one_le_left w789137 hN
    have a3 : N * (h / 10 ^ 12) = N * h / 10 ^ 12 := by ring
    have w560602 : 0 ≤ N * h := mul_nonneg w595136 hh.le
    linarith
  have hE : 0 ≤ w725258 + n * w007838 + n := by nlinarith [mul_nonneg w143865 w640605]
  have hX : 0 ≤ h * N * (10 ^ 12 * (C + 1) * (w725258 + n * w007838 + n)) :=
    mul_nonneg (mul_nonneg hh.le w595136) (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hE)
  have hR : h * N * M * (1200 * n + 1) * P * (1562500 * (C + 1) * (w725258 + n * w007838 + n)) ≤
      h * (N * L) * (10 ^ 12 * (C + 1) * (w725258 + n * w007838 + n)) := by
    have hL' := mul_le_mul_of_nonneg_left hL hX
    have e1 : h * N * M * (1200 * n + 1) * P * (1562500 * (C + 1) * (w725258 + n * w007838 + n)) =
        h * N * (10 ^ 12 * (C + 1) * (w725258 + n * w007838 + n)) * (M * (1200 * n + 1) * P) / 640000 := by ring
    have e2 : h * (N * L) * (10 ^ 12 * (C + 1) * (w725258 + n * w007838 + n)) =
        h * N * (10 ^ 12 * (C + 1) * (w725258 + n * w007838 + n)) * (640000 * L) / 640000 := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hL' (by norm_num)
  have w660186 : w725258 + 1202 * n * C * (w007838 + 1) + 2 ≤ 1562500 * (C + 1) * (w725258 + n * w007838 + n) := by
    nlinarith [mul_nonneg w819175 w148147, mul_nonneg (mul_nonneg w143865 w819175) w640605, mul_nonneg w143865 w640605,
      mul_nonneg w143865 w819175]
  have hfin := mul_le_mul_of_nonneg_left w660186 w307765
  have w694113 : N * (P * (C * h * (M * (1200 * n + 1)) * (1202 * n) * (w007838 + 1))) =
      1202 * n * C * (w007838 + 1) * (h * N * M * (1200 * n + 1) * P) := by ring
  have w033666 : N * (P * ((1200 * n + 1) * D + C * h * (M * (1200 * n + 1)) * (1202 * n) * (w007838 + 1) + h) +
      T ^ 6 * w553964) + 3 * T ^ 6 * w553964 = N * (P * ((1200 * n + 1) * D)) +
      N * (P * (C * h * (M * (1200 * n + 1)) * (1202 * n) * (w007838 + 1))) + N * (P * h) +
      (N * (T ^ 6 * w553964) + 3 * (T ^ 6 * w553964)) := by ring
  have w574061 : h * N * M * (1200 * n + 1) * P * (w725258 + 1202 * n * C * (w007838 + 1) + 2) =
      h * N * M * (1200 * n + 1) * P * w725258 + 1202 * n * C * (w007838 + 1) * (h * N * M * (1200 * n + 1) * P) +
      h * N * M * (1200 * n + 1) * P + h * N * M * (1200 * n + 1) * P := by ring
  rw [w033666, w694113]
  linarith

end w920300.v468098.w784141.w408135
