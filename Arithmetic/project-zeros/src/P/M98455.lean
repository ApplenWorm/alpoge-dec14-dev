module
public import P.M96641

@[expose] public section

noncomputable section

namespace w920300.v468098.w784141.w408135

theorem w181185 {N L n q z ε o w864910 : ℝ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hn : 2 ≤ n) (hnq : n ≤ q) (w333658 : 0 ≤ z)
    (hz : z ≤ q) (hε0 : 0 ≤ ε) (hε : ε ≤ 2) (w116903 : 0 ≤ o) (ho : o ≤ 1) (w180663 : 1000 ≤ w864910)
    (hnn : 10 ^ 5 * q * w864910 ^ 2 ≤ n ^ 2) :
    10 * Real.sqrt N * (ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1) * w864910 +
        100 * Real.sqrt (N * L * z) * w864910 ≤ n * Real.sqrt (N * L) := by
  have w262360 : (0 : ℝ) ≤ L := by linarith
  have w595136 : (0 : ℝ) ≤ N := by linarith
  have w143865 : (0 : ℝ) < n := by linarith
  have w662980 : (0 : ℝ) ≤ w864910 := by linarith
  have w350689 : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN
  have hb1 : (1 : ℝ) ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL
  rw [Real.sqrt_mul w262360 (n + 1), Real.sqrt_mul (mul_nonneg w595136 w262360) z, Real.sqrt_mul w595136 L]
  set a := Real.sqrt N
  set b := Real.sqrt L
  set s := Real.sqrt (n + 1)
  set t := Real.sqrt z
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have w846707 : 0 ≤ t := Real.sqrt_nonneg _
  have hu0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have w344415 : s ^ 2 = n + 1 := Real.sq_sqrt (by linarith)
  have hu2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (by linarith)
  have htu : t ≤ Real.sqrt q := Real.sqrt_le_sqrt hz
  have w993352 : 10 ^ 5 * n * w864910 ^ 2 ≤ n ^ 2 := by nlinarith [sq_nonneg w864910]
  have hlq : 10 ^ 5 * w864910 ^ 2 ≤ n := by nlinarith
  have hl : w864910 ≤ n / 10 ^ 8 := by nlinarith
  have hu : Real.sqrt q * w864910 ≤ n / 316 := by
    have h1 : (Real.sqrt q * w864910) ^ 2 ≤ (n / 316) ^ 2 := by
      rw [mul_pow, hu2]
      nlinarith
    nlinarith [mul_nonneg hu0 w662980]
  have hs : s * w864910 ≤ n / 200 := by
    have h1 : (s * w864910) ^ 2 ≤ (n / 200) ^ 2 := by
      rw [mul_pow, w344415]
      nlinarith [sq_nonneg w864910]
    nlinarith [mul_nonneg hs0 w662980]
  have ht : t * w864910 ≤ Real.sqrt q * w864910 := mul_le_mul_of_nonneg_right htu w662980
  have inner : 40 * w864910 + 10 * (s * w864910) + 100 * (t * w864910) ≤ n := by linarith
  have w055743 : 0 ≤ b := by linarith
  have e1 : ε * b * w864910 ≤ 2 * b * w864910 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε w055743) w662980
  have e2 : (o + 1) * w864910 ≤ 2 * b * w864910 :=
    mul_le_mul_of_nonneg_right (by linarith) w662980
  have w694113 := mul_le_mul_of_nonneg_left inner w055743
  have w516339 : 10 * (ε * b + b * s + o + 1) * w864910 + 100 * (b * t) * w864910 ≤ n * b := by nlinarith
  calc 10 * a * (ε * b + b * s + o + 1) * w864910 + 100 * (a * b * t) * w864910
      = a * (10 * (ε * b + b * s + o + 1) * w864910 + 100 * (b * t) * w864910) := by ring
    _ ≤ a * (n * b) := mul_le_mul_of_nonneg_left w516339 (by linarith)
    _ = n * (a * b) := by ring

end w920300.v468098.w784141.w408135
