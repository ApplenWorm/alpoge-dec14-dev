module

public import P.M34784

@[expose] public section

namespace w920300.v468098.w167928.w093079

theorem w833548 {h N M n r r' ρ w050332 C₁ C₃ E D w521053 w371044 w310518 w043171 S eq eA e' ε L A K₁ : ℝ}
    (hh : 0 ≤ h) (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 1 ≤ n) (hr : 0 ≤ r) (hrn : r ≤ n) (hr' : 0 ≤ r')
    (hA : 0 ≤ A) (w646597 : r' ≤ A * n) (hρ : ρ = r' + 2 * r) (w614353 : 0 ≤ w050332) (hC₁ : 0 ≤ C₁) (w512983 : 0 ≤ C₃)
    (hE : 0 ≤ E) (w262360 : 0 ≤ L) (w831488 : L ≤ 1)
    (hD : D ≤ h * w521053 * (eq * L) + w050332 * h * M * (E + n ^ 2))
    (hS0 : 0 ≤ S) (hS : S ≤ r' + 1) (w226031 : S * w521053 = w371044) (w284395 : w310518 + w043171 = w371044)
    (w179911 : 0 ≤ w310518) (w939007 : w310518 ≤ M * (r' + 1) * r) (w577254 : 0 ≤ w043171) (hWp : w043171 ≤ M * (r' + 1) * r)
    (he'0 : e' ≤ eq) (w681963 : eq - e' ≤ 3 * r' + 2 * n) (w376931 : eA ≤ eq) (w703266 : eq - eA ≤ (w050332 + 9) * n + 3 * r')
    (hK₁ : 0 ≤ K₁) (hε : ε * n * (e' * L) ^ 2 ≤ K₁ * n ^ 2) :
    N * (S * D + C₁ * h * (M * (r' + 1)) * ρ * (w050332 * r + 1) + h - h * w310518 * e' * L) +
        C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2) + h ≤
      h * (N * w043171) * (eA * L) +
        ((6 * A + 11 + 2 * w050332) + C₁ * (A + 2) * (w050332 + 1) + 2 + C₃ * (1 + K₁)) * h * (M * (r' + 1) * N) *
          (E + n ^ 2) := by
  have w646646 : 0 ≤ M := by linarith
  have w595136 : 0 ≤ N := by linarith
  have w143865 : 0 ≤ n := by linarith
  have hr1 : 0 ≤ r' + 1 := by linarith
  have hF : 0 ≤ E + n ^ 2 := add_nonneg hE (sq_nonneg n)
  have w484146 : n ^ 2 ≤ E + n ^ 2 := by linarith
  have hMr : 0 ≤ M * (r' + 1) := mul_nonneg w646646 hr1
  have hB : 0 ≤ h * M * (r' + 1) := mul_nonneg (mul_nonneg hh w646646) hr1
  have hP : 0 ≤ h * M * (r' + 1) * N := mul_nonneg hB w595136
  have h1 : S * D ≤ h * (w310518 + w043171) * (eq * L) + w050332 * (h * M * (r' + 1) * (E + n ^ 2)) := by
    have hc : 0 ≤ w050332 * h * M * (E + n ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg w614353 hh) w646646) hF
    calc S * D ≤ S * (h * w521053 * (eq * L) + w050332 * h * M * (E + n ^ 2)) :=
          mul_le_mul_of_nonneg_left hD hS0
      _ = h * (S * w521053) * (eq * L) + S * (w050332 * h * M * (E + n ^ 2)) := by ring
      _ ≤ h * (S * w521053) * (eq * L) + (r' + 1) * (w050332 * h * M * (E + n ^ 2)) :=
          by linarith [mul_le_mul_of_nonneg_right hS hc]
      _ = h * (w310518 + w043171) * (eq * L) + w050332 * (h * M * (r' + 1) * (E + n ^ 2)) := by
          rw [w226031, ← w284395]; ring
  have h2 : h * w310518 * ((eq - e') * L) ≤ (3 * A + 2) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : (eq - e') * L ≤ (3 * A + 2) * n := by
      have : (eq - e') * L ≤ eq - e' := mul_le_of_le_one_right (by linarith) w831488
      linarith
    have a2 : w310518 ≤ M * (r' + 1) * n := w939007.trans (mul_le_mul_of_nonneg_left hrn hMr)
    calc h * w310518 * ((eq - e') * L) ≤ h * (M * (r' + 1) * n) * ((3 * A + 2) * n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left a2 hh) a1 (mul_nonneg (by linarith) w262360)
            (mul_nonneg hh (mul_nonneg hMr w143865))
      _ = (3 * A + 2) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h3 : h * w043171 * ((eq - eA) * L) ≤ (w050332 + 9 + 3 * A) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : (eq - eA) * L ≤ (w050332 + 9 + 3 * A) * n := by
      have : (eq - eA) * L ≤ eq - eA := mul_le_of_le_one_right (by linarith) w831488
      linarith
    have a2 : w043171 ≤ M * (r' + 1) * n := hWp.trans (mul_le_mul_of_nonneg_left hrn hMr)
    calc h * w043171 * ((eq - eA) * L) ≤ h * (M * (r' + 1) * n) * ((w050332 + 9 + 3 * A) * n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left a2 hh) a1 (mul_nonneg (by linarith) w262360)
            (mul_nonneg hh (mul_nonneg hMr w143865))
      _ = (w050332 + 9 + 3 * A) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h4 : C₁ * h * (M * (r' + 1)) * ρ * (w050332 * r + 1) ≤
      C₁ * (A + 2) * (w050332 + 1) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : ρ ≤ (A + 2) * n := by rw [hρ]; linarith
    have a2 : w050332 * r + 1 ≤ (w050332 + 1) * n := by
      have : w050332 * r ≤ w050332 * n := mul_le_mul_of_nonneg_left hrn w614353
      linarith
    have a0 : 0 ≤ w050332 * r + 1 := by have := mul_nonneg w614353 hr; linarith
    have a3 : ρ * (w050332 * r + 1) ≤ (A + 2) * n * ((w050332 + 1) * n) :=
      mul_le_mul a1 a2 a0 (mul_nonneg (by linarith) w143865)
    calc C₁ * h * (M * (r' + 1)) * ρ * (w050332 * r + 1)
        = C₁ * (h * M * (r' + 1)) * (ρ * (w050332 * r + 1)) := by ring
      _ ≤ C₁ * (h * M * (r' + 1)) * ((A + 2) * n * ((w050332 + 1) * n)) :=
          mul_le_mul_of_nonneg_left a3 (mul_nonneg hC₁ hB)
      _ = C₁ * (A + 2) * (w050332 + 1) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h5 : h ≤ h * M * (r' + 1) * n ^ 2 := by
    have hn2 : 1 ≤ n ^ 2 := by nlinarith
    have hm1 : 1 ≤ M * (r' + 1) := one_le_mul_of_one_le_of_one_le hM (by linarith)
    calc h ≤ h * (M * (r' + 1) * n ^ 2) :=
          le_mul_of_one_le_right hh (one_le_mul_of_one_le_of_one_le hm1 hn2)
      _ = h * M * (r' + 1) * n ^ 2 := by ring
  have w911673 : C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2) ≤
      C₃ * (1 + K₁) * (h * M * (r' + 1) * N * n ^ 2) := by
    calc C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2)
        ≤ C₃ * h * (M * (r' + 1)) * N * ((1 + K₁) * n ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg (mul_nonneg (mul_nonneg w512983 hh) hMr) w595136)
      _ = C₃ * (1 + K₁) * (h * M * (r' + 1) * N * n ^ 2) := by ring
  have hK : 0 ≤ (6 * A + 11 + w050332) + C₁ * (A + 2) * (w050332 + 1) + 2 + C₃ * (1 + K₁) := by
    have := mul_nonneg (mul_nonneg hC₁ (by linarith : (0 : ℝ) ≤ A + 2))
      (by linarith : (0 : ℝ) ≤ w050332 + 1)
    have := mul_nonneg w512983 (by linarith : (0 : ℝ) ≤ 1 + K₁)
    linarith
  have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w484146 hP) hK
  have e0 : h ≤ N * h := le_mul_of_one_le_left hh hN
  have e1 := mul_le_mul_of_nonneg_left h1 w595136
  have e2 := mul_le_mul_of_nonneg_left h2 w595136
  have w694113 := mul_le_mul_of_nonneg_left h3 w595136
  have w033666 := mul_le_mul_of_nonneg_left h4 w595136
  have w574061 := mul_le_mul_of_nonneg_left h5 w595136
  linarith

end w920300.v468098.w167928.w093079
