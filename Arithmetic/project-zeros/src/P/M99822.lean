module

public import Mathlib

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928.w703493

theorem w676503 {h n r eA e' H M₀ N₃ W w850611 w696482 E₁ D ε₁ C₂ Θ : ℝ}
    (hh : 1 ≤ h) (hn : 2 ≤ n) (hr : 0 ≤ r) (hrn : r ≤ n) (hE : 0 ≤ E₁) (hN₃ : 1 ≤ N₃) (w140021 : 1 ≤ M₀) (hH : 1 ≤ H)
    (hC : 0 ≤ C₂) (w681963 : eA - n ≤ e') (w403499 : e' ≤ eA) (he0 : 0 ≤ e') (hε : 0 ≤ ε₁)
    (w277446 : ε₁ * n * (eA * Real.log 2) ^ 2 ≤ n ^ 2)
    (hD : D ≤ h * W * (eA * Real.log 2) + h * M₀ * E₁) (hW : H * W ≤ w850611 + r * M₀) (w718090 : r * eA ≤ H)
    (w819561 : 0 ≤ w850611) (hWr : w850611 ≤ r * (H * M₀)) (w716797 : w696482 ≤ e' * w850611)
    (hΘ : 100 ≤ Θ) (w398151 : D ≤ h * Θ) (w103056 : H ≤ Θ) (w812362 : M₀ ≤ Θ) (w105442 : N₃ ≤ Θ ^ 301) (w075696 : n ≤ Θ)
    (w641282 : C₂ ≤ Θ) :
    N₃ * (H * (D + h) - h * (e' * w850611 - w696482) * Real.log 2) +
          C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * Real.log 2) ^ 2) ≤
        N₃ * (h * w696482 * Real.log 2 + h * (H * M₀) * (E₁ + (3 + 2 * C₂) * n ^ 2)) ∧
      N₃ * (H * (D + h) - h * (e' * w850611 - w696482) * Real.log 2) +
          C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * Real.log 2) ^ 2) ≤ h * Θ ^ 350 := by
  have w262360 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w831488 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  set L2 := Real.log 2 with hL2
  have w152520 : 0 ≤ H := by linarith
  have w595136 : 0 ≤ N₃ := by linarith
  have w646646 : 0 ≤ M₀ := by linarith
  have w767044 : 0 ≤ h := by linarith
  have w143865 : 0 ≤ n := by linarith
  have w423507 : 0 ≤ Θ := by linarith
  have w650868 : 1 ≤ Θ := by linarith
  have w703266 : 0 ≤ eA := le_trans he0 w403499
  have w534046 : 0 ≤ H * M₀ := mul_nonneg w152520 w646646
  have w017120 : 0 ≤ h * L2 := mul_nonneg w767044 w262360.le
  have hn2 : 4 ≤ n ^ 2 := by nlinarith only [hn]
  have hq : ε₁ * n * (e' * L2) ^ 2 ≤ n ^ 2 := by
    have h1 : (e' * L2) ^ 2 ≤ (eA * L2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg he0 w262360.le) (mul_le_mul_of_nonneg_right w403499 w262360.le) 2
    exact le_trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg hε w143865)) w277446
  have w819175 : 0 ≤ C₂ * h * (H * M₀) * N₃ :=
    mul_nonneg (mul_nonneg (mul_nonneg hC w767044) w534046) w595136
  have f1 : C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * L2) ^ 2) ≤
      C₂ * h * (H * M₀) * N₃ * (2 * n ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hq]) w819175
  have a1 := mul_le_mul_of_nonneg_left hD w152520
  have w747348 := mul_le_mul_of_nonneg_left hW (mul_nonneg (mul_nonneg w767044 w703266) w262360.le)
  have c1 : w850611 * (eA - e') ≤ w850611 * n := mul_le_mul_of_nonneg_left (by linarith) w819561
  have c2 : w850611 ≤ n * (H * M₀) := hWr.trans (mul_le_mul_of_nonneg_right hrn w534046)
  have w915672 : w850611 * n ≤ n * (H * M₀) * n := mul_le_mul_of_nonneg_right c2 w143865
  have w905775 := mul_le_mul_of_nonneg_left (c1.trans w915672) w017120
  have d1 := mul_le_mul_of_nonneg_left w718090 (mul_nonneg w017120 w646646)
  have w966046 : 0 ≤ h * (H * M₀) * n ^ 2 := mul_nonneg (mul_nonneg w767044 w534046) (sq_nonneg n)
  have e1 := mul_le_mul_of_nonneg_right w831488.le w966046
  have e2 := mul_le_mul_of_nonneg_right (w831488.le.trans (by linarith : (1 : ℝ) ≤ n ^ 2))
    (mul_nonneg w767044 w534046)
  have w509288 : 1 ≤ M₀ * n ^ 2 := by nlinarith only [w140021, hn2]
  have w694113 := mul_le_mul_of_nonneg_left w509288 (mul_nonneg w152520 w767044)
  have hX : H * (D + h) - h * (e' * w850611 - w696482) * L2 - h * w696482 * L2 ≤
      h * (H * M₀) * E₁ + 3 * (h * (H * M₀) * n ^ 2) := by
    linarith only [a1, w747348, w905775, d1, e1, e2, w694113]
  have hX' := mul_le_mul_of_nonneg_left hX w595136
  refine ⟨by linarith only [hX', f1], ?_⟩
  have g1 : 0 ≤ h * (e' * w850611 - w696482) * L2 :=
    mul_nonneg (mul_nonneg w767044 (by linarith)) w262360.le
  have w704752 : h ≤ h * Θ := le_mul_of_one_le_right w767044 w650868
  have w706330 : D + h ≤ 2 * h * Θ := by linarith only [w398151, w704752]
  have w219528 : 0 ≤ 2 * h * Θ := mul_nonneg (by linarith) w423507
  have p1 : H * (D + h) ≤ Θ * (2 * h * Θ) :=
    (mul_le_mul_of_nonneg_left w706330 w152520).trans (mul_le_mul_of_nonneg_right w103056 w219528)
  have p2 : N₃ * (H * (D + h) - h * (e' * w850611 - w696482) * L2) ≤ N₃ * (Θ * (2 * h * Θ)) :=
    mul_le_mul_of_nonneg_left (by linarith only [p1, g1]) w595136
  have w042049 : N₃ * (Θ * (2 * h * Θ)) ≤ Θ ^ 301 * (Θ * (2 * h * Θ)) :=
    mul_le_mul_of_nonneg_right w105442 (mul_nonneg w423507 w219528)
  have w087246 : C₂ * H ≤ Θ * Θ := mul_le_mul w641282 w103056 w152520 w423507
  have w105579 : C₂ * H * M₀ ≤ Θ * Θ * Θ := mul_le_mul w087246 w812362 w646646 (mul_nonneg w423507 w423507)
  have w358612 : C₂ * H * M₀ * N₃ ≤ Θ * Θ * Θ * Θ ^ 301 :=
    mul_le_mul w105579 w105442 w595136 (mul_nonneg (mul_nonneg w423507 w423507) w423507)
  have w862949 : n ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ w143865 w075696 2
  have w343697 : C₂ * H * M₀ * N₃ * n ^ 2 ≤ Θ * Θ * Θ * Θ ^ 301 * Θ ^ 2 :=
    mul_le_mul w358612 w862949 (sq_nonneg n) (by positivity)
  have w330112 := mul_le_mul_of_nonneg_left w343697 (by linarith : (0 : ℝ) ≤ 2 * h)
  have r1 : Θ ^ 303 ≤ Θ ^ 306 := pow_le_pow_right₀ w650868 (by norm_num)
  have w047157 := mul_le_mul_of_nonneg_left r1 w767044
  have r2 : (4 : ℝ) ≤ Θ ^ 44 := le_trans (by linarith) (le_self_pow₀ w650868 (by norm_num))
  have w080042 : Θ ^ 350 = Θ ^ 306 * Θ ^ 44 := by ring
  have w773159 := mul_le_mul_of_nonneg_left r2 (mul_nonneg w767044 (pow_nonneg w423507 306))
  have s1 : Θ ^ 301 * (Θ * (2 * h * Θ)) = 2 * (h * Θ ^ 303) := by ring
  have s2 : Θ * Θ * Θ * Θ ^ 301 * Θ ^ 2 = Θ ^ 306 := by ring
  rw [s2] at w330112
  rw [s1] at w042049
  rw [w080042]
  linarith only [p2, w042049, f1, w330112, w047157, w773159]

end w920300.v468098.w167928.w703493
