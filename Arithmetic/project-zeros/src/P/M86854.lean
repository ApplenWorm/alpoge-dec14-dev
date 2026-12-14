module
public import P.M84578
public import P.M98563

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757.w361931

set_option maxHeartbeats 800000 in
theorem w755878 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ w329369 : ℕ, ∀ w364621 : ℕ, w329369 ≤ w364621 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), w535905 C cp ϑ A₁ a x η n m L side →
    ∀ (w201609 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (w700772 w938284 w172159 w750103 : ℝ),
    w755983 C cp A₁ a x η n m side w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 →
    ∀ (T h Y E ρ o ε U δ : ℝ), w071001 w364621 B x a n T h Y E ρ o ε U δ →
      (((N₀ * κ : ℕ) : ℝ) ≤ T ^ (1 / 2000 : ℝ)) ∧
      ((N' : ℝ) ≤ T ^ (1 / 2000 : ℝ)) ∧
      ((N'' : ℝ) ≤ T) ∧
      (((N₀ * κ : ℕ) : ℝ) * (h * (L * (m + 1)) * (m * (side * Real.log 2)) + h * (L * (m + 1)) * E) ≤ h * T / 4) ∧
      (h * (L * (r + 1) * N₀ * κ) * m * (side * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ) * X₁ C n m r side E ε ≤ h * T) ∧
      (C * N' * (100 + w172159 ^ C) ≤ T ^ (1 / 100 : ℝ)) ∧
      (N'' * (10 * (C * N' * (100 + w172159 ^ C)) + 300) ≤ T ^ (1 / 100 : ℝ)) ∧
      (10 * N'' * (C * N' * (C / T)) ≤ T ^ (-(1 / 2 : ℝ))) := by
  intro C cp ϑ A₁ a _
  obtain ⟨x₀, hx₀⟩ := w560592 C cp ϑ A₁ a
  refine ⟨⌈(20000 : ℝ) * w656684 C A₁ a⌉₊, fun w364621 w351557 B => ⟨max x₀ 100, fun x hx η n m L side h0 w201609 A r k₀ N₀ κ N' N''
    eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 hw T h Y E ρ o ε U δ hW => ?_⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, w624311, w584268, -, w445833, -, hN', w862039, hM, w910240, hn1, -, -, w670618, w660189, w374572⟩ :=
    hx₀ x (le_trans (le_max_left _ _) hx) η n m L side h0 w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 hw
  obtain ⟨P, hP⟩ : ∃ P, x ^ w656684 C A₁ a = P := ⟨_, rfl⟩
  rw [hP] at h5 w862039
  have w117650 : (100 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := h0.w050245
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hxP : x ≤ P := h1.trans (h2.trans (h3.trans (h4.trans h5)))
  have w431344 : (100 : ℝ) ≤ P := w117650.trans hxP
  have hP0 : (0 : ℝ) ≤ P := by linarith
  have w248363 : ∀ k : ℕ, 1 ≤ k → (100 : ℝ) ≤ P ^ k := fun k hk =>
    w431344.trans (by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ P) hk)
  have w857782 : (1 : ℝ) ≤ T := (one_le_pow₀ hx1).trans hW.w487912
  have w404670 : (0 : ℝ) < T := by linarith
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans hW.w712866
  have w767044 : (0 : ℝ) ≤ h := by linarith
  have w790002 : P ^ 10 ≤ T ^ (1 / 2000 : ℝ) := by
    have hk : 10 * w656684 C A₁ a ≤ (w364621 : ℝ) * (1 / 2000) := by
      have hc1 : (20000 : ℝ) * w656684 C A₁ a ≤ w364621 :=
        (Nat.le_ceil _).trans (by exact_mod_cast w351557)
      linarith
    have w462571 := w072787 hW.w487912 hx1 (by norm_num : (0 : ℝ) < 1 / 2000) hk
    rw [← hP, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
    convert w462571 using 2
    push_cast
    ring
  have w879478 : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w944431 : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hT : T ^ (1 / 2000 : ℝ) ≤ T := by
    simpa using Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num : (1 / 2000 : ℝ) ≤ 1)
  have w717890 : P ≤ P ^ 10 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ P) (by norm_num : 1 ≤ 10)
  have w392663 : P ^ 10 ≤ T := w790002.trans hT
  have w823810 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w502370 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have w341484 : (n : ℝ) ≤ x := by linarith
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast h0.w206267
  have hm : (m : ℝ) ≤ x := hmn.trans w341484
  have hm1 : (m : ℝ) + 1 ≤ x := by linarith
  have w478145 : 0 ≤ (side : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) w823810.le
  have w721173 : (side : ℝ) * Real.log 2 ≤ x := (mul_le_of_le_one_right (Nat.cast_nonneg _) w502370).trans w910240
  have w819175 : (0 : ℝ) ≤ C := by linarith [h0.w524779]
  have w095606 : C ≤ P := w660189.trans hxP
  have w716139 : (N' : ℝ) ≤ P := hN'.trans h5
  have w258206 : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1 h0.w879527.le).trans h0.w917391
  have hE : E ≤ x ^ 3 := hW.w435526.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) w341484 3)
  have w352252 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx1 (by norm_num)
  have w593114 : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
  have hxx : x * x = x ^ 2 := by ring
  have w647223 : ∀ k : ℕ, x ^ k ≤ P ^ k := fun k => pow_le_pow_left₀ hx0 hxP k
  have w376869 : 8 * P ^ 5 ≤ P ^ 10 := by
    have w095809 := w248363 5 (by norm_num)
    calc 8 * P ^ 5 ≤ P ^ 5 * P ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = P ^ 10 := by ring
  have hA : (N₀ : ℝ) * κ * L * (r + 1) ≤ P := by
    have hAn : N₀ * κ * L * (r + 1) ≤ L * (r + 1) * N₀ * κ * N' * (r + 1) := by
      have e : L * (r + 1) * N₀ * κ * N' * (r + 1) = N₀ * κ * L * (r + 1) * (N' * (r + 1)) := by ring
      rw [e]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    have hc := ((Nat.cast_le (α := ℝ)).mpr hAn).trans hM
    push_cast at hc
    exact hc.trans h5
  have w671926 : (0 : ℝ) ≤ (N₀ : ℝ) * κ * L * (r + 1) := by positivity
  have hA' : (N₀ : ℝ) * κ * L ≤ P :=
    (le_mul_of_one_le_right (by positivity) (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])).trans hA
  have w226095 : C * (N' : ℝ) ≤ P * P := mul_le_mul w095606 w716139 (Nat.cast_nonneg _) hP0
  have w852462 : 0 ≤ w172159 := by linarith
  have w988813 : 0 ≤ w172159 ^ C := Real.rpow_nonneg w852462 C
  have w715732 : 100 + w172159 ^ C ≤ P + P := add_le_add w431344 (w584268.trans h5)
  have w911673 : C * N' * (100 + w172159 ^ C) ≤ 2 * P ^ 3 := by
    calc C * N' * (100 + w172159 ^ C) ≤ P * P * (P + P) :=
          mul_le_mul w226095 w715732 (by linarith) (mul_nonneg hP0 hP0)
      _ = 2 * P ^ 3 := by ring
  have w074951 : 0 ≤ C * (N' : ℝ) * (100 + w172159 ^ C) :=
    mul_nonneg (mul_nonneg w819175 (Nat.cast_nonneg _)) (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (w624311.trans (h3.trans (h4.trans h5))).trans (w717890.trans w790002)
  · exact w716139.trans (w717890.trans w790002)
  · exact w862039.trans (w717890.trans w392663)
  · have hS : (m : ℝ) * (side * Real.log 2) + E ≤ 2 * x ^ 3 := by
      have : (m : ℝ) * (side * Real.log 2) ≤ x * x := mul_le_mul hm w721173 w478145 hx0
      linarith
    have w144144 : (0 : ℝ) ≤ 2 * x ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hx0 3)
    have w660186 : (N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E) ≤ T / 4 := by
      calc (N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E)
          ≤ (N₀ : ℝ) * κ * L * (m + 1) * (2 * x ^ 3) := mul_le_mul_of_nonneg_left hS (by positivity)
        _ ≤ P * x * (2 * x ^ 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hA' hm1 (by positivity) hP0) w144144
        _ ≤ P * P * (2 * P ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hxP hP0)
            (mul_le_mul_of_nonneg_left (w647223 3) (by norm_num)) w144144 (mul_nonneg hP0 hP0)
        _ = 2 * P ^ 5 := by ring
        _ ≤ T / 4 := by linarith
    calc _ = h * ((N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E)) := by push_cast; ring
      _ ≤ h * (T / 4) := mul_le_mul_of_nonneg_left w660186 w767044
      _ = h * T / 4 := by ring
  · have w277446 : ε * n ≤ 1 := by
      have hε := hW.w421817
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two] at hε
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (by linarith) 2
      calc ε * n ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hW.w130531
        _ ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hε hn2.le
        _ = 1 := inv_mul_cancel₀ hn2.ne'
    have w190203 : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
      mul_nonneg (mul_nonneg hW.w130531 (Nat.cast_nonneg _)) (sq_nonneg _)
    have hq : ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 := by
      have w344415 : ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ w478145 w721173 2
      calc ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ 1 * x ^ 2 :=
            mul_le_mul w277446 w344415 (sq_nonneg _) (by norm_num)
        _ = x ^ 2 := one_mul _
    have w495054 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) w341484 2
    have w226927 : 0 ≤ E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
      linarith [hW.w261260, sq_nonneg (n : ℝ)]
    have hWs : E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 ≤ 4 * x ^ 3 := by
      have : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ hx1
      linarith
    have hX : X₁ C n m r side E ε ≤ 4 * x ^ 4 := by
      have hc : C * (((m : ℝ) + 1) / (r + 1)) ≤ x := by
        calc C * (((m : ℝ) + 1) / (r + 1)) ≤ C * (4 / cp) := mul_le_mul_of_nonneg_left w670618 w819175
          _ = 4 * C / cp := by ring
          _ ≤ x := w374572
      unfold X₁
      refine (mul_le_mul_of_nonneg_right hc w226927).trans ?_
      calc x * (E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1) ≤ x * (4 * x ^ 3) :=
            mul_le_mul_of_nonneg_left hWs hx0
        _ = 4 * x ^ 4 := by ring
    have hB : (m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε ≤ 5 * x ^ 4 := by
      have : (m : ℝ) * (side * Real.log 2) ≤ x * x := mul_le_mul hm w721173 w478145 hx0
      linarith
    have w487051 : (N₀ : ℝ) * κ * L * (r + 1) * ((m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε) ≤ T := by
      have s1 := mul_le_mul_of_nonneg_left hB w671926
      have s2 : (N₀ : ℝ) * κ * L * (r + 1) * (5 * x ^ 4) ≤ P * (5 * P ^ 4) :=
        mul_le_mul hA (mul_le_mul_of_nonneg_left (w647223 4) (by norm_num)) (by positivity) hP0
      have w624511 : P * (5 * P ^ 4) ≤ T := by
        have e : P * (5 * P ^ 4) = 5 * P ^ 5 := by ring
        rw [e]
        linarith [w248363 5 (by norm_num)]
      exact s1.trans (s2.trans w624511)
    calc _ = h * ((N₀ : ℝ) * κ * L * (r + 1) * ((m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε)) := by
          ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left w487051 w767044
  · have w322482 : 2 * P ^ 3 ≤ P ^ 10 := by
      calc 2 * P ^ 3 ≤ P ^ 7 * P ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith [w248363 7 (by norm_num)]) (pow_nonneg hP0 3)
        _ = P ^ 10 := by ring
    exact w911673.trans (w322482.trans (w790002.trans w879478))
  · have w169846 : (300 : ℝ) ≤ P ^ 3 := by
      have w977972 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) w431344 3
      norm_num at w977972
      linarith
    have w660186 : 10 * (C * N' * (100 + w172159 ^ C)) + 300 ≤ 21 * P ^ 3 := by linarith
    have h7 : (N'' : ℝ) * (10 * (C * N' * (100 + w172159 ^ C)) + 300) ≤ P ^ 10 := by
      calc (N'' : ℝ) * (10 * (C * N' * (100 + w172159 ^ C)) + 300) ≤ P * (21 * P ^ 3) :=
            mul_le_mul w862039 w660186 (by linarith) hP0
        _ = 21 * P ^ 4 := by ring
        _ ≤ P ^ 6 * P ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith [w248363 6 (by norm_num)]) (pow_nonneg hP0 4)
        _ = P ^ 10 := by ring
    exact h7.trans (w790002.trans w879478)
  · have hnum : 10 * (N'' : ℝ) * C * N' * C ≤ T ^ (1 / 2 : ℝ) := by
      have e1 : (N'' : ℝ) * (C * N') ≤ P * (P * P) :=
        mul_le_mul w862039 w226095 (mul_nonneg w819175 (Nat.cast_nonneg _)) hP0
      have e2 : (N'' : ℝ) * (C * N') * C ≤ P * (P * P) * P :=
        mul_le_mul e1 w095606 w819175 (mul_nonneg hP0 (mul_nonneg hP0 hP0))
      calc 10 * (N'' : ℝ) * C * N' * C = 10 * ((N'' : ℝ) * (C * N') * C) := by ring
        _ ≤ 10 * (P * (P * P) * P) := by linarith
        _ = 10 * P ^ 4 := by ring
        _ ≤ P ^ 6 * P ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith [w248363 6 (by norm_num)]) (pow_nonneg hP0 4)
        _ = P ^ 10 := by ring
        _ ≤ T ^ (1 / 2 : ℝ) := w790002.trans w944431
    have w706548 : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) / T := by
      rw [show (-(1 / 2 : ℝ)) = 1 / 2 - 1 by norm_num, Real.rpow_sub w404670, Real.rpow_one]
    rw [w706548]
    calc 10 * (N'' : ℝ) * (C * N' * (C / T)) = (10 * (N'' : ℝ) * C * N' * C) / T := by ring
      _ ≤ T ^ (1 / 2 : ℝ) / T := div_le_div_of_nonneg_right hnum w404670.le

end w920300.v599355.w148757.w361931
