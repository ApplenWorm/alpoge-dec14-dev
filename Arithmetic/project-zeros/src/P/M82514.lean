module

public import P.M42569

@[expose] public section

noncomputable section

namespace w920300.v468098.w167928.w777880.Base

variable {T h Y w743383 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y w743383 Θ η s c K n)
include b

theorem v319926 {a ρ rr ν o w007838 M M' R₀ C₁ C₃ : ℝ} (ha : a = 7 / 5 * h) (w653026 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ)
    (hM' : M' = M * (rr + 1)) (hM1 : 1 ≤ M) (w221587 : 0 ≤ ν) (w557827 : ν ^ 2 ≤ M * w007838) (w116903 : 0 ≤ o) (w122121 : o ≤ 1)
    (w942115 : 0 ≤ rr) (w227885 : rr ≤ w743383) (w526816 : R₀ = 0 ∨ 1 ≤ R₀) (hR₀ : R₀ ≤ a * ρ * (12 * K * Θ ^ 4) + 3)
    (w939802 : R₀ ≤ h * T) (hC₁ : |C₁| ≤ K) :
    C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 + C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) +
        C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤
      (9 * |C₁| + |C₃| + 2) * h * M' * ρ * (w007838 + 1) := by
  have hT := b.w487912
  have w420040 := b.w398418
  have hΘ := b.w076532
  have w574062 := b.w052124
  have hK1 := b.w178812
  have hK0 : 0 ≤ K := by linarith
  have w423507 : 0 ≤ Θ := by linarith
  have w404670 : 0 ≤ T := by linarith
  have w215285 : 0 ≤ |C₁| := abs_nonneg _
  have w640605 : 0 ≤ w007838 := by
    by_contra hneg
    push_neg at hneg
    nlinarith [sq_nonneg ν]
  have w886484 : 1 ≤ M' := by rw [hM']; nlinarith
  have hP1 : 1 ≤ M' * ρ * (w007838 + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w886484 w653026) (by linarith)
  have w208363 : h ≤ h * M' * ρ * (w007838 + 1) := by
    have e : h * M' * ρ * (w007838 + 1) = h * (M' * ρ * (w007838 + 1)) := by ring
    rw [e]
    exact le_mul_of_one_le_right (by linarith) hP1
  have w966046 : 0 ≤ h * M' * ρ * (w007838 + 1) := by linarith
  have hsq : (ν + o + 1) ^ 2 ≤ 3 * (ν ^ 2 + o ^ 2 + 1) := by
    nlinarith [sq_nonneg (ν - o), sq_nonneg (ν - 1), sq_nonneg (o - 1)]
  have w687105 : o ^ 2 ≤ 1 := by nlinarith
  have w160817 : 0 ≤ M * w007838 := mul_nonneg (by linarith) w640605
  have hS : (ν + o + 1) ^ 2 ≤ 6 * M * (w007838 + 1) := by nlinarith
  have w965344 : 0 ≤ 7 / 5 * h * ρ * (rr + 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hQ : 7 / 5 * h * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 42 / 5 * (h * M' * ρ * (w007838 + 1)) := by
    rw [hM']
    calc 7 / 5 * h * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 7 / 5 * h * ρ * (rr + 1) * (6 * M * (w007838 + 1)) :=
          mul_le_mul_of_nonneg_left hS w965344
      _ = 42 / 5 * (h * (M * (rr + 1)) * ρ * (w007838 + 1)) := by ring
  have w038255 : C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 42 / 5 * (|C₁| * (h * M' * ρ * (w007838 + 1))) := by
    have w307765 : 0 ≤ a * ρ * (rr + 1) * (ν + o + 1) ^ 2 := by
      rw [ha]
      exact mul_nonneg w965344 (sq_nonneg _)
    calc C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 = C₁ * (a * ρ * (rr + 1) * (ν + o + 1) ^ 2) := by ring
      _ ≤ |C₁| * (a * ρ * (rr + 1) * (ν + o + 1) ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) w307765
      _ ≤ |C₁| * (42 / 5 * (h * M' * ρ * (w007838 + 1))) := mul_le_mul_of_nonneg_left (by rw [ha]; exact hQ) w215285
      _ = 42 / 5 * (|C₁| * (h * M' * ρ * (w007838 + 1))) := by ring
  have hb2 : K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) ≤ Θ ^ 8 := by
    have w472762 : 0 ≤ Θ ^ 4 := pow_nonneg w423507 4
    have hpos : 0 ≤ 12 * K * Θ ^ 4 + 1 := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) w472762) zero_le_one
    have s0 : 12 * K * Θ ^ 4 + 1 ≤ 12 * Θ * Θ ^ 4 + 1 := by nlinarith [mul_le_mul_of_nonneg_right w574062 w472762]
    have s1 : K * (12 * K * Θ ^ 4 + 1) ≤ Θ * (12 * Θ * Θ ^ 4 + 1) := mul_le_mul w574062 s0 hpos w423507
    have w624511 : Θ ^ 2 ≤ Θ ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have w886459 : 100 * Θ ^ 7 ≤ Θ ^ 8 := by
      have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hΘ (pow_nonneg w423507 7)
    have w407511 : 0 ≤ Θ ^ 7 := pow_nonneg w423507 7
    calc K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) ≤ Θ * (12 * Θ * Θ ^ 4 + 1) * (2 * Θ) :=
          mul_le_mul_of_nonneg_right s1 (by linarith)
      _ = 24 * Θ ^ 7 + 2 * Θ ^ 2 := by ring
      _ ≤ Θ ^ 8 := by linarith
  have w702740 : Θ ^ 8 ≤ h := ((b.w803538 (by norm_num)).trans b.w927737).trans b.w888788
  have w342257 : C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) ≤ h * M' * ρ * (w007838 + 1) := by
    rcases w526816 with h0 | h1
    · rw [h0]
      simp only [mul_zero, zero_mul, zero_div]
      exact w966046
    have hD : 140 ≤ a * ρ := by
      rw [ha]
      have := mul_le_mul_of_nonneg_left w653026 (by linarith : (0 : ℝ) ≤ 7 / 5 * h)
      linarith [b.w888788]
    have w262360 : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
    have hL : Real.log (2 * R₀) ≤ 2 * Θ := by
      have l1 : Real.log (2 * R₀) ≤ Real.log (2 * (h * T)) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) b.w882368.ne'] at l1
      have w079641 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith [b.w528980, b.w183412, b.w625377]
    have w542852 : R₀ / (a * ρ) ≤ 12 * K * Θ ^ 4 + 1 := by
      rw [div_le_iff₀ (by linarith)]
      have e : (12 * K * Θ ^ 4 + 1) * (a * ρ) = a * ρ * (12 * K * Θ ^ 4) + a * ρ := by ring
      rw [e]
      linarith
    have w844852 : 0 ≤ R₀ / (a * ρ) := div_nonneg (by linarith) (by linarith)
    have w597482 : 0 ≤ R₀ / (a * ρ) * Real.log (2 * R₀) := mul_nonneg w844852 w262360
    have hY : R₀ / (a * ρ) * Real.log (2 * R₀) ≤ (12 * K * Θ ^ 4 + 1) * (2 * Θ) :=
      mul_le_mul w542852 hL w262360 (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (pow_nonneg w423507 4)) zero_le_one)
    calc C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) = C₁ * (R₀ / (a * ρ) * Real.log (2 * R₀)) := by ring
      _ ≤ |C₁| * (R₀ / (a * ρ) * Real.log (2 * R₀)) := mul_le_mul_of_nonneg_right (le_abs_self _) w597482
      _ ≤ K * ((12 * K * Θ ^ 4 + 1) * (2 * Θ)) := mul_le_mul hC₁ hY w597482 hK0
      _ = K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) := by ring
      _ ≤ h * M' * ρ * (w007838 + 1) := (hb2.trans w702740).trans w208363
  have w474688 : 0 ≤ Real.log (h * T ^ 2) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le w420040 (one_le_pow₀ (by linarith)))
  have w420806 : Real.log (h * T ^ 2) ≤ 2 * Θ := by
    have e : h * T ^ 2 = (h * T) * T := by ring
    rw [e, Real.log_mul b.w882368.ne' (by linarith)]
    linarith [b.w528980, b.w458771, b.w183412]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have w367731 : (rr + 1) ^ 2 ≤ (2 * Θ) ^ 2 := pow_le_pow_left₀ hr1 (by linarith [b.w183412, b.w625377]) 2
  have w240912 : 0 ≤ T ^ 6 := pow_nonneg w404670 6
  have w019127 : 0 ≤ (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) := mul_nonneg (mul_nonneg (sq_nonneg _) w240912) w474688
  have w512847 : (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤ (2 * Θ) ^ 2 * T ^ 6 * (2 * Θ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right w367731 w240912) w420806 w474688 (mul_nonneg (sq_nonneg _) w240912)
  have w924906 : K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) ≤ T ^ 7 := by
    have e : K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) = 8 * K * Θ ^ 3 * T ^ 6 := by ring
    have w134156 : 0 ≤ Θ ^ 3 := pow_nonneg w423507 3
    have a1 : 8 * K * Θ ^ 3 ≤ 8 * Θ * Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_right w574062 w134156
      calc 8 * K * Θ ^ 3 = 8 * (K * Θ ^ 3) := by ring
        _ ≤ 8 * (Θ * Θ ^ 3) := by linarith
        _ = 8 * Θ * Θ ^ 3 := by ring
    have a2 : 8 * Θ * Θ ^ 3 ≤ Θ ^ 5 := by
      have w574061 : Θ ^ 5 = Θ * (Θ * Θ ^ 3) := by ring
      rw [w574061]
      have := mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ Θ) (mul_nonneg w423507 w134156)
      calc 8 * Θ * Θ ^ 3 = 8 * (Θ * Θ ^ 3) := by ring
        _ ≤ Θ * (Θ * Θ ^ 3) := this
    have a3 : Θ ^ 5 ≤ s := b.w803538 (by norm_num)
    have w376869 : 8 * K * Θ ^ 3 ≤ T := by linarith [b.w927737]
    rw [e]
    calc 8 * K * Θ ^ 3 * T ^ 6 ≤ T * T ^ 6 := mul_le_mul_of_nonneg_right w376869 w240912
      _ = T ^ 7 := by ring
  have w122025 : T ^ 7 ≤ h := (pow_le_pow_right₀ (by linarith) (by norm_num : 7 ≤ 100)).trans b.w712866
  have w000344 : C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤ h * M' * ρ * (w007838 + 1) := by
    calc C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)
        = C₁ * ((rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)) := by ring
      _ ≤ |C₁| * ((rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)) := mul_le_mul_of_nonneg_right (le_abs_self _) w019127
      _ ≤ K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) := mul_le_mul hC₁ w512847 w019127 hK0
      _ ≤ h * M' * ρ * (w007838 + 1) := (w924906.trans w122025).trans w208363
  have w316332 : (9 * |C₁| + |C₃| + 2) * h * M' * ρ * (w007838 + 1) =
      9 * (|C₁| * (h * M' * ρ * (w007838 + 1))) + |C₃| * (h * M' * ρ * (w007838 + 1)) + 2 * (h * M' * ρ * (w007838 + 1)) := by
    ring
  rw [w316332]
  have p1 := mul_nonneg w215285 w966046
  have p2 := mul_nonneg (abs_nonneg C₃) w966046
  linarith

end w920300.v468098.w167928.w777880.Base
