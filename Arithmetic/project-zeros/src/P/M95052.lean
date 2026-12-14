module

public import P.M98749

@[expose] public section

noncomputable section
namespace w883580.v602443
open w357961 w357961.v746865 w903466

theorem w937378 {C : ℝ} (hC : 920 ≤ C) (k R H : ℕ) (hH : 1 ≤ k * R → 1 ≤ H) :
    200 * (((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R))) +
      720 * (((k : ℝ) * R) ^ 2 * Real.log (2 * H * ((k : ℝ) * R))) +
      10 * ((k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ w023137 C k R H := by
  unfold w023137
  have hL : 0 ≤ Real.log (2 * (H : ℝ)) := w598265 H
  rcases Nat.eq_zero_or_pos (k * R) with h0 | hpos
  · have w918091 : (k : ℝ) * R = 0 := by exact_mod_cast h0
    have h3 : (k : ℝ) ^ 3 * R ^ 2 = k     * ((k : ℝ) * R) ^ 2 := by ring
    have hz : (k : ℝ) ^ 3 * R ^ 2 = 0     := by rw [h3, w918091]; ring
    have e : C * (k : ℝ) ^ 3 * R ^ 2 *    Real.log (2 * H) = C * ((k : ℝ) ^ 3 * R ^ 2) * Real.log (2 * H) := by ring
    rw [e, hz, w918091]
    simp
  · have w942730 : (1 : ℝ) ≤ (k : ℝ) * R := by exact_mod_cast hpos
    have w119855 : (1 : ℝ) ≤ H := by exact_mod_cast hH hpos
    have hk : (1 : ℝ) ≤ k := by
      have : 1 ≤ k := Nat.pos_of_ne_zero fun    h => by simp [h] at hpos
      exact_mod_cast this
    have w857782 : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have hsplit : Real.log (2 * H * ((k : ℝ)    * R)) = Real.log (2 * H) + Real.log ((k : ℝ) * R) :=
      Real.log_mul (by positivity) (by positivity)
    have hle : Real.log ((k : ℝ) * R) ≤ Real.log (2 * ((k : ℝ) * R)) :=
      Real.log_le_log (by positivity) (by linarith)
    have w053627 : ((k : ℝ) * R) ^ 2 * Real.log (2 * H) ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by
      have : ((k : ℝ) * R) ^ 2 = k ^ 2 * R ^    2 := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_right _ hL
      have : (0 : ℝ) ≤ k ^ 2 * R ^ 2 := by positivity
      nlinarith
    have w828013 : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by positivity
    have w944431 : ((k : ℝ) * R) ^ 2 * Real.log (2 * H * ((k : ℝ) * R)) ≤
        ((k : ℝ) * R) ^ 2 * Real.log (2 * H)    + ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) := by
      rw [hsplit, mul_add]
      have := mul_le_mul_of_nonneg_left hle     (by positivity : (0 : ℝ) ≤ ((k : ℝ) * R) ^ 2)
      linarith
    have e1 : 920 * ((k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ C * ((k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H)) :=
      mul_le_mul_of_nonneg_right hC w828013
    have e2 : 920 * (((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R))) ≤
        C * (((k : ℝ) * R) ^ 2 * Real.log (2    * ((k : ℝ) * R))) := mul_le_mul_of_nonneg_right hC w857782
    have w694113 : (2 * (k : ℝ) * R) = 2 * ((k : ℝ) * R) := by ring
    rw [w694113]
    nlinarith

end w883580.v602443
