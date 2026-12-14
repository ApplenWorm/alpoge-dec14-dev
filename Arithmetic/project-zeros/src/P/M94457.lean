module
public import P.M03453

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w948924

open w883580 w357961 w903466 w920300.v477383 w920300.v468098

theorem v632250 : ∃ c : ℕ, ∀ {sc : w816080} {h η β Θ : ℝ} {r M : ℕ} {k₀ : ℤ}, v037641 h η β r k₀ →
    w502244.w579524 c Θ sc h η M → (w021946 β r : ℝ) ≤ Θ → 1 / β ≤ Θ →
    (3 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
    sc.T ≤ ((Real.toNNReal (w841399 h * w288658 β r) : ℝ≥0) : ℝ) ∧
    ((Real.toNNReal (w841399 h * w288658 β r) : ℝ≥0) : ℝ) ≤ sc.G ∧
    sc.G ^ 100 ≤ sc.ω.Λ ∧
    (((w288658 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (w021946 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
    w648824.v670591 sc 1 ≤ w648824.v670591 sc 5 ∧
    2 / ((Real.toNNReal (w841399 h * w288658 β r) : ℝ≥0) : ℝ) ≤ w648824.v670591 sc 5 ∧
    0 ≤ w648824.v670591 sc 5 := by
  refine ⟨3000, ?_⟩
  intro sc h η β Θ r M k₀ hN hE w076686 hβ
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : 1 ≤ sc.T := by linarith
  have w814361 : 0 < β := hN.w751549
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have w261043 : 1200 * (r : ℝ) ≤ (w021946 β r : ℝ) := by
    have h1 : 60 * (r : ℝ) / β ≤ (w021946 β r : ℝ) := Nat.le_ceil _
    have h2 : 1200 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ w814361]; nlinarith [hN.w496059]
    linarith
  have hΘ : (1200 : ℝ) ≤ Θ := by linarith
  have w156941 : 1200 * (r : ℝ) ≤ Θ := by linarith
  have w671688 : Θ ^ 3000 ≤ sc.T := hE.w412723
  have w828013 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg (by linarith) _) w671688 (by norm_num)
    have h2 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) = Θ ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [h2] at h1; exact h1
  have w134156 : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hsq : 1200 ≤ Θ ^ 2 := by nlinarith
  have w155282 : 1200 * Θ ≤ Θ ^ 3 := by
    calc 1200 * Θ ≤ Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right hsq (by linarith)
      _ = Θ ^ 3 := by ring
  have w893703 : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) w671688
  have w112154 : sc.T ≤ h := le_trans (le_self_pow₀ w857782 (by norm_num)) hE.w935568
  have hρ : (w288658 β r : ℝ) = (w021946 β r : ℝ) + 2 * r := by simp [w288658]
  have w653026 : (1200 : ℝ) ≤ (w288658 β r : ℝ) := by rw [hρ]; nlinarith
  have w013825 : (w288658 β r : ℝ) ≤ 2 * Θ := by rw [hρ]; nlinarith
  have w671926 : 0 ≤ w841399 h * w288658 β r :=
    mul_nonneg (by unfold w841399; linarith [hN.h_pos]) (Nat.cast_nonneg _)
  have hA : ((Real.toNNReal (w841399 h * w288658 β r) : ℝ≥0) : ℝ) = 7 / 5 * h * w288658 β r := by
    rw [Real.coe_toNNReal _ w671926]; rfl
  have w646872 : 100 ≤ h * sc.T := by nlinarith
  have hG : (h * sc.T) ^ 2 ≤ sc.G :=
    le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hE.w919198
  have w232560 : sc.T ≤ sc.G := sc.w935568
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; nlinarith
  · exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hE.w694232
  · have hinv : (((w288658 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      exact inv_le_one_of_one_le₀ (by linarith)
    have w492960 : ((2 * r : ℝ≥0) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    rw [w492960]; nlinarith
  · unfold w648824.v670591
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  · rw [hA]; unfold w648824.v670591
    have hinv : sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have hB : 2 * sc.T ≤ 7 / 5 * h * w288658 β r := by nlinarith
    have hB0 : 0 < 7 / 5 * h * (w288658 β r : ℝ) := by nlinarith
    rw [div_le_iff₀ hB0]
    calc (2 : ℝ) = sc.T⁻¹ * (2 * sc.T) := by field_simp
      _ ≤ sc.T⁻¹ * (7 / 5 * h * w288658 β r) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) * (7 / 5 * h * w288658 β r) := mul_le_mul_of_nonneg_right hinv hB0.le
  · unfold w648824.v670591
    exact Real.rpow_nonneg w404670.le _

end w920300.v468098.w948924
