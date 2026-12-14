module

public import Mathlib

@[expose] public section

noncomputable section
namespace w920300.v476373.w744892

theorem w273031 {d w809109 w608293 w808137 e₁ e G Λ M S₀ w384056 S : ℝ} (w110546 : 1 ≤ d) (hdc : d ≤ w809109) (hcM : w809109 ≤ M)
    (hR1 : 1 ≤ w608293) (w253493 : w608293 ≤ M) (hB0 : 0 ≤ w808137) (w332441 : w808137 ≤ M) (he₁ : 0 < e₁) (w728826 : e₁ ≤ 1)
    (w798799 : 1 ≤ e₁ * M ^ 3) (he : 0 < e) (he1 : e ≤ 1) (w526117 : 1 ≤ e * M) (w736210 : 0 ≤ G) (w121071 : G ≤ M) (hM : 100 ≤ M)
    (hΛ : M ^ 20 ≤ Λ) (w209012 : S₀ = d * (w608293 + 2))
    (w757326 : w384056 = d * w808137 + w809109 * d * S₀ * Real.log (2 * S₀ / e₁)) (hS : S = 2 * S₀ + G + 2 * e) :
    d * (8 * S₀ * d ^ 3 * w384056) / e ^ 3 ≤ Λ ∧
      d * (w384056 + G + w809109 * S * (2 * S / e)) / (e ^ 2 / (8 * S) * Λ) ≤ 1 / 2 := by
  have hM1 : 1 ≤ M := by linarith
  have w646646 : 0 < M := by linarith
  have w579870 : 0 ≤ d := by linarith
  have w944241 : d ≤ M := hdc.trans hcM
  have hc0 : 0 ≤ w809109 := by linarith
  have w030048 : 0 < S₀ := by rw [w209012]; positivity
  have w088742 : S₀ ≤ 3 * M ^ 2 := by rw [w209012]; nlinarith
  have w466867 : e₁⁻¹ ≤ M ^ 3 := by
    rw [inv_eq_one_div, div_le_iff₀ he₁]; linarith [mul_comm e₁ (M ^ 3)]
  have w278394 : e⁻¹ ≤ M := by
    rw [inv_eq_one_div, div_le_iff₀ he]; linarith [mul_comm e M]
  have w317679 : 0 ≤ e⁻¹ := inv_nonneg.2 he.le
  have w190203 : 0 < 2 * S₀ / e₁ := by positivity
  have w823810 : 0 ≤ Real.log (2 * S₀ / e₁) := Real.log_nonneg (by rw [le_div_iff₀ he₁]; nlinarith)
  have hq : 2 * S₀ / e₁ ≤ 6 * M ^ 5 := by
    rw [div_eq_mul_inv]
    calc 2 * S₀ * e₁⁻¹ ≤ (2 * (3 * M ^ 2)) * M ^ 3 :=
          mul_le_mul (by linarith) w466867 (inv_nonneg.2 he₁.le) (by positivity)
      _ = 6 * M ^ 5 := by ring
  have w463900 : Real.log (2 * S₀ / e₁) ≤ 6 * M ^ 5 := by
    have := Real.log_le_sub_one_of_pos w190203; linarith
  have w380042 : 0 ≤ w384056 := by rw [w757326]; positivity
  have w052490 : w384056 ≤ 19 * M ^ 9 := by
    rw [w757326]
    have h1 : d * w808137 ≤ M * M := mul_le_mul w944241 w332441 hB0 w646646.le
    have h2 : w809109 * d * S₀ * Real.log (2 * S₀ / e₁) ≤ M * M * (3 * M ^ 2) * (6 * M ^ 5) :=
      mul_le_mul (mul_le_mul (mul_le_mul hcM w944241 w579870 w646646.le) w088742 w030048.le (by positivity)) w463900 w823810
        (by positivity)
    have h3 : M * M ≤ M ^ 9 := by
      rw [← pow_two]; exact pow_le_pow_right₀ hM1 (by norm_num)
    have h4 : M * M * (3 * M ^ 2) * (6 * M ^ 5) = 18 * M ^ 9 := by ring
    linarith
  constructor
  · have hnum : d * (8 * S₀ * d ^ 3 * w384056) ≤ M * (8 * (3 * M ^ 2) * M ^ 3 * (19 * M ^ 9)) :=
      mul_le_mul w944241 (mul_le_mul (mul_le_mul (by linarith) (pow_le_pow_left₀ w579870 w944241 3) (by positivity)
        (by positivity)) w052490 w380042 (by positivity)) (by positivity) w646646.le
    have w118472 : (456 : ℝ) ≤ M ^ 2 := by nlinarith
    calc d * (8 * S₀ * d ^ 3 * w384056) / e ^ 3 = d * (8 * S₀ * d ^ 3 * w384056) * e⁻¹ ^ 3 := by
          rw [div_eq_mul_inv, inv_pow]
      _ ≤ (M * (8 * (3 * M ^ 2) * M ^ 3 * (19 * M ^ 9))) * M ^ 3 :=
          mul_le_mul hnum (pow_le_pow_left₀ w317679 w278394 3) (by positivity) (by positivity)
      _ = 456 * M ^ 18 := by ring
      _ ≤ M ^ 2 * M ^ 18 := mul_le_mul_of_nonneg_right w118472 (by positivity)
      _ = M ^ 20 := by ring
      _ ≤ Λ := hΛ
  · have w432643 : M ≤ M ^ 2 := by nlinarith
    have hSM : S ≤ 8 * M ^ 2 :=     by rw [hS]; linarith
    have hS0 : 0 < S := by rw [hS]; positivity
    have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
    have w109726 : 2 * S / e ≤ 16 * M ^ 3 := by
      rw [div_eq_mul_inv]
      calc 2 * S * e⁻¹ ≤ (2 * (8    * M ^ 2)) * M := mul_le_mul (by linarith) w278394 w317679 (by positivity)
        _ = 16 * M ^ 3 := by ring
    have w566966 : 0 ≤ 2 * S / e := by positivity
    have w234599 : w809109 * S * (2 * S / e) ≤ M * (8 * M ^ 2) * (16 * M ^ 3) :=
      mul_le_mul (mul_le_mul hcM    hSM hS0.le w646646.le) w109726 w566966 (by positivity)
    have w756733 : G ≤ M ^ 9 := w121071.trans (le_self_pow₀ hM1 (by norm_num))
    have w673184 : M ^ 6 ≤ M ^ 9 := pow_le_pow_right₀ hM1 (by norm_num)
    have w660186 : w384056 + G + w809109 * S * (2 * S / e) ≤ 148 * M ^ 9 := by nlinarith
    have w096747 : 0 ≤ w384056 + G + w809109 * S * (2 * S / e) := by positivity
    have hA : d * (w384056 + G + w809109 * S * (2 * S / e)) ≤ M * (148 * M ^ 9) := mul_le_mul w944241 w660186 w096747 w646646.le
    have w022956 : (2 * 9472 : ℝ) ≤ M ^ 6 := by
      have : (100 : ℝ) ^ 6 ≤ M ^    6 := pow_le_pow_left₀ (by norm_num) hM 6
      linarith
    have key : d * (w384056 + G + w809109 * S * (2 * S / e)) * (8 * S) * e⁻¹ ^ 2 ≤ Λ / 2 := by
      calc d * (w384056 + G + w809109 * S * (2 * S / e)) * (8 * S) * e⁻¹ ^ 2
          ≤ (M * (148 * M ^ 9))     * (8 * (8 * M ^ 2)) * M ^ 2 :=
            mul_le_mul (mul_le_mul  hA (by linarith) (by positivity) (by positivity))
              (pow_le_pow_left₀     w317679 w278394 2) (by positivity) (by positivity)
        _ = 9472 * M ^ 14 := by     ring
        _ ≤ M ^ 6 * M ^ 14 / 2 :=   by
          have := mul_le_mul_of_nonneg_right w022956 (pow_pos w646646 14).le
          linarith
        _ = M ^ 20 / 2 := by ring
        _ ≤ Λ / 2 := by linarith
    have w931477 : e ≠ 0 := he.ne'
    have w901280 : S ≠ 0 := hS0.ne'
    rw [div_le_iff₀ (by positivity)]
    have hk : 0 ≤ e ^ 2 / (8 * S)   := by positivity
    generalize d * (w384056 + G + w809109 * S * (2 * S / e)) = A at key ⊢
    have w759487 : A = A * (8 * S) * e⁻¹ ^ 2 * (e ^ 2 / (8 * S)) := by
      field_simp
    calc A = A * (8 * S) * e⁻¹ ^    2 * (e ^ 2 / (8 * S)) := w759487
      _ ≤ (Λ / 2) * (e ^ 2 / (8     * S)) := mul_le_mul_of_nonneg_right key hk
      _ = 1 / 2 * (e ^ 2 / (8 *     S) * Λ) := by ring

end w920300.v476373.w744892
