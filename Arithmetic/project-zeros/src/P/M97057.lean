module

public import P.M09698

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

private theorem w136451 (c' : ℕ) {T Θ w223642 : ℝ} (hΘ : 100 ≤ Θ)
    (w462571 : Θ ^ (4000 * (c' + 1)) ≤ T) (hR : 1 ≤ w223642) (w463900 : Real.log w223642 ≤ Θ ^ 2) :
    ∃ Q : ℕ, 1 ≤ Q ∧ w223642 * T ^ c' ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) / 2 := by
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w857782 : 1 ≤ T := le_trans (one_le_pow₀ w650868) w462571
  have w404670 : 0 < T := by linarith
  set s := T ^ (1 / 2000 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos w404670 _
  have w876940 : Θ ^ (2 * (c' + 1)) ≤ s := by
    have h1 : (Θ ^ (2 * (c' + 1))) ^ (2000 : ℕ) ≤ T := by
      rw [← pow_mul]; convert w462571 using 2; ring
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((2000 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
    rw [hs]; convert h2 using 2; norm_num
  have w099518 : (4000 : ℝ) * (c' + 1) ≤ s := by
    have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 9999) (c' + 1)
    have w715732 : (10000 : ℝ) ^ (c' + 1) ≤ Θ ^ (2 * (c' + 1)) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith) _
    norm_num at hb
    have hc : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
    nlinarith
  have w155282 : Θ ^ 2 ≤ s := le_trans (pow_le_pow_right₀ w650868 (by omega)) w876940
  have w931515 : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos hs0]
  have w154330 : Real.log T = 2000 * Real.log s := by
    rw [hs, Real.log_rpow w404670]; ring
  have hc : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
  set B := s * (1 + 2000 * c') with hB
  set X := max (w223642 * T ^ c') (Real.exp s) with hX
  have hX1 : 1 ≤ X := le_max_of_le_right (Real.one_le_exp hs0.le)
  have hXB : X ≤ Real.exp B := by
    refine max_le ?_ (Real.exp_le_exp.mpr (by nlinarith))
    have w221876 : 0 < w223642 := by linarith
    have e1 : w223642 * T ^ c' = Real.exp (Real.log w223642 + c' * Real.log T) := by
      rw [Real.exp_add, Real.exp_log w221876, Real.exp_nat_mul, Real.exp_log w404670]
    rw [e1, Real.exp_le_exp, w154330]
    nlinarith
  have w216735 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have w376242 : (⌈X⌉₊ : ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ X); linarith
  have w332728 : (0 : ℝ) < ⌈X⌉₊ := by linarith
  refine ⟨⌈X⌉₊, ?_, le_trans (le_max_left _ _) w216735, ?_, ?_⟩
  · exact_mod_cast (le_trans hX1 w216735)
  · rw [← Real.log_exp s]
    exact Real.log_le_log (Real.exp_pos s) (le_trans (le_max_right _ _) w216735)
  · have w344415 : T ^ (1 / 1000 : ℝ) = s ^ 2 := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
    have hl : Real.log (⌈X⌉₊ : ℝ) ≤ Real.log 2 + B := by
      calc Real.log (⌈X⌉₊ : ℝ) ≤ Real.log (2 * Real.exp B) :=
            Real.log_le_log w332728 (by linarith)
        _ = Real.log 2 + B := by rw [Real.log_mul (by norm_num) (Real.exp_pos B).ne', Real.log_exp]
    have w667311 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [w344415]
    have hm := mul_le_mul_of_nonneg_left w099518 hs0.le
    nlinarith

theorem w856023 (hH : w416668) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519),
    w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    (∀ (α : w536022 κ m) (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.w514595 sc Q (w437361 g i₀ kl w202795 α))) →
    ∀ w223642 : ℝ, 1 ≤ w223642 → Real.log w223642 ≤ Θ ^ 2 →
    ∃ (Q : ℕ) (_ : NeZero Q), w223642 * sc.T ^ c' ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 ∧
      Nonempty (∀ α : w536022 κ m, w.w514595 sc Q (w437361 g i₀ kl w202795 α)) := by
  refine ⟨0, 4000 * (c' + 1), ?_⟩
  intro w sc g _ ε Θ r κ m N _ ϖ i₀ kl w202795 hS w365556 w223642 hR w463900
  obtain ⟨Q, w146387, hQR, w328297, w109546⟩ := w136451 c' hS.w076532 hS.w241964 hR w463900
  have : NeZero Q := ⟨by omega⟩
  have w735590 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith [sc.w487912]) _
  have w404398 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  exact ⟨Q, inferInstance, hQR, w109546, ⟨fun α => (w365556 α Q w328297 w404398).some⟩⟩

end w920300.Filter
