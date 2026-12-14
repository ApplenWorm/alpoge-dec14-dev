module

public import P.M51188
public import P.M09271

@[expose] public section

noncomputable section

namespace w920300.w502244.w321030

open w883580 w357961 w357961.w080701

theorem w642949 {Pl : Type} [Fintype Pl] {c : ℕ} (hc : c ≤ 2) (Y : w131897 → Pl → Fin (c + 1)) (hY : Loc Y)
    {J : ℝ} (w513829 : 4 ≤ J) (hs : ∀ π, v780494 (fun o => Y o π ≠ 0) ≤ 2 / J) :
    H Y ≤ Fintype.card Pl * (10 * Real.log J / J) := by
  classical
  have hloc : ∀ π, Loc fun ω => Y ω π := fun π => Loc.comp hY (fun f => f π)
  have w632629 : 0 < J := by linarith
  have w354342 : Real.exp 1 ≤ J := by linarith [Real.exp_one_lt_d9]
  have w006442 : 1 ≤ Real.log J := (Real.le_log_iff_exp_le w632629).2 w354342
  have w721131 : ∀ π, H (fun ω => Y ω π) ≤ 10 * Real.log J / J := by
    intro π
    have hF := w304879 (hloc π) (0 : Fin (c + 1))
    have hp0 : 0 ≤ v780494 (fun ω => Y ω π ≠ 0) := w357961.w080701.w063112.w814336 _
    have hp : v780494 (fun ω => Y ω π ≠ 0) ≤ 2 / J := hs π
    have ht : 2 / J ≤ 2⁻¹ := by rw [← one_div, div_le_div_iff₀ w632629 (by norm_num)]; linarith
    have w846707 : 0 < 2 / J := by positivity
    have hmono : Real.binEntropy (v780494 fun ω => Y ω π ≠ 0) ≤ Real.binEntropy (2 / J) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨w846707.le, ht⟩ hp
    have hcard0 : 0 ≤ Real.log (Fintype.card (Fin (c + 1)) : ℝ) := by
      rw [Fintype.card_fin]; exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos c)
    have hcard : Real.log (Fintype.card (Fin (c + 1)) : ℝ) ≤ Real.log J := by
      rw [Fintype.card_fin]
      have hc' : (c : ℝ) ≤ 2 := by exact_mod_cast hc
      exact Real.log_le_log (by positivity) (by push_cast; linarith)
    have w728137 : v780494 (fun ω => Y ω π ≠ 0) * Real.log (Fintype.card (Fin (c + 1)) : ℝ) ≤
        2 / J * Real.log J :=
      mul_le_mul hp hcard hcard0 w846707.le
    have h1t : 0 < 1 - 2 / J := by linarith
    have w239942 : 1 - (1 - 2 / J)⁻¹ ≤ Real.log (1 - 2 / J) := Real.one_sub_inv_le_log_of_pos h1t
    have w667311 : -(2 / J) ≤ (1 - 2 / J) * Real.log (1 - 2 / J) := by
      have := mul_le_mul_of_nonneg_left w239942 h1t.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ h1t.ne'] at this
      linarith
    have hlt : Real.log (2 / J) = Real.log 2 - Real.log J := Real.log_div (by norm_num) w632629.ne'
    have w203211 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have w427748 : Real.binEntropy (2 / J) ≤ 2 / J * Real.log J + 2 / J := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
      simp only [hlt]
      nlinarith [mul_nonneg w846707.le w203211]
    have hfin : 2 / J * Real.log J + 2 / J + 2 / J * Real.log J ≤ 10 * Real.log J / J := by
      rw [div_mul_eq_mul_div, le_div_iff₀ w632629]
      field_simp
      nlinarith
    linarith
  calc H Y ≤ ∑ π, H (fun ω => Y ω π) := w883580.w642949 Y hloc
    _ ≤ ∑ w423293 : Pl, 10 * Real.log J / J := Finset.sum_le_sum fun π _ => w721131 π
    _ = Fintype.card Pl * (10 * Real.log J / J) := by simp [Finset.sum_const, nsmul_eq_mul]

end w920300.w502244.w321030
