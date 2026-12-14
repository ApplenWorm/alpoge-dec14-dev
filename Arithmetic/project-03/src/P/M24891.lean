module
public import P.M04309

@[expose] public section

namespace w439130.v447140
open MvPolynomial

private theorem w812133 {d : ℕ} (hd : 1 ≤ d) (t : ℕ) : w433496 (w591814 d t) d (2 + 5 / (6 * ((t : ℝ) + 1))) := by
  unfold w433496
  have w857782 : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have w404670 : (t : ℝ) + 1 ≠ 0 := by linarith
  have w522544 : 0 < 5 / (6 * ((t : ℝ) + 1)) := by positivity
  have w084656 : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by linarith, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 5 / (6 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at w522544 w084656 ⊢
  have w336326 : (2 + δ) ≠ 0 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = δ ^ 2 / (2 + δ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hq : 4 * (2 + δ - 1) = (2 + δ) ^ 2 * (1 - x) := by
    rw [hx]
    field_simp
    ring
  have w190203 : 0 ≤ 1 - x := by
    have h1x : 1 - x = 4 * (2 + δ - 1) / (2 + δ) ^ 2 := by
      rw [hq]
      field_simp
    rw [h1x]
    exact div_nonneg (by linarith) (by positivity)
  have w978027 : 1 ≤ 12 * ((t : ℝ) + 1) ^ 2 * x := by
    have w429335 : 12 * ((t : ℝ) + 1) ^ 2 * x = 25 / (3 * (2 + δ) ^ 2) := by
      rw [hx, hδ]
      field_simp
      ring
    rw [w429335, le_div_iff₀ (by positivity)]
    nlinarith
  have w354342 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have w441559 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have w944736 : ((12 * (t + 1) ^ 2 : ℕ) : ℝ) = 12 * ((t : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  have w527694 : (1 - x) ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 :=
    calc (1 - x) ^ (12 * (t + 1) ^ 2) ≤ Real.exp (-x) ^ (12 * (t + 1) ^ 2) := pow_le_pow_left₀ w190203 w354342 _
      _ = Real.exp (((12 * (t + 1) ^ 2 : ℕ) : ℝ) * (-x)) := (Real.exp_nat_mul (-x) _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [w944736]; linarith)
      _ ≤ 1 / 2 := w441559
  have hdk : (d : ℝ) < 2 ^ (Nat.log 2 d + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hn : w591814 d t = 12 * (t + 1) ^ 2 * (Nat.log 2 d + 1) + 2 := by
    unfold w591814
    ring
  have hpn : (1 - x) ^ w591814 d t ≤ (1 / 2) ^ (Nat.log 2 d + 1) :=
    calc (1 - x) ^ w591814 d t ≤ (1 - x) ^ (12 * (t + 1) ^ 2 * (Nat.log 2 d + 1)) :=
          pow_le_pow_of_le_one w190203 (by linarith) (by omega)
      _ = ((1 - x) ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 d + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 d + 1) := pow_le_pow_left₀ (pow_nonneg w190203 _) w527694 _
  have w110546 : (d : ℝ) * (1 - x) ^ w591814 d t ≤ 1 :=
    calc (d : ℝ) * (1 - x) ^ w591814 d t ≤ d * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg d)
      _ ≤ 2 ^ (Nat.log 2 d + 1) * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  rw [hq, mul_pow, pow_mul]
  calc (d : ℝ) * (((2 + δ) ^ 2) ^ w591814 d t * (1 - x) ^ w591814 d t)
      = ((2 + δ) ^ 2) ^ w591814 d t * ((d : ℝ) * (1 - x) ^ w591814 d t) := by ring
    _ ≤ ((2 + δ) ^ 2) ^ w591814 d t * 1 := mul_le_mul_of_nonneg_left w110546 (by positivity)
    _ = ((2 + δ) ^ 2) ^ w591814 d t := mul_one _

private theorem w105338 (d t : ℕ) :
    (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) - 2 * (1 / (((w149115 t : ℕ) : ℝ) + 1)) =
      (d : ℝ) - 2 - 2 * (1 / (2 * ((t : ℝ) + 1))) := by
  unfold w149115
  push_cast
  have hT : (t : ℝ) + 1 ≠ 0 := by positivity
  have hT' : 12 * (t : ℝ) + 11 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem w017656 : w527992 := by
  intro C hT hS
  refine ⟨fun d t hd F hF => ?_, fun d t hd F hF => ?_⟩
  · unfold w285561
    intro x y hxy w713276 hC
    have h := hT (w591814 d t) d (w149115 t) (by unfold w591814; omega) hd _
      (Or.inl (w812133 (by omega) t)) F hF x y hxy w713276 hC
    rw [← w105338 d t]
    exact h
  · unfold w235207
    intro S hSp x y hxy w713276 hC
    have h := hS (w591814 d t) d (w149115 t) (by unfold w591814; omega) hd _
      (Or.inl (w812133 (by omega) t)) F hF S hSp x y hxy w713276 hC
    rw [← w105338 d t]
    exact h

end w439130.v447140
