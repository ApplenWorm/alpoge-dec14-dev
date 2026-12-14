module
public import P.M47374
public import P.M95698

@[expose] public section

noncomputable section
namespace w439130.v447140
open MvPolynomial

theorem w955431 (d : ℕ) (f : Polynomial ℤ) (x y : ℤ) :
    w206100 (w742595 d f) x y = w206100 (w946152 d f) x y * x * y := by
  simp [w742595, w206100]

theorem w736692 {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e < Real.log B) :
    y ^ e < B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_lt_exp.mpr h

theorem w635714 {d ε a h lx lF w053395 w794754 off σ K N : ℝ} (hd : 2 ≤ d) (w316566 : ε ≤ 1) (w659569 : a ≤ h)
    (hxh : lx ≤ h) (hSB : (d + 2 - (2 + 2 / 3 * ε) - 2 * (ε / 12)) * h < off + N * σ)
    (hoff : off ≤ lF + lx + a + w794754) (hF : lF ≤ d * a + K + w053395) (hK : K + N * σ ≤ ε * a / 6) :
    a * (-2 - ε) < w053395 + w794754 := by
  have h5 : 0 ≤ (d - 1 - 5 / 6 * ε) * (h - a) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem w484251 (D t : ℕ) : w975574 (w591814 D t) D (2 + 2 / (3 * ((t : ℝ) + 1))) := by
  left
  set T : ℝ := (t : ℝ) + 1 with hT
  have w857782 : 1 ≤ T := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have w404670 : 0 < T := by linarith
  have w522544 : 0 < 2 / (3 * T) := by positivity
  set κ : ℝ := 2 + 2 / (3 * T) with hκ
  have w690720 : 2 ≤ κ := by linarith
  have w336326 : 0 < κ := by linarith
  refine ⟨w690720, ?_⟩
  set s : ℝ := 1 / κ with hs
  have hseq : s = 3 * T / (6 * T + 2) := by
    rw [hs, hκ]
    field_simp
    ring
  have hs1 : s ≤ 1 := by rw [hseq, div_le_one (by positivity)]; linarith
  set M : ℝ := 3 * T * (3 * T + 2) with hM
  have w646646 : 0 < M := by positivity
  set q : ℝ := 4 * s * (1 - s) with hq
  have w190203 : 0 ≤ q := mul_nonneg (by positivity) (by linarith)
  have hqa : q * (1 + 1 / M) = 1 := by
    rw [hq, hseq, hM]
    field_simp
    ring
  have w094685 : q ≤ 1 := by
    have : 0 ≤ q * (1 / M) := mul_nonneg w190203 (by positivity)
    nlinarith
  have w581103 : 1 + ((4 * (t + 1) ^ 2 : ℕ) : ℝ) * (1 / M) ≤ (1 + 1 / M) ^ (4 * (t + 1) ^ 2) :=
    one_add_mul_le_pow (by have : 0 ≤ 1 / M := by positivity
                           linarith) _
  have h4 : (19 : ℝ) / 15 ≤ 1 + ((4 * (t + 1) ^ 2 : ℕ) : ℝ) * (1 / M) := by
    have hc : ((4 * (t + 1) ^ 2 : ℕ) : ℝ) = 4 * T ^ 2 := by
      rw [hT]
      push_cast
      ring
    rw [hc, hM]
    have : (4 : ℝ) / 15 ≤ 4 * T ^ 2 * (1 / (3 * T * (3 * T + 2))) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hpow2 : 2 ≤ (1 + 1 / M) ^ (12 * (t + 1) ^ 2) := by
    have h12 : 12 * (t + 1) ^ 2 = 4 * (t + 1) ^ 2 * 3 := by ring
    rw [h12, pow_mul]
    have w164070 : (19 : ℝ) / 15 ≤ (1 + 1 / M) ^ (4 * (t + 1) ^ 2) := h4.trans w581103
    calc (2 : ℝ) ≤ (19 / 15) ^ 3 := by norm_num
      _ ≤ ((1 + 1 / M) ^ (4 * (t + 1) ^ 2)) ^ 3 := pow_le_pow_left₀ (by norm_num) w164070 3
  have hqm : q ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 := by
    have w313712 : q ^ (12 * (t + 1) ^ 2) * (1 + 1 / M) ^ (12 * (t + 1) ^ 2) = 1 := by
      rw [← mul_pow, hqa, one_pow]
    have w969545 : 0 ≤ q ^ (12 * (t + 1) ^ 2) := pow_nonneg w190203 _
    nlinarith
  have hdk : (D : ℝ) < 2 ^ (Nat.log 2 D + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) D
  have hn : w591814 D t = 12 * (t + 1) ^ 2 * (Nat.log 2 D + 1) + 2 := by
    unfold w591814
    ring
  have hpn : q ^ w591814 D t ≤ (1 / 2) ^ (Nat.log 2 D + 1) :=
    calc q ^ w591814 D t ≤ q ^ (12 * (t + 1) ^ 2 * (Nat.log 2 D + 1)) :=
          pow_le_pow_of_le_one w190203 w094685 (by omega)
      _ = (q ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 D + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 D + 1) := pow_le_pow_left₀ (pow_nonneg w190203 _) hqm _
  have w221092 : (D : ℝ) * q ^ w591814 D t ≤ 1 :=
    calc (D : ℝ) * q ^ w591814 D t ≤ D * (1 / 2) ^ (Nat.log 2 D + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg D)
      _ ≤ 2 ^ (Nat.log 2 D + 1) * (1 / 2) ^ (Nat.log 2 D + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  have w450747 : 4 * (κ - 1) = q * κ ^ 2 := by
    rw [hq, hs]
    field_simp
  calc (D : ℝ) * (4 * (κ - 1)) ^ w591814 D t = (D * q ^ w591814 D t) * κ ^ (2 * w591814 D t) := by
        rw [w450747, mul_pow, ← pow_mul]; ring
    _ ≤ 1 * κ ^ (2 * w591814 D t) := mul_le_mul_of_nonneg_right w221092 (by positivity)
    _ = κ ^ (2 * w591814 D t) := one_mul _

theorem w477964 (hF : w659245) (hP : w508174) : w732108 := by
  intro C hC d t hd f hfd hirr α hα S hS x y hx hy hxy w285666
  have w029106 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hX : (0 : ℝ) < |(x : ℝ)| := abs_pos.mpr (by exact_mod_cast hx)
  have w579870 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have w846707 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hF0 : w206100 (w946152 d f) x y ≠ 0 := w069626 hfd hd hirr x y hy.ne'
  obtain ⟨hG, hLc⟩ := hF d f hfd hd hirr
  have w831488 : 1 ≤ v804937 f := by
    rw [← w909631 d f]
    apply w981920
    intro h
    apply hF0
    rw [h]
    simp [w206100]
  have w445726 : 0 < v804937 f := by linarith
  have w341834 : 0 ≤ Real.log (v804937 f) := Real.log_nonneg w831488
  have hσ : 0 ≤ w990363 S :=
    Finset.sum_nonneg fun l hl => Real.log_nonneg (by exact_mod_cast (hS l hl).one_lt.le)
  have w203211 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set ε : ℝ := 1 / ((t : ℝ) + 1) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have w316566 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  have w003393 : ε * ((t : ℝ) + 1) = 1 := by rw [hε]; field_simp
  have hκ : (2 : ℝ) / (3 * ((t : ℝ) + 1)) = 2 / 3 * ε := by rw [hε]; field_simp
  have hβ : 1 / (((w149115 t : ℕ) : ℝ) + 1) = ε / 12 := by
    rw [hε, show ((w149115 t : ℕ) : ℝ) + 1 = 12 * ((t : ℝ) + 1) by unfold w149115; push_cast; ring]
    field_simp
  have hc0 : (0 : ℝ) ≤ (C (w591814 (d + 2) t) (d + 2) (w149115 t) : ℝ) := Nat.cast_nonneg _
  have w143865 : (0 : ℝ) ≤ (w591814 (d + 2) t : ℝ) := Nat.cast_nonneg _
  have hT : (w591566 C d t : ℝ) = ((d : ℝ) + 6) * ((C (w591814 (d + 2) t) (d + 2) (w149115 t) : ℝ) +
      8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) + 6 * ((t : ℝ) + 1) * (w591814 (d + 2) t : ℝ) := by
    unfold w591566; push_cast; ring
  have w146387 : 1 + Real.log (v804937 f) ≤ 1 + Real.log (v804937 f) + w990363 S := by linarith
  have w251034 : (C (w591814 (d + 2) t) (d + 2) (w149115 t) : ℝ) ≤ (w591566 C d t : ℝ) := by
    have : 0 ≤ ((d : ℝ) + 6) * (8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) + 6 * ((t : ℝ) + 1) * (w591814 (d + 2) t : ℝ) := by
      positivity
    rw [hT]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) hc0]
  have w613749 : (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (w591814 (d + 2) t : ℝ)) *
      (1 + Real.log (v804937 f) + w990363 S) ≤ ε * Real.log y := by
    have h1 : 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (w591814 (d + 2) t : ℝ) ≤ ε * (w591566 C d t : ℝ) := by
      rw [hT]
      have e : ε * (((d : ℝ) + 6) * ((C (w591814 (d + 2) t) (d + 2) (w149115 t) : ℝ) + 8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) +
          6 * ((t : ℝ) + 1) * (w591814 (d + 2) t : ℝ)) = ((d : ℝ) + 6) * (C (w591814 (d + 2) t) (d + 2) (w149115 t) : ℝ) * ε +
          (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (w591814 (d + 2) t : ℝ)) * (ε * ((t : ℝ) + 1)) := by ring
      rw [e, w003393]
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 6) hc0) hε0.le
      linarith
    calc _ ≤ ε * (w591566 C d t : ℝ) * (1 + Real.log (v804937 f) + w990363 S) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = ε * ((w591566 C d t : ℝ) * (1 + Real.log (v804937 f) + w990363 S)) := by ring
      _ ≤ ε * Real.log y := mul_le_mul_of_nonneg_left w285666 hε0.le
  have w511798 : Real.log 2 + Real.log (v804937 f) < ε * Real.log y := by
    have hW : (1 : ℝ) ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (w591814 (d + 2) t : ℝ) := by nlinarith
    have := mul_le_mul hW w146387 (by linarith) (by linarith)
    nlinarith
  obtain ⟨hoff, w219070⟩ := hP S hS (w206100 (w946152 d f) x y) x y hF0 hx hy.ne'
  have w094430 : 0 < ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) :=
    lt_of_lt_of_le (by positivity) w219070
  have w011886 : -(Real.log |(x : ℝ)| + Real.log y) ≤
      Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) := by
    have := Real.log_le_log (by positivity) w219070
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_mul hX.ne' (abs_pos.mpr hY.ne').ne',
      abs_of_pos hY] at this
    linarith
  have w592869 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have w150875 : |α| ≤ v804937 f := w529157 hfd (by omega) w029106 w831488 w592869
  have w573381 := w422515 (K := ℝ) hfd.le x y hY.ne'
  have w671926 : 0 < |α - x / y| := by
    refine abs_pos.mpr (sub_ne_zero.mpr fun heq => hF0 ?_)
    have : ((w206100 (w946152 d f) x y : ℤ) : ℝ) = 0 := by rw [w573381, ← heq, w592869, mul_zero]
    exact_mod_cast this
  apply w736692 hY (mul_pos w671926 w094430)
  rw [Real.log_mul w671926.ne' w094430.ne']
  by_cases h1 : |α - x / y| ≤ 1
  ·
    have w659569 : Real.log y ≤ Real.log (w696871 x y) :=
      Real.log_le_log hY (le_max_of_le_right (le_abs_self _))
    have hxh : Real.log |(x : ℝ)| ≤ Real.log (w696871 x y) := Real.log_le_log hX (le_max_left _ _)
    have w715928 : (C (w591814 (d + 2) t) (d + 2) (w149115 t) : ℝ) * (1 + Real.log (w859874 (w742595 d f))) ≤
        Real.log (w696871 x y) := by
      rw [hLc]
      calc _ ≤ (w591566 C d t : ℝ) * (1 + Real.log (v804937 f) + w990363 S) :=
            mul_le_mul w251034 w146387 (by linarith) (by linarith)
        _ ≤ Real.log y := w285666
        _ ≤ _ := w659569
    have w748697 : w206100 (w742595 d f) x y ≠ 0 := by
      rw [w955431]; exact mul_ne_zero (mul_ne_zero hF0 hx) hy.ne'
    have h2n : 2 ≤ w591814 (d + 2) t := Nat.le_add_left 2 _
    have w243701 : w975574 (w591814 (d + 2) t) (d + 2) (2 + 2 / (3 * ((t : ℝ) + 1))) := w484251 (d + 2) t
    have w963635 : w235207 (w591814 (d + 2) t) (d + 2) (2 + 2 / (3 * ((t : ℝ) + 1))) (1 / (((w149115 t : ℕ) : ℝ) + 1))
        (C (w591814 (d + 2) t) (d + 2) (w149115 t)) (w742595 d f) :=
      hC (w591814 (d + 2) t) (d + 2) (w149115 t) h2n (by omega) _ w243701 _ hG
    have hSB := w963635 S hS x y hxy w748697 w715928
    rw [w955431, hκ, hβ] at hSB
    push_cast at hSB
    have hrR : |(x : ℝ) / y| ≤ v804937 f + 1 := by
      have h := abs_add_le α ((x : ℝ) / y - α)
      rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
      linarith
    have hlip := w312723 hfd (by linarith : (1 : ℝ) ≤ v804937 f + 1) hrR (by linarith : |α| ≤ v804937 f + 1)
    rw [w592869, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
    have w213830 : |((w206100 (w946152 d f) x y : ℤ) : ℝ)| ≤
        (y : ℝ) ^ d * ((d : ℝ) * v804937 f * (v804937 f + 1) ^ d * |α - x / y|) := by
      rw [w573381, abs_mul, abs_pow, abs_of_pos hY]
      exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le d)
    have w372449 : (0 : ℝ) < d := by linarith
    have p1 : (0 : ℝ) < (y : ℝ) ^ d := pow_pos hY d
    have p2 : (0 : ℝ) < (d : ℝ) * v804937 f := mul_pos w372449 w445726
    have w042049 : (0 : ℝ) < (v804937 f + 1) ^ d := pow_pos (by linarith) d
    have w826719 : Real.log |((w206100 (w946152 d f) x y : ℤ) : ℝ)| ≤ (d : ℝ) * Real.log y +
        (Real.log d + Real.log (v804937 f) + (d : ℝ) * Real.log (v804937 f + 1)) + Real.log |α - x / y| := by
      have := Real.log_le_log (abs_pos.mpr (by exact_mod_cast hF0)) w213830
      rw [Real.log_mul p1.ne' (mul_pos (mul_pos p2 w042049) w671926).ne', Real.log_mul (mul_pos p2 w042049).ne' w671926.ne',
        Real.log_mul p2.ne' w042049.ne', Real.log_mul w372449.ne' w445726.ne', Real.log_pow, Real.log_pow] at this
      linarith
    have hN : (((w591814 (d + 2) t - 1 : ℕ) : ℕ) : ℝ) ≤ (w591814 (d + 2) t : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have w594884 : Real.log d + Real.log (v804937 f) + (d : ℝ) * Real.log (v804937 f + 1) +
        (((w591814 (d + 2) t - 1 : ℕ) : ℕ) : ℝ) * w990363 S ≤ ε * Real.log y / 6 := by
      have e1 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos w372449
      have e2 : Real.log (v804937 f + 1) ≤ 1 + Real.log (v804937 f) := by
        have := Real.log_le_log (by linarith) (show v804937 f + 1 ≤ 2 * v804937 f by linarith)
        rw [Real.log_mul two_ne_zero w445726.ne'] at this
        linarith
      have w694113 : (d : ℝ) * Real.log (v804937 f + 1) ≤ d * (1 + Real.log (v804937 f)) :=
        mul_le_mul_of_nonneg_left e2 w372449.le
      have w033666 : 12 * (d : ℝ) ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) := by
        linarith [sq_nonneg (d : ℝ), w372449]
      have w574061 : 0 ≤ (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) - 6 * ((d : ℝ) + 1)) * Real.log (v804937 f) :=
        mul_nonneg (by linarith [sq_nonneg (d : ℝ), w372449]) w341834
      have w727708 : 0 ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) * w990363 S := by positivity
      have w586233 : 0 ≤ (w591814 (d + 2) t : ℝ) * Real.log (v804937 f) := mul_nonneg w143865 w341834
      have w734877 := mul_le_mul_of_nonneg_right hN hσ
      linarith
    rw [abs_of_pos hY] at hoff
    exact w635714 w579870 w316566 w659569 hxh hSB hoff w826719 w594884
  ·
    push_neg at h1
    have w403622 : 0 < Real.log |α - x / y| := Real.log_pos h1
    have w965006 : -(Real.log 2 + Real.log (v804937 f)) - 2 * Real.log y ≤
        Real.log |α - x / y| + Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) := by
      by_cases h2 : |(x : ℝ)| ≤ 2 * v804937 f * y
      · have := Real.log_le_log hX h2
        rw [Real.log_mul (by positivity) hY.ne', Real.log_mul two_ne_zero w445726.ne'] at this
        linarith
      · push_neg at h2
        have habs : |(x : ℝ) / y| - |α| ≤ |α - x / y| := by
          rw [abs_sub_comm α]; exact abs_sub_abs_le_abs_sub _ _
        rw [abs_div, abs_of_pos hY] at habs
        have hL2 : v804937 f ≤ |(x : ℝ)| / (2 * y) := by rw [le_div_iff₀ (by positivity)]; linarith
        have e : |(x : ℝ)| / y - |(x : ℝ)| / (2 * y) = |(x : ℝ)| / (2 * y) := by field_simp; ring
        have w112245 : |(x : ℝ)| / (2 * y) ≤ |α - x / y| := by linarith
        have := Real.log_le_log (by positivity) w112245
        rw [Real.log_div hX.ne' (by positivity), Real.log_mul two_ne_zero hY.ne'] at this
        linarith
    linarith


theorem w231124 : w732108 := w477964 w328592 w629130

end w439130.v447140
