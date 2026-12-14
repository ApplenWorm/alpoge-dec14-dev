module
public import P.M22359

@[expose] public section

namespace w387988

open w351061 Real

private lemma w994180 {ε K K' : ℝ} (h : w481361 ε K) (hK : K ≤ K') : w481361 ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma w531475 (W : WeierstrassCurve ℤ) : 0 < (w445573 W : ℝ) := by
  unfold w445573 w537826
  exact_mod_cast Finset.prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    split_ifs <;> positivity

private lemma w607120 : log 6 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith

private lemma w465612 (m : ℕ) (k L : ℝ) :
    (k + (1 + 1 / (3 * (m : ℝ) + 8)) * (log 36 + L)) / (2 * (1 - 5 * (1 / (3 * (m : ℝ) + 8)))) =
      (3 * m + 8) / (6 * m + 6) * k + (1 / 2 + 1 / ((m : ℝ) + 1)) * (log 36 + L) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have w376869 : (3 * (m : ℝ) + 8) ≠ 0 := by positivity
  have w911673 : (6 * (m : ℝ) + 6) ≠ 0 := by positivity
  have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hden : 2 * (1 - 5 * (1 / (3 * (m : ℝ) + 8))) = (6 * m + 6) / (3 * m + 8) := by
    field_simp
    ring
  rw [hden]
  field_simp
  ring

theorem w326500 : w915303 := by
  intro w552858 K hK m W hΔ w159613
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : ((w108976 m : ℕ) : ℝ) + 1 = 3 * m + 8 := by
    simp only [w108976]
    push_cast
    ring
  set K' : ℝ := max ((K (w108976 m) : ℕ) : ℝ) 1 with hK'
  have hK1 : 1 ≤ K' := le_max_right _ _
  have w083233 : w481361 (1 / (3 * (m : ℝ) + 8)) K' := by
    rw [← hn]
    exact w994180 (hK (w108976 m)) (le_max_left _ _)
  have hε0 : 0 < 1 / (3 * (m : ℝ) + 8) := by positivity
  have w992630 : 1 / (3 * (m : ℝ) + 8) < 1 / 5 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h := w552858 _ K' hε0 w992630 hK1 w083233 W hΔ w159613
  have hN := w531475 W
  rw [Real.log_mul (by norm_num) hN.ne', w465612] at h
  have hC : ((w326222 K m : ℕ) : ℝ) = 2 * K' + 8 := by
    simp only [w326222, hK']
    push_cast
    ring
  rw [hC]
  have w137266 := w607120
  have w859713 : log 36 = 2 * log 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have w151664 : 0 < log 6 := Real.log_pos (by norm_num)
  have w532320 : 0 ≤ log K' := Real.log_nonneg hK1
  have w966832 : log K' ≤ K' - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have ha0 : 0 ≤ (3 * (m : ℝ) + 8) / (6 * m + 6) := by positivity
  have ha : (3 * (m : ℝ) + 8) / (6 * m + 6) ≤ 4 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have w522544 : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hδ : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hak : (3 * (m : ℝ) + 8) / (6 * m + 6) * log K' ≤ 4 / 3 * log K' :=
    mul_le_mul_of_nonneg_right ha w532320
  have w891390 : (1 / 2 + 1 / ((m : ℝ) + 1)) * log 36 ≤ 3 / 2 * log 36 :=
    mul_le_mul_of_nonneg_right (by linarith) (by rw [w859713]; linarith)
  nlinarith
