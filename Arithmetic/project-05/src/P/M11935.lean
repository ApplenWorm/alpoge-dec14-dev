module
public import P.M76998
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace w387988

open w351061 Real

private lemma w688113 (m : ℕ) : 0 < w856042 m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma w479396 {n r : ℕ} (hr : 0 < r) (hn : n ≤ 4 * r) :
    log (n : ℝ) ≤ log 4 + log (r : ℝ) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [← Real.log_mul (by norm_num) hr'.ne']
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      linarith)
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn)

private lemma w087695 (C : ℕ → ℕ) (n : ℕ) :
    log (w451118 C n : ℝ) =
      (3 * (C (4 * n + 5) : ℝ) + 14) * log 3 + 2 * log (12 * (n : ℝ) + 18) := by
  unfold w451118
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  ring

private lemma w930730 (n : ℕ) :
    1 < log 3 ∧ log (1152 * π) ≤ 9 * log 2 + 2 * log 3 ∧
      log 2 + 2 * log 3 ≤ log (12 * (n : ℝ) + 18) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  · have h : log (1152 * π) ≤ log ((2 : ℝ) ^ 9 * 3 ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith [Real.pi_le_four])
    have e : log ((2 : ℝ) ^ 9 * 3 ^ 2) = 9 * log 2 + 2 * log 3 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      ring
    rwa [e] at h
  · have h : log ((2 : ℝ) * 3 ^ 2) ≤ log (12 * (n : ℝ) + 18) :=
      Real.log_le_log (by positivity) (by
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith)
    have e : log ((2 : ℝ) * 3 ^ 2) = log 2 + 2 * log 3 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      ring
    rwa [e] at h

theorem w921413 : w695188 := by
  intro hH C hC n a b c ha hb hab habc
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hη]
  have w143865 : (0 : ℝ) ≤ n := n.cast_nonneg
  have w117014 : 0 < η := by rw [hη]; positivity
  have w387727 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    linarith
  obtain ⟨W, hΔ, w159613, hN, hc⟩ := hH η w117014 a b c ha hb hab habc
  have hh := hC (4 * n + 5) W hΔ w159613
  have w036682 : (2 + η) * (1 / 2 + 1 / (((4 * n + 5 : ℕ) : ℝ) + 1)) = 1 + η := by
    rw [hη]
    push_cast
    field_simp
    ring
  have hε : η / (6 * (2 + η)) = 1 / (12 * (n : ℝ) + 18) := by
    rw [hη]
    field_simp
    ring
  have w376066 : log (η / (6 * (2 + η))) = -log (12 * (n : ℝ) + 18) := by
    rw [hε, one_div, Real.log_inv]
  rw [w376066, hε] at hc
  have w179243 : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have w455866 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  obtain ⟨w491648, hP, hL⟩ := w930730 n
  have w667311 := Real.log_two_lt_d9
  have w437485 := Real.log_two_gt_d9
  have hP0 : 0 ≤ log (1152 * π) :=
    Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have he0 : 0 ≤ 1 / (12 * (n : ℝ) + 18) := by positivity
  have he1 : 1 / (12 * (n : ℝ) + 18) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set L := log (12 * (n : ℝ) + 18)
  set w646443 := 1 / 2 * log (1152 * π) + 1 / (12 * (n : ℝ) + 18) / 2 - 1 / 2 - 1 / 2 * -L
    with w987767
  have w935293 : 0 ≤ w646443 := by rw [w987767]; linarith
  have w550548 : (2 + η) * w646443 ≤ 3 * w646443 := mul_le_mul_of_nonneg_right (by linarith) w935293
  have w557209 : (0 : ℝ) ≤ C (4 * n + 5) := (C (4 * n + 5)).cast_nonneg
  have w906346 : (2 + η) * (C (4 * n + 5) : ℝ) ≤ 3 * (C (4 * n + 5) : ℝ) * log 3 := by
    nlinarith
  have h1 : (2 + η) * w217776 W ≤
      (1 + η) * log (w445573 W : ℝ) + (2 + η) * (C (4 * n + 5) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hh (by linarith : (0 : ℝ) ≤ 2 + η)
    rw [mul_add, ← mul_assoc, w036682] at this
    exact this
  have w587115 := w479396 (w688113 (a * b * c)) hN
  have h2 : (1 + η) * log (w445573 W : ℝ) ≤
      (1 + η) * (log 4 + log (w856042 (a * b * c) : ℝ)) :=
    mul_le_mul_of_nonneg_left w587115 (by linarith)
  have h4 : (1 + η) * log (4 : ℝ) ≤ 2 * log 4 :=
    mul_le_mul_of_nonneg_right (by linarith) (by rw [w455866]; linarith)
  have w062432 : (0 : ℝ) < w856042 (a * b * c) := by exact_mod_cast w688113 _
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hK : (0 : ℝ) < (w451118 C n : ℝ) := by
    unfold w451118
    positivity
  have w137697 : log (c : ℝ) ≤ log (w451118 C n : ℝ) +
      log (w856042 (a * b * c) : ℝ) * (1 + η) := by
    rw [w087695]
    nlinarith
  rw [Real.rpow_def_of_pos w062432]
  calc (c : ℝ) = exp (log c) := (Real.exp_log hcpos).symm
    _ ≤ exp (log (w451118 C n : ℝ) + log (w856042 (a * b * c) : ℝ) * (1 + η)) :=
      Real.exp_le_exp.mpr w137697
    _ = (w451118 C n : ℝ) * exp (log (w856042 (a * b * c) : ℝ) * (1 + η)) := by
      rw [Real.exp_add, Real.exp_log hK]

end w387988
