module
public import P.M30681
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace w387988

open w351061

private theorem w177256 {a : ℕ} (ha : a ≠ 0) :
    Real.log (a.factorial : ℝ) ≤ a * Real.log a - a + Real.log a / 2 + 1 := by
  have w702062 : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
  have h1 : Stirling.stirlingSeq a ≤ Real.exp 1 / √2 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    have h := Stirling.stirlingSeq'_antitone (Nat.zero_le n)
    simpa using h
  have hpos : 0 < √(2 * a : ℝ) * (a / Real.exp 1) ^ a := by positivity
  have h2 : (a.factorial : ℝ) ≤ Real.exp 1 / √2 * (√(2 * a : ℝ) * (a / Real.exp 1) ^ a) := by
    rw [Stirling.stirlingSeq, div_le_iff₀ hpos] at h1
    exact h1
  have h3 : Real.exp 1 / √2 * (√(2 * a : ℝ) * (a / Real.exp 1) ^ a)
      = Real.exp 1 * √(a : ℝ) * (a / Real.exp 1) ^ a := by
    rw [Real.sqrt_mul (by norm_num)]
    have : (0 : ℝ) < √2 := by positivity
    field_simp
  calc Real.log (a.factorial : ℝ)
      ≤ Real.log (Real.exp 1 * √(a : ℝ) * (a / Real.exp 1) ^ a) :=
        Real.log_le_log (by positivity) (by rw [← h3]; exact h2)
    _ = 1 + Real.log a / 2 + a * (Real.log a - 1) := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_sqrt w702062.le,
          Real.log_pow, Real.log_div (by positivity) (by positivity), Real.log_exp]
    _ = _ := by ring

private theorem w182965 {m : ℕ} (hm : 10 ≤ m) :
    7 * (2 * m + 3) * (m + 1) + 20 ≤ 2 ^ (m + 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

private theorem w984193 {a b : ℕ} (ha : 1024 ≤ a) (hab : a ≤ b) :
    Real.log (a.factorial : ℝ) ≤ (padicValNat 2 a.factorial : ℝ) * (Real.log b - 9 / 10) := by
  have ha0 : a ≠ 0 := by omega
  have hm : 10 ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hlt : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have hle : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 ha0
  have hk := w326297 a
  set m := Nat.log 2 a
  set k := padicValNat 2 a.factorial
  have w724196 : 7 * (2 * m + 3) * (m + 1) + 20 ≤ 2 * a :=
    calc 7 * (2 * m + 3) * (m + 1) + 20 ≤ 2 ^ (m + 1) := w182965 hm
      _ = 2 * 2 ^ m := by ring
      _ ≤ 2 * a := by omega
  have w242362 : (7 * (2 * m + 3) * (m + 1) + 20 : ℝ) ≤ 2 * a := by exact_mod_cast w724196
  have w702062 : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha0
  have w942730 : (a : ℝ) ≤ k + m + 1 := by exact_mod_cast hk
  have w667311 := Real.log_two_lt_d9
  have w437485 := Real.log_two_gt_d9
  have w944736 : (10 : ℝ) ≤ m := by exact_mod_cast hm
  have w097866 : Real.log a < (m + 1) * Real.log 2 := by
    have h : (a : ℝ) < 2 ^ (m + 1) := by exact_mod_cast hlt
    calc Real.log a < Real.log ((2 : ℝ) ^ (m + 1)) := Real.log_lt_log w702062 h
      _ = (m + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have w679179 : (m : ℝ) * Real.log 2 ≤ Real.log a := by
    have h : ((2 : ℝ) ^ m) ≤ a := by exact_mod_cast hle
    calc (m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m) := by rw [Real.log_pow]
      _ ≤ Real.log a := Real.log_le_log (by positivity) h
  have w754179 : (10 : ℝ) * Real.log 2 ≤ m * Real.log 2 :=
    mul_le_mul_of_nonneg_right w944736 (by linarith)
  have hℓ : 9 / 10 ≤ Real.log a := by linarith
  have hm1 : (m + 1) * Real.log 2 ≤ (m + 1) * (7 / 10) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have w661334 : Real.log a ≤ 7 / 10 * (m + 1) := by linarith
  have w036682 : (m + 3 / 2) * Real.log a ≤ (m + 3 / 2) * (7 / 10 * (m + 1)) :=
    mul_le_mul_of_nonneg_left w661334 (by positivity)
  have hL : Real.log a ≤ Real.log b := Real.log_le_log w702062 (by exact_mod_cast hab)
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  calc Real.log (a.factorial : ℝ) ≤ a * Real.log a - a + Real.log a / 2 + 1 :=
        w177256 ha0
    _ ≤ (a - m - 1) * (Real.log a - 9 / 10) := by nlinarith
    _ ≤ k * (Real.log a - 9 / 10) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ k * (Real.log b - 9 / 10) := mul_le_mul_of_nonneg_left (by linarith) w532320


theorem w316375 {b : ℕ} (hb : 2 ^ 11000 ≤ b) {a : ℕ} (hab : a ≤ b) :
    Real.log (a.factorial : ℝ) ≤ (padicValNat 2 a.factorial : ℝ) * (Real.log b - 9 / 10) := by
  have w667311 := Real.log_two_gt_d9
  have w437485 := Real.log_two_lt_d9
  have hB : (7201 : ℝ) ≤ Real.log b := by
    have w457901 : ((2 : ℝ) ^ 11000) ≤ b := by exact_mod_cast hb
    calc (7201 : ℝ) ≤ 11000 * Real.log 2 := by linarith
      _ = Real.log ((2 : ℝ) ^ 11000) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log b := Real.log_le_log (by positivity) w457901
  rcases le_or_gt 1024 a with ha | ha
  · exact w984193 ha hab
  rcases le_or_gt a 1 with w350689 | w350689
  · rw [Nat.factorial_eq_one.mpr w350689]
    simp
  have ha0 : a ≠ 0 := by omega
  have hk : 1 ≤ padicValNat 2 a.factorial :=
    one_le_padicValNat_of_dvd (Nat.factorial_ne_zero a) (Nat.dvd_factorial (by norm_num) w350689)
  have w942730 : (1 : ℝ) ≤ padicValNat 2 a.factorial := by exact_mod_cast hk
  have w702062 : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha0
  have w350021 : (a : ℝ) ≤ 1024 := by exact_mod_cast ha.le
  have w122429 : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast w350689.le)
  have hℓ : Real.log a ≤ 7 := by
    have h : (a : ℝ) < 2 ^ 10 := by norm_num; exact_mod_cast ha
    have h' : Real.log a < 10 * Real.log 2 := by
      calc Real.log a < Real.log ((2 : ℝ) ^ 10) := Real.log_lt_log w702062 h
        _ = 10 * Real.log 2 := by rw [Real.log_pow]; norm_num
    linarith
  have w728137 : (a : ℝ) * Real.log a ≤ 1024 * 7 := mul_le_mul w350021 hℓ w122429 (by norm_num)
  calc Real.log (a.factorial : ℝ) ≤ a * Real.log a - a + Real.log a / 2 + 1 :=
        w177256 ha0
    _ ≤ Real.log b - 9 / 10 := by linarith
    _ ≤ (padicValNat 2 a.factorial : ℝ) * (Real.log b - 9 / 10) :=
        le_mul_of_one_le_left (by linarith) w942730

end w387988
