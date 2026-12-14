module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace w862880

private lemma w898785 {p T : ℕ} (hp : 2 ≤ p) (hT : p ^ 12 ≤ T) (hT₀ : 2 ^ 800 ≤ T) :
    0 < (T : ℝ) ∧ 800 * Real.log 2 ≤ Real.log T ∧ 12 * Real.log p ≤ Real.log T ∧
      (Nat.log 2 p : ℝ) ≤ 2 * Real.log p ∧ 0 ≤ Real.log p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have w404670 : (0 : ℝ) < T := by
    have : 0 < T := lt_of_lt_of_le (by positivity) hT₀
    exact_mod_cast this
  refine ⟨w404670, ?_, ?_, ?_, ?_⟩
  · have h := Real.log_le_log (by positivity) (show (2 : ℝ) ^ 800 ≤ T by exact_mod_cast hT₀)
    rw [Real.log_pow] at h
    exact_mod_cast h
  · have h := Real.log_le_log (by positivity) (show (p : ℝ) ^ 12 ≤ T by exact_mod_cast hT)
    rw [Real.log_pow] at h
    exact_mod_cast h
  · have h2 : (2 : ℝ) ^ Nat.log 2 p ≤ p := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 := Real.log_two_gt_d9
    have h5 : (0 : ℝ) ≤ Nat.log 2 p := Nat.cast_nonneg _
    nlinarith
  · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))

theorem w825463 {p T : ℕ} (hp : 2 ≤ p) (hT : p ^ 12 ≤ T)
    (hT₀ : 2 ^ 800 ≤ T) :
    2 ^ 40 ≤ T / (2 * p) ∧ 2 * p < T / (2 * p) / 8 := by
  have h1 : 2 ^ 40 * (2 * p) ≤ T := by
    rcases lt_or_ge p (2 ^ 41) with h | h
    · calc 2 ^ 40 * (2 * p) ≤ 2 ^ 40 * (2 * 2 ^ 41) := by gcongr
        _ = 2 ^ 82 := by norm_num
        _ ≤ T := (Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hT₀
    · calc 2 ^ 40 * (2 * p) = 2 ^ 41 * p := by ring
        _ ≤ p * p := Nat.mul_le_mul_right _ h
        _ = p ^ 2 := by ring
        _ ≤ p ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
        _ ≤ T := hT
  have h2 : (2 * p + 1) * 8 * (2 * p) ≤ T := by
    have w754179 : 2 ^ 10 ≤ p ^ 10 := Nat.pow_le_pow_left hp 10
    have h3 : p ^ 2 * 2 ^ 10 ≤ p ^ 2 * p ^ 10 := Nat.mul_le_mul_left _ w754179
    calc (2 * p + 1) * 8 * (2 * p) = 32 * p ^ 2 + 16 * p := by ring
      _ ≤ p ^ 2 * 2 ^ 10 := by nlinarith
      _ ≤ p ^ 2 * p ^ 10 := h3
      _ = p ^ 12 := by ring
      _ ≤ T := hT
  have hp0 : 0 < 2 * p := by omega
  refine ⟨(Nat.le_div_iff_mul_le hp0).2 h1, ?_⟩
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by norm_num), Nat.le_div_iff_mul_le hp0]
  exact h2

theorem w361800 {p l T : ℕ} (hp : 2 ≤ p) (hT : p ^ 12 ≤ T) (hT₀ : 2 ^ 800 ≤ T)
    (hl : T ≤ 17 * p * l) :
    10 * (p : ℝ) ^ 2 * (Nat.log 2 p + 2) * (2 + Real.log T) ^ 2 ≤ (l : ℝ) ^ ((1 : ℝ) / 4) := by
  obtain ⟨w404670, hx0, hxp, hk, w800614⟩ := w898785 hp hT hT₀
  have w203211 := Real.log_two_gt_d9
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  set x := Real.log T with hx
  set k : ℝ := (Nat.log 2 p : ℝ) with w082246
  have w532320 : 0 ≤ k := Nat.cast_nonneg _
  have hx1 : 1 ≤ x := by linarith
  set B := 10 * (p : ℝ) ^ 2 * (k + 2) * (2 + x) ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  set s := Real.exp (x / 4) with hs
  have hs0 : 0 < s := Real.exp_pos _
  have w122819 : s ^ 4 = T := by
    rw [hs, ← Real.exp_nat_mul]
    have : ((4 : ℕ) : ℝ) * (x / 4) = x := by push_cast; ring
    rw [this, hx, Real.exp_log w404670]
  have hp3 : (p : ℝ) ^ 3 ≤ s := by
    rw [← pow_le_pow_iff_left₀ (by positivity) hs0.le (by norm_num : (4 : ℕ) ≠ 0), w122819]
    have : ((p : ℝ) ^ 3) ^ 4 = ((p ^ 12 : ℕ) : ℝ) := by push_cast; ring
    rw [this]
    exact_mod_cast hT
  have hkx : k + 2 ≤ 2 + x := by linarith
  have hC : 170000 * (2 + x) ^ 12 ≤ s := by
    have hpos : 0 < 170000 * (2 + x) ^ 12 := by positivity
    rw [hs, ← Real.log_le_iff_le_exp hpos, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    have w276589 : Real.log 170000 ≤ 18 * Real.log 2 := by
      calc Real.log 170000 ≤ Real.log (2 ^ 18) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 18 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have w157548 := Real.log_le_sub_one_of_pos (show 0 < (2 + x) / 1024 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at w157548
    have w890781 : Real.log 1024 = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]
      norm_num
    rw [w890781] at w157548
    push_cast
    linarith
  have hC' : 170000 * (k + 2) ^ 4 * (2 + x) ^ 8 ≤ s := by
    have : (k + 2) ^ 4 ≤ (2 + x) ^ 4 := by gcongr
    calc 170000 * (k + 2) ^ 4 * (2 + x) ^ 8 ≤ 170000 * (2 + x) ^ 4 * (2 + x) ^ 8 := by gcongr
      _ = 170000 * (2 + x) ^ 12 := by ring
      _ ≤ s := hC
  have w137697 : 17 * (p : ℝ) * B ^ 4 ≤ 17 * p * l := by
    calc 17 * (p : ℝ) * B ^ 4 = ((p : ℝ) ^ 3) ^ 3 * (170000 * (k + 2) ^ 4 * (2 + x) ^ 8) := by
          rw [hB]; ring
      _ ≤ s ^ 3 * s := by gcongr
      _ = T := by rw [← w122819]; ring
      _ ≤ 17 * p * l := by exact_mod_cast hl
  have w222776 : B ^ 4 ≤ l := le_of_mul_le_mul_left w137697 (by positivity)
  calc B = (B ^ 4) ^ (((4 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hB0 (by norm_num)).symm
    _ ≤ (l : ℝ) ^ (((4 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) w222776 (by positivity)
    _ = (l : ℝ) ^ ((1 : ℝ) / 4) := by norm_num

theorem w393726 {p T : ℕ} (hp : 2 ≤ p) (hT : p ^ 12 ≤ T)
    (hT₀ : 2 ^ 800 ≤ T) :
    (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2) ≤
      ((T / (2 * p) : ℕ) : ℝ) ^ 2 / (64 * Real.log ((T / (2 * p) : ℕ) : ℝ)) /
        (3 * p * (Nat.log 2 p + 2)) := by
  obtain ⟨w404670, hx0, hxp, hk, w800614⟩ := w898785 hp hT hT₀
  obtain ⟨w471743, -⟩ := w825463 hp hT hT₀
  have w203211 := Real.log_two_gt_d9
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have w762939 : T ≤ 4 * p * (T / (2 * p)) := by
    have h := Nat.div_add_mod T (2 * p)
    have h2 := Nat.mod_lt T (show 0 < 2 * p by omega)
    have h3 : 1 ≤ T / (2 * p) := le_trans (by norm_num) w471743
    have h4 : 2 * p ≤ 2 * p * (T / (2 * p)) := Nat.le_mul_of_pos_right _ h3
    linarith
  have w420806 : T / (2 * p) ≤ T := Nat.div_le_self _ _
  set L := T / (2 * p) with w842274
  set x := Real.log T with hx
  set k : ℝ := (Nat.log 2 p : ℝ) with w082246
  have w532320 : 0 ≤ k := Nat.cast_nonneg _
  have w831488 : (1 : ℝ) < L := by
    have : 1 < L := lt_of_lt_of_le (by norm_num) w471743
    exact_mod_cast this
  have w341834 : 0 < Real.log L := Real.log_pos w831488
  have w830610 : Real.log L ≤ x := Real.log_le_log (by linarith) (by exact_mod_cast w420806)
  have hxpos : 0 < x := by linarith
  have w900990 : (T : ℝ) ≤ 4 * p * L := by exact_mod_cast w762939
  have w110546 : 0 < 1000 * (p : ℝ) ^ 3 * x ^ 2 := by positivity
  have w469865 : 0 < 64 * Real.log L * (3 * p * (k + 2)) := by positivity
  rw [div_div, div_le_div_iff₀ w110546 w469865]
  have hkx : 3072 * (k + 2) ≤ 1000 * x := by linarith
  calc (T : ℝ) ^ 2 * (64 * Real.log L * (3 * p * (k + 2)))
      ≤ (4 * p * L) ^ 2 * (64 * x * (3 * p * (k + 2))) := by
        gcongr
    _ = (p : ℝ) ^ 3 * L ^ 2 * x * (3072 * (k + 2)) := by ring
    _ ≤ (p : ℝ) ^ 3 * L ^ 2 * x * (1000 * x) := by gcongr
    _ = (L : ℝ) ^ 2 * (1000 * p ^ 3 * x ^ 2) := by ring

end w862880
