module

public import P.M47972
public import P.M30107

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w661659.w568287

open w883580

theorem w084055 {T t τ : ℝ} (hT : 100 ≤ T) {b c : ℕ} (hbc : 4 * b + 3 ≤ c) (w846707 : 0 ≤ t) (ht : t ≤ (T ^ c)⁻¹)
    (w551961 : 0 ≤ τ) (hτ : τ ≤ (T ^ c)⁻¹) : w176568 (2 * t + 2 * τ) (4 * T) ≤ (T ^ b)⁻¹ := by
  have w404670 : 0 < T := by linarith
  set i : ℝ := T⁻¹ with hi
  have w802658 : 0 < i := inv_pos.2 w404670
  have hi1 : i ≤ 1 / 100 := by rw [hi, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  have hTi : T * i = 1 := mul_inv_cancel₀ w404670.ne'
  set p : ℝ := 2 * t + 2 * τ with hp
  have hp0 : 0 ≤ p := by positivity
  have hic : (T ^ c)⁻¹ = i ^ c := by rw [hi, inv_pow]
  have hcc : i ^ c ≤ i ^ (4 * b + 3) := pow_le_pow_of_le_one w802658.le (by linarith) hbc
  have w431311 : p ≤ 4 * i ^ (4 * b + 3) := by rw [hp]; rw [hic] at ht hτ; linarith
  have hp' : p ≤ i ^ (4 * b + 2) := by
    have e : 4 * i ^ (4 * b + 3) = (4 * i) * i ^ (4 * b + 2) := by ring
    have h4 : 4 * i ≤ 1 := by linarith
    have hpos : 0 ≤ i ^ (4 * b + 2) := by positivity
    nlinarith
  have w843367 : p ≤ 1 / 2 := hp'.trans (by
    have : i ^ (4 * b + 2) ≤ i := pow_le_of_le_one w802658.le (by linarith) (by omega)
    linarith)
  have hb := w920300.v476208.w771270.w793101 hp0 w843367
  have hs : Real.sqrt p ≤ i ^ (2 * b + 1) := by
    calc Real.sqrt p ≤ Real.sqrt ((i ^ (2 * b + 1)) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hp'.trans (le_of_eq (by ring_nf)))
      _ = i ^ (2 * b + 1) := Real.sqrt_sq (by positivity)
  have hsum : Real.binEntropy p + p * (4 * T) ≤ (i ^ b) ^ 2 := by
    have h1 : p * (4 * T) ≤ i ^ (4 * b + 2) * (4 * T) := mul_le_mul_of_nonneg_right hp' (by positivity)
    have h2 : i ^ (4 * b + 2) * (4 * T) = 4 * i ^ (4 * b + 1) := by
      calc i ^ (4 * b + 2) * (4 * T) = 4 * i ^ (4 * b + 1) * (T * i) := by ring
        _ = 4 * i ^ (4 * b + 1) := by rw [hTi, mul_one]
    have h3 : i ^ (4 * b + 1) ≤ i ^ (2 * b + 1) := pow_le_pow_of_le_one w802658.le (by linarith) (by omega)
    have h4 : i ^ (2 * b + 1) = i ^ (2 * b) * i := by ring
    have w911673 : (i ^ b) ^ 2 = i ^ (2 * b) := by ring
    have h7 : 0 ≤ i ^ (2 * b) := by positivity
    rw [w911673]
    nlinarith
  unfold w176568
  calc Real.sqrt (Real.binEntropy p + p * (4 * T)) ≤ Real.sqrt ((i ^ b) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = i ^ b := Real.sqrt_sq (by positivity)
    _ = (T ^ b)⁻¹ := by rw [hi, inv_pow]

theorem w595755 {T M f : ℝ} (hT : 100 ≤ T) (w646646 : 0 ≤ M) (hM : M ≤ T) (c₁ : ℕ) (w029106 : 0 ≤ f)
    (hf : f ≤ (T ^ (c₁ + 2))⁻¹) :
    Real.sqrt M * (50 * ((4 * T) ^ (c₁ + 2 + 1))⁻¹) + M * (20 * ((4 * T) ^ (c₁ + 2 + 1))⁻¹ + 20 * f) ≤
      (T ^ c₁)⁻¹ := by
  have w404670 : 0 < T := by linarith
  set i : ℝ := T⁻¹ with hi
  have w802658 : 0 < i := inv_pos.2 w404670
  have hi1 : i ≤ 1 / 100 := by rw [hi, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  have hTi : T * i = 1 := mul_inv_cancel₀ w404670.ne'
  set x : ℝ := i ^ c₁ with hx
  have hx0 : 0 ≤ x := by positivity
  have he : ((4 * T) ^ (c₁ + 2 + 1))⁻¹ ≤ x * i ^ 3 := by
    have h1 : ((4 * T) ^ (c₁ + 2 + 1))⁻¹ ≤ (T ^ (c₁ + 2 + 1))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ w404670.le (by linarith) _)
    have h2 : (T ^ (c₁ + 2 + 1))⁻¹ = x * i ^ 3 := by rw [hx, ← pow_add, hi, inv_pow]
    linarith
  have hf' : f ≤ x * i ^ 2 := by
    have e : (T ^ (c₁ + 2))⁻¹ = x * i ^ 2 := by rw [hx, ← pow_add, hi, inv_pow]
    linarith
  have he0 : 0 ≤ ((4 * T) ^ (c₁ + 2 + 1))⁻¹ := by positivity
  have w630804 : Real.sqrt M ≤ T := by
    calc Real.sqrt M ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq w404670.le
  have hs0 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
  have w456038 : Real.sqrt M * (50 * ((4 * T) ^ (c₁ + 2 + 1))⁻¹) ≤ T * (50 * (x * i ^ 3)) :=
    mul_le_mul w630804 (by linarith) (by positivity) w404670.le
  have w475049 : M * (20 * ((4 * T) ^ (c₁ + 2 + 1))⁻¹ + 20 * f) ≤ T * (20 * (x * i ^ 3) + 20 * (x * i ^ 2)) :=
    mul_le_mul hM (by linarith) (by positivity) w404670.le
  have w303567 : T * (50 * (x * i ^ 3)) + T * (20 * (x * i ^ 3) + 20 * (x * i ^ 2)) =
      x * (70 * i ^ 2 + 20 * i) * (T * i) := by ring
  have w824431 : 70 * i ^ 2 + 20 * i ≤ 1 := by nlinarith
  have w353047 : (T ^ c₁)⁻¹ = x := by rw [hx, hi, inv_pow]
  rw [w353047]
  nlinarith [mul_le_mul_of_nonneg_left w824431 hx0]

end w920300.Filter.w661659.w568287
