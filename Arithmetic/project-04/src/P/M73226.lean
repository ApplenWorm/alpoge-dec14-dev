module
public import P.M01398

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

theorem w752576 {d : ℕ} (hd : 1 ≤ d) {D c η h L : ℝ} (hD : 1 ≤ D) (hc : 0 ≤ c) (hη : 0 < η)
    (hη₁ : η ≤ 1) (hh : 0 ≤ h) (hL : 1 ≤ L) (hH : h + 1 ≤ 200 * (1 + c) * L / η) :
    10 ^ 40 * d * w484341 d D h * (h + L ^ 3) ≤
      (10 ^ 50 * d ^ 6 * 2 ^ d * D * ((1 + c) / η) ^ 2) ^ (65 * d) * L ^ (8 * d + 3) := by
  have w722820 : 1 ≤ (1 + c) / η := by rw [le_div_iff₀ hη]; linarith
  have w837062 : h + 1 ≤ 200 * ((1 + c) / η) * L := by
    calc h + 1 ≤ 200 * (1 + c) * L / η := hH
      _ = 200 * ((1 + c) / η) * L := by ring
  have hs : (144 : ℝ) ^ (2 * d) ≤ ((2 : ℝ) ^ d) ^ 15 := by
    calc (144 : ℝ) ^ (2 * d) = (144 ^ 2) ^ d := pow_mul _ _ _
      _ ≤ (2 ^ 15) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
      _ = ((2 : ℝ) ^ d) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hs0 : (0 : ℝ) ≤ 144 ^ (2 * d) := by positivity
  unfold w484341
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  generalize (144 : ℝ) ^ (2 * d) = s at hs hs0 ⊢
  generalize (1 + c) / η = Y at w722820 w837062 ⊢
  generalize (2 : ℝ) ^ d = t at ht hs ⊢
  generalize (d : ℝ) = e at hd' ⊢
  have hK1 : (4 * 10 ^ 16 : ℝ) ≤ 10 ^ 50 := by norm_num
  have hK0 : (1 : ℝ) ≤ 10 ^ 50 := by norm_num
  have w934292 : (201 * 10 ^ 40 : ℝ) ≤ 10 ^ 50 := by norm_num
  generalize (10 : ℝ) ^ 50 = K at hK1 hK0 w934292 ⊢
  have w597482 : 0 ≤ Y := by linarith
  have hD0 : 0 ≤ D := by linarith
  have w846707 : 0 ≤ t := by linarith
  have he0 : 0 ≤ e := by linarith
  have w262360 : 0 ≤ L := by linarith
  have hK : 0 ≤ K := by linarith
  have hA : 10 ^ 12 * e ^ 7 * t * s * D ^ 8 * (h + 1) ^ 2 ≤
      (K * e ^ 6 * t * D * Y ^ 2) ^ 16 * L ^ 2 := by
    have h1 : (h + 1) ^ 2 ≤ (200 * Y * L) ^ 2 := pow_le_pow_left₀ (by linarith) w837062 2
    have hst : t * s ≤ t ^ 16 := by
      calc t * s ≤ t * t ^ 15 := mul_le_mul_of_nonneg_left hs w846707
        _ = t ^ 16 := by ring
    have w430520 : K ≤ K ^ 16 := le_self_pow₀ hK0 (by norm_num)
    have he : e ^ 7 ≤ (e ^ 6) ^ 16 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hd' (by norm_num)
    have w065424 : D ^ 8 ≤ D ^ 16 := pow_le_pow_right₀ hD (by norm_num)
    have w294601 : Y ^ 2 ≤ (Y ^ 2) ^ 16 := le_self_pow₀ (one_le_pow₀ w722820) (by norm_num)
    calc 10 ^ 12 * e ^ 7 * t * s * D ^ 8 * (h + 1) ^ 2
        ≤ 10 ^ 12 * e ^ 7 * t * s * D ^ 8 * (200 * Y * L) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (4 * 10 ^ 16) * e ^ 7 * (t * s) * D ^ 8 * Y ^ 2 * L ^ 2 := by ring
      _ ≤ K ^ 16 * (e ^ 6) ^ 16 * t ^ 16 * D ^ 16 * (Y ^ 2) ^ 16 * L ^ 2 := by
          gcongr
          exact hK1.trans w430520
      _ = (K * e ^ 6 * t * D * Y ^ 2) ^ 16 * L ^ 2 := by ring
  have hS : h + L ^ 3 ≤ 201 * Y * L ^ 3 := by
    have w643367 : L ≤ L ^ 3 := le_self_pow₀ hL (by norm_num)
    have h1 : 200 * Y * L ≤ 200 * Y * L ^ 3 := mul_le_mul_of_nonneg_left w643367 (by positivity)
    have h2 : L ^ 3 ≤ Y * L ^ 3 := le_mul_of_one_le_left (by positivity) w722820
    linarith
  have hX : 10 ^ 40 * e * (201 * Y) ≤ K * e ^ 6 * t * D * Y ^ 2 := by
    have h1 : e ≤ e ^ 6 := le_self_pow₀ hd' (by norm_num)
    have h2 : Y ≤ Y ^ 2 := le_self_pow₀ w722820 (by norm_num)
    have h3 : 1 ≤ t * D := one_le_mul_of_one_le_of_one_le ht hD
    calc 10 ^ 40 * e * (201 * Y) = (201 * 10 ^ 40) * (e * Y) := by ring
      _ ≤ K * (e * Y) := mul_le_mul_of_nonneg_right w934292 (by positivity)
      _ ≤ K * (e ^ 6 * Y ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 w597482 (by positivity)) hK
      _ ≤ K * (e ^ 6 * Y ^ 2) * (t * D) := le_mul_of_one_le_right (by positivity) h3
      _ = K * e ^ 6 * t * D * Y ^ 2 := by ring
  have hX1 : 1 ≤ K * e ^ 6 * t * D * Y ^ 2 := by
    have : (1 : ℝ) ≤ 10 ^ 40 * e * (201 * Y) := by
      have : 1 ≤ e * Y := one_le_mul_of_one_le_of_one_le hd' w722820
      nlinarith
    linarith
  have w671926 : 0 ≤ 10 ^ 12 * e ^ 7 * t * s * D ^ 8 * (h + 1) ^ 2 := by positivity
  generalize K * e ^ 6 * t * D * Y ^ 2 = X at hA hX hX1 ⊢
  generalize 10 ^ 12 * e ^ 7 * t * s * D ^ 8 * (h + 1) ^ 2 = A at hA w671926 ⊢
  have hP : A ^ (4 * d) ≤ X ^ (64 * d) * L ^ (8 * d) := by
    calc A ^ (4 * d) ≤ (X ^ 16 * L ^ 2) ^ (4 * d) := pow_le_pow_left₀ w671926 hA _
      _ = X ^ (64 * d) * L ^ (8 * d) := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
  have w966046 : 0 ≤ X := by linarith
  calc 10 ^ 40 * e * A ^ (4 * d) * (h + L ^ 3)
      ≤ 10 ^ 40 * e * (X ^ (64 * d) * L ^ (8 * d)) * (201 * Y * L ^ 3) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hP (by positivity)) hS
          (by positivity) (by positivity)
    _ = (10 ^ 40 * e * (201 * Y)) * X ^ (64 * d) * L ^ (8 * d + 3) := by ring
    _ ≤ X * X ^ (64 * d) * L ^ (8 * d + 3) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX (by positivity))
          (by positivity)
    _ = X ^ (64 * d + 1) * L ^ (8 * d + 3) := by ring
    _ ≤ X ^ (65 * d) * L ^ (8 * d + 3) := by
        apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 (by omega)) (by positivity)

end w387988
