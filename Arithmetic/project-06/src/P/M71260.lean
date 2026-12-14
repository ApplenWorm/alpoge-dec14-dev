module
public import P.M96340
public import P.M83798

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

theorem w887408 {c γ d : ℕ} (hd : 1 ≤ d) {κ a t : ℝ} (hκ₁ : 1 ≤ κ)
    (hκ : κ < 6 / 5) (ha : 0 ≤ a) (ht : 0 ≤ t) {p : ℕ} (hp : w256845 c γ d κ a < p)
    (hH : t + 1 ≤ 200 * (1 + a) * log p / (1 - 5 * κ / 6)) : (c : ℝ) * (d + t) ^ γ < p := by
  unfold w256845 at hp
  have w458178 : 0 < 1 - 5 * κ / 6 := by linarith
  set η : ℝ := 1 - 5 * κ / 6 with hη
  set Y : ℝ := (1 + a) / η with hY
  have w722820 : 1 ≤ Y := by
    rw [hY, le_div_iff₀ w458178]
    linarith
  have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have w528902 : (0 : ℝ) ≤ γ := Nat.cast_nonneg γ
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  set B : ℝ := d * (γ + 1) * (1 + a) / η with hB
  have w166854 : B = d * (γ + 1) * Y := by rw [hB, hY]; ring
  have hB1 : 1 ≤ B := by
    rw [w166854]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le w110546 (by linarith)) w722820
  set Z : ℝ := 10 ^ 50 * (c + 1) * B ^ 2 with w512847
  have hp' : Z ^ (8 * (γ + 1)) < p := hp
  clear_value η Y B Z
  have w808111 : B ≤ (c + 1) * B ^ 2 := by
    nlinarith [mul_nonneg hc0 (sq_nonneg B), mul_nonneg (by linarith : (0 : ℝ) ≤ B)
      (by linarith : (0 : ℝ) ≤ B - 1)]
  have w892869 : 10 ^ 50 * B ≤ Z := by
    rw [w512847, mul_assoc]
    exact mul_le_mul_of_nonneg_left w808111 (by norm_num)
  have w081952 : 1 ≤ Z := by nlinarith
  have w230147 : (c : ℝ) ≤ Z := by
    have h1 : 1 ≤ 10 ^ 50 * B ^ 2 := by nlinarith
    calc (c : ℝ) ≤ (c + 1) * 1 := by linarith
      _ ≤ (c + 1) * (10 ^ 50 * B ^ 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = Z := by rw [w512847]; ring
  have w253622 : Z ≤ Z ^ (8 * (γ + 1)) := le_self_pow₀ w081952 (by omega)
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hL : 1 ≤ log p := by
    rw [Real.le_log_iff_exp_le hp0]
    have h3 : (3 : ℝ) ≤ 10 ^ 50 * B := by nlinarith
    linarith [Real.exp_one_lt_d9]
  set q : ℝ := (p : ℝ) ^ (1 / 8 : ℝ) with hq
  have w094685 : 1 ≤ q := Real.one_le_rpow hp1 (by norm_num)
  have w190203 : 0 < q := by linarith
  have w720522 : q ^ 8 = p := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    norm_num
  clear_value q
  have w921384 : Z ^ (γ + 1) < q := by
    refine lt_of_pow_lt_pow_left₀ 8 w190203.le ?_
    rw [w720522, ← pow_mul, mul_comm]
    exact hp'
  have w463900 := w185951 hp1 γ
  rw [← hq] at w463900
  set L : ℝ := log p with w842274
  clear_value L
  have ht' : t ≤ 200 * Y * L := by
    have h : 200 * (1 + a) * L / η = 200 * Y * L := by rw [hY]; ring
    linarith
  have w780414 : 1 ≤ Y * L := one_le_mul_of_one_le_of_one_le w722820 hL
  have hdt : (d : ℝ) + t ≤ 201 * d * Y * L := by
    have h1 : (d : ℝ) ≤ d * (Y * L) := le_mul_of_one_le_right (by linarith) w780414
    have h2 : Y * L ≤ d * (Y * L) := le_mul_of_one_le_left (by linarith) w110546
    nlinarith
  have w646646 : 0 ≤ 201 * d * Y := by positivity
  have w462571 : ((d : ℝ) + t) ^ γ ≤ (201 * d * Y) ^ γ * L ^ γ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hdt γ
  have w476979 : 201 * d * Y * (8 * γ) ≤ Z := by
    have h : 201 * d * Y * (8 * γ) ≤ 1608 * B := by
      rw [w166854]
      have w879496 : 0 ≤ (d : ℝ) * Y := by positivity
      nlinarith
    have h' : 1608 * B ≤ 10 ^ 50 * B := by nlinarith
    linarith
  have w480041 : (201 * d * Y) ^ γ * (8 * γ) ^ γ ≤ Z ^ γ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) w476979 γ
  have hdt' : ((d : ℝ) + t) ^ γ ≤ Z ^ γ * q := by
    calc ((d : ℝ) + t) ^ γ ≤ (201 * d * Y) ^ γ * L ^ γ := w462571
      _ ≤ (201 * d * Y) ^ γ * ((8 * γ) ^ γ * q) :=
          mul_le_mul_of_nonneg_left w463900 (pow_nonneg w646646 _)
      _ = (201 * d * Y) ^ γ * (8 * γ) ^ γ * q := by ring
      _ ≤ Z ^ γ * q := mul_le_mul_of_nonneg_right w480041 w190203.le
  have w985840 : q * q ≤ (p : ℝ) := by
    rw [← w720522, ← pow_two]
    exact pow_le_pow_right₀ w094685 (by norm_num)
  calc (c : ℝ) * (d + t) ^ γ ≤ c * (Z ^ γ * q) := mul_le_mul_of_nonneg_left hdt' hc0
    _ ≤ Z * (Z ^ γ * q) := mul_le_mul_of_nonneg_right w230147 (by positivity)
    _ = Z ^ (γ + 1) * q := by ring
    _ < q * q := mul_lt_mul_of_pos_right w921384 w190203
    _ ≤ p := w985840

end w387988
