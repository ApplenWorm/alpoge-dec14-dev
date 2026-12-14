module
public import P.M96340
public import P.M83798

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

theorem w745493 {c γ d : ℕ} (hd : 1 ≤ d) {κ a : ℝ} (hκ₁ : 1 ≤ κ) (hκ : κ < 6 / 5)
    (ha : 0 ≤ a) {p : ℕ} (hp : w256845 c γ d κ a < p) :
    144 * 480 * d + 1 < p ∧ 1000 ≤ p ∧ ⌈8 / (1 - 5 * κ / 6)⌉₊ ^ 2 ≤ p ∧
      10 ^ 40 * (log p ^ 3 + 1) ≤ (1 - 5 * κ / 6) * (p : ℝ) ^ (1 / 4 : ℝ) := by
  unfold w256845 at hp
  set η : ℝ := 1 - 5 * κ / 6 with w086375
  have w458178 : 0 < η := by rw [w086375]; linarith
  have w387727 : η ≤ 1 / 6 := by rw [w086375]; linarith
  have hinv : 6 ≤ 1 / η := by rw [le_div_iff₀ w458178]; linarith
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hcR : (1 : ℝ) ≤ (c : ℝ) + 1 := by have := (Nat.cast_nonneg c : (0 : ℝ) ≤ c); linarith
  have w967377 : (1 : ℝ) ≤ (γ : ℝ) + 1 := by have := (Nat.cast_nonneg γ : (0 : ℝ) ≤ γ); linarith
  set W : ℝ := (d : ℝ) * ((γ : ℝ) + 1) * (1 + a) / η with w347598
  set Y : ℝ := (1 + a) / η with w474468
  have w978429 : 1 / η ≤ Y := div_le_div_of_nonneg_right (by linarith) w458178.le
  have w722820 : 1 ≤ Y := by linarith
  have w608196 : W = (d : ℝ) * ((γ : ℝ) + 1) * Y := by rw [w347598, w474468]; ring
  have w382075 : (d : ℝ) ≤ (d : ℝ) * ((γ : ℝ) + 1) := le_mul_of_one_le_right (by linarith) w967377
  have w414917 : (1 : ℝ) ≤ (d : ℝ) * ((γ : ℝ) + 1) := hdR.trans w382075
  have w040182 : (d : ℝ) ≤ W := by
    rw [w608196]
    exact w382075.trans (le_mul_of_one_le_right (by linarith) w722820)
  have hWY : Y ≤ W := by
    rw [w608196]
    exact le_mul_of_one_le_left (by linarith) w414917
  have w537358 : (1 : ℝ) ≤ W := hdR.trans w040182
  have w012486 : W ≤ W ^ 2 := le_self_pow₀ w537358 (by norm_num)
  set X : ℝ := 10 ^ 50 * ((c : ℝ) + 1) * W ^ 2 with w591429
  have w660390 : 10 ^ 50 * (d : ℝ) ≤ X := by
    calc 10 ^ 50 * (d : ℝ) = 10 ^ 50 * 1 * (d : ℝ) := by ring
      _ ≤ X := by rw [w591429]; gcongr; exact w040182.trans w012486
  have w081591 : 10 ^ 50 * (1 / η) ^ 2 ≤ X := by
    calc 10 ^ 50 * (1 / η) ^ 2 = 10 ^ 50 * 1 * (1 / η) ^ 2 := by ring
      _ ≤ X := by rw [w591429]; gcongr; exact w978429.trans hWY
  clear_value X W Y
  have hX1 : 1 ≤ X := by linarith
  have w982313 : X < p := lt_of_le_of_lt (le_self_pow₀ hX1 (by omega : 8 * (γ + 1) ≠ 0)) hp
  have hp1 : (1 : ℝ) ≤ p := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : ((144 * 480 * d + 1 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h
  · have h : ((1000 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h.le
  · have hM : (⌈8 / η⌉₊ : ℝ) < 8 / η + 1 := Nat.ceil_lt_add_one (by positivity)
    have w002413 : 8 / η + 1 ≤ 9 * (1 / η) := by
      have : 8 / η = 8 * (1 / η) := by ring
      rw [this]; linarith
    have hM2 : ((⌈8 / η⌉₊ ^ 2 : ℕ) : ℝ) < p := by
      push_cast
      calc (⌈8 / η⌉₊ : ℝ) ^ 2 ≤ (9 * (1 / η)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hM.le.trans w002413) 2
        _ = 81 * (1 / η) ^ 2 := by ring
        _ ≤ 10 ^ 50 * (1 / η) ^ 2 := by gcongr; norm_num
        _ ≤ X := w081591
        _ < p := w982313
    exact_mod_cast hM2.le
  · set q : ℝ := (p : ℝ) ^ (1 / 8 : ℝ) with w603913
    have w376869 : X ^ (8 : ℝ) ≤ p := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, rpow_natCast]
      exact le_trans (pow_le_pow_right₀ hX1 (by omega : 8 ≤ 8 * (γ + 1))) hp.le
    have hq : X ≤ q := by
      calc X = (X ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
            rw [← rpow_mul (by linarith)]; norm_num
        _ ≤ q := rpow_le_rpow (by positivity) w376869 (by norm_num)
    have w094685 : 1 ≤ q := hX1.trans hq
    have w423175 : (p : ℝ) ^ (1 / 4 : ℝ) = q ^ 2 := by
      rw [w603913, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
    have w570746 : ((p : ℝ) ^ (1 / 24 : ℝ)) ^ 3 = q := by
      rw [w603913, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
    have w463900 : log p ≤ (p : ℝ) ^ (1 / 24 : ℝ) / (1 / 24) :=
      log_le_rpow_div (by positivity) (by norm_num)
    have w317100 : log p ^ 3 ≤ 24 ^ 3 * q := by
      calc log p ^ 3 ≤ ((p : ℝ) ^ (1 / 24 : ℝ) / (1 / 24)) ^ 3 :=
            pow_le_pow_left₀ (log_nonneg hp1) w463900 3
        _ = 24 ^ 3 * q := by rw [div_pow, w570746]; ring
    have w546151 : 10 ^ 50 ≤ η * q := by
      calc (10 : ℝ) ^ 50 ≤ 10 ^ 50 * (1 / η) := by linarith
        _ = η * (10 ^ 50 * (1 / η) ^ 2) := by field_simp
        _ ≤ η * X := mul_le_mul_of_nonneg_left w081591 w458178.le
        _ ≤ η * q := mul_le_mul_of_nonneg_left hq w458178.le
    rw [w423175]
    calc 10 ^ 40 * (log p ^ 3 + 1) ≤ 10 ^ 40 * (24 ^ 3 * q + q) := by linarith
      _ ≤ 10 ^ 50 * q := by linarith
      _ ≤ η * q * q := mul_le_mul_of_nonneg_right w546151 (by linarith)
      _ = η * q ^ 2 := by ring

end w387988
