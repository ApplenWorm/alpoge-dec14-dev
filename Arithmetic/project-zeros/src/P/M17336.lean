module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open scoped BigOperators

noncomputable section

namespace w920300.v307400.w350218

theorem w269960 {T G N : ℝ} (a : ℕ) (hT : 100 ≤ T) (hG : T ^ (a + 8) ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 2 * T) :
    2 * (N * (G + 2)) ≤ G ^ 2 ∧
    N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹) ≤ G ^ 4 ∧
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) *
      Real.log (2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹)) / ((T ^ (a + 3))⁻¹) ^ 3 ≤ G ^ 20 ∧
    20 * N * (T ^ (a + 3))⁻¹ ≤ (T ^ a)⁻¹ / 2 := by
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have w595136 : 0 ≤ N := by linarith
  have w414016 : 100 * T ≤ T ^ 2 := by
    calc 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT w404670.le
      _ = T ^ 2 := by ring
  have w944431 : 10 ^ 4 ≤ T ^ 2 := by linarith
  have w942014 : 100 * T ^ 2 ≤ T ^ 3 := by
    calc 100 * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right hT (pow_nonneg w404670.le 2)
      _ = T ^ 3 := by ring
  have w828013 : 10 ^ 4 * T ≤ T ^ 3 := by linarith
  have w798747 : 10 ^ 4 * T ^ 3 ≤ T ^ 5 := by
    calc 10 ^ 4 * T ^ 3 ≤ T ^ 2 * T ^ 3 := mul_le_mul_of_nonneg_right w944431 (pow_nonneg w404670.le 3)
      _ = T ^ 5 := by ring
  have w558926 : 10 ^ 6 * T ^ 2 ≤ T ^ 5 := by linarith
  have w038255 : 1 ≤ T ^ (a + 3) := one_le_pow₀ w857782
  have w846707 : 0 < T ^ (a + 3) := by linarith
  have w112793 : T ^ (a + 3) * T ^ 5 ≤ G := by
    calc T ^ (a + 3) * T ^ 5 = T ^ (a + 8) := by ring
      _ ≤ G := hG
  have w602125 : 1 ≤ T ^ 5 := one_le_pow₀ w857782
  have w534712 : T ^ 5 ≤ G := le_trans (le_mul_of_one_le_left (pow_nonneg w404670.le 5) w038255) w112793
  have w332712 : T ^ (a + 3) ≤ G := le_trans (le_mul_of_one_le_right w846707.le w602125) w112793
  have w758675 : 8 * T ≤ T ^ 5 := by linarith
  have w187986 : 8 * T * T ^ (a + 3) ≤ G := by
    calc 8 * T * T ^ (a + 3) = T ^ (a + 3) * (8 * T) := by ring
      _ ≤ T ^ (a + 3) * T ^ 5 := mul_le_mul_of_nonneg_left w758675 w846707.le
      _ ≤ G := w112793
  have w736210 : 0 < G := by linarith
  have w415179 : 8 * T ≤ G := by linarith
  have hS : N * (G + 2) ≤ 4 * T * G := by
    calc N * (G + 2) ≤ (2 * T) * (2 * G) := mul_le_mul hN (by linarith) (by linarith) (by linarith)
      _ = 4 * T * G := by ring
  have hS0 : 0 ≤ N * (G + 2) := mul_nonneg w595136 (by linarith)
  have hS1 : 1 ≤ N * (G + 2) := one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have r1 : 2 * (N * (G + 2)) ≤ G ^ 2 := by
    have : 8 * T * G ≤ G * G := mul_le_mul_of_nonneg_right w415179 w736210.le
    nlinarith
  set X : ℝ := 2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹ with w836095
  have hXe : X = 2 * (N * (G + 2)) * T ^ (a + 3) := by rw [w836095, div_inv_eq_mul]
  have hX1 : 1 ≤ X := by
    rw [hXe]
    exact one_le_mul_of_one_le_of_one_le (by linarith) w038255
  have w162600 : X ≤ G ^ 2 := by
    rw [hXe]
    calc 2 * (N * (G + 2)) * T ^ (a + 3) ≤ 2 * (4 * T * G) * T ^ (a + 3) :=
          mul_le_mul_of_nonneg_right (by linarith) w846707.le
      _ = G * (8 * T * T ^ (a + 3)) := by ring
      _ ≤ G * G := mul_le_mul_of_nonneg_left w187986 w736210.le
      _ = G ^ 2 := by ring
  have hL : Real.log X ≤ G ^ 2 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w262360 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have w691485 : 0 ≤ 2 * T * (4 * T * G) := by
    have := mul_pos (mul_pos w404670 w404670) w736210
    nlinarith
  have w790653 : N * (N * (G + 2)) ≤ 2 * T * (4 * T * G) := mul_le_mul hN hS hS0 (by linarith)
  have hB : 2000 * N * (N * (G + 2)) * Real.log X ≤ G ^ 4 / 2 := by
    have w450000 := mul_le_mul w790653 hL w262360 w691485
    have w456038 : 2000 * N * (N * (G + 2)) * Real.log X = 2000 * (N * (N * (G + 2)) * Real.log X) := by ring
    have w475049 : 32000 * T ^ 2 ≤ G := by linarith
    have w303567 : 2000 * ((2 * T * (4 * T * G)) * G ^ 2) = (32000 * T ^ 2) * G ^ 3 / 2 := by ring
    have w824431 : (32000 * T ^ 2) * G ^ 3 ≤ G * G ^ 3 := mul_le_mul_of_nonneg_right w475049 (pow_nonneg w736210.le 3)
    have w353047 : G * G ^ 3 = G ^ 4 := by ring
    linarith
  have hA : N * G ≤ G ^ 4 / 2 := by
    have w456038 : N * G ≤ G * G := mul_le_mul_of_nonneg_right (by linarith) w736210.le
    have w475049 : 2 ≤ G * G := by nlinarith
    have w303567 : G * G * 2 ≤ G * G * (G * G) := mul_le_mul_of_nonneg_left w475049 (by positivity)
    nlinarith
  have r2 : N * G + 2000 * N * (N * (G + 2)) * Real.log X ≤ G ^ 4 := by linarith
  refine ⟨r1, r2, ?_, ?_⟩
  · have hD0 : 0 ≤ N * G + 2000 * N * (N * (G + 2)) * Real.log X :=
      add_nonneg (mul_nonneg w595136 w736210.le) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) w595136) hS0) w262360)
    have a1 : 8 * (N * (G + 2)) ≤ 8 * G ^ 2 := by
      have : 4 * T * G ≤ G * G := mul_le_mul_of_nonneg_right (by linarith) w736210.le
      nlinarith
    have a2 : N ^ 3 ≤ G := by
      have h1 : N ^ 3 ≤ (2 * T) ^ 3 := pow_le_pow_left₀ w595136 hN 3
      have h2 : (2 * T) ^ 3 = 8 * T ^ 3 := by ring
      linarith
    have w560602 : (T ^ (a + 3)) ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ w846707.le w332712 3
    have w833019 : 8 ≤ G ^ 10 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ G) 10)
    have p1 : 0 ≤ 8 * (N * (G + 2)) := mul_nonneg (by norm_num) hS0
    have p2 : 0 ≤ N ^ 3 := pow_nonneg w595136 3
    have w042049 : 0 ≤ 8 * G ^ 2 * G := mul_nonneg (by positivity) w736210.le
    have w182631 : 0 ≤ 8 * G ^ 2 * G * G ^ 4 := mul_nonneg w042049 (by positivity)
    calc 8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log X) / ((T ^ (a + 3))⁻¹) ^ 3
        = 8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log X) * (T ^ (a + 3)) ^ 3 := by
          rw [inv_pow, div_inv_eq_mul]
      _ ≤ 8 * G ^ 2 * G * G ^ 4 * G ^ 3 :=
          mul_le_mul (mul_le_mul (mul_le_mul a1 a2 p2 (by positivity)) r2 hD0 w042049) w560602
            (pow_nonneg w846707.le 3) w182631
      _ = 8 * G ^ 10 := by ring
      _ ≤ G ^ 10 * G ^ 10 := mul_le_mul_of_nonneg_right w833019 (by positivity)
      _ = G ^ 20 := by ring
  · have hs0 : 0 < (T ^ a)⁻¹ := inv_pos.2 (pow_pos w404670 a)
    have h3 : 20 * N * (T ^ 3)⁻¹ ≤ 1 / 2 := by
      rw [mul_inv_le_iff₀ (pow_pos w404670 3)]
      linarith
    rw [pow_add, mul_inv]
    calc 20 * N * ((T ^ a)⁻¹ * (T ^ 3)⁻¹) = (T ^ a)⁻¹ * (20 * N * (T ^ 3)⁻¹) := by ring
      _ ≤ (T ^ a)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left h3 hs0.le
      _ = (T ^ a)⁻¹ / 2 := by ring

theorem w188019 {T : ℝ} (a : ℕ) (hT : 100 ≤ T) :
    (T ^ a)⁻¹ / 2 + (T ^ (a + 3))⁻¹ + T * (3 * (T ^ (a + 2))⁻¹) ≤ (T ^ a)⁻¹ := by
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have w172530 : T ≠ 0 := w404670.ne'
  have hs0 : 0 < (T ^ a)⁻¹ := inv_pos.2 (pow_pos w404670 a)
  have h3 : (T ^ (a + 3))⁻¹ = (T ^ a)⁻¹ * (T ^ 3)⁻¹ := by rw [pow_add, mul_inv]
  have h2 : T * (3 * (T ^ (a + 2))⁻¹) = 3 * (T ^ a)⁻¹ * T⁻¹ := by
    rw [pow_add, mul_inv, sq, mul_inv,
      show T * (3 * ((T ^ a)⁻¹ * (T⁻¹ * T⁻¹))) = 3 * (T ^ a)⁻¹ * T⁻¹ * (T * T⁻¹) by ring,
      mul_inv_cancel₀ w172530, mul_one]
  have w674330 : T⁻¹ ≤ 1 / 100 := by
    rw [inv_le_comm₀ w404670 (by norm_num)]
    norm_num
    linarith
  have w514551 : (T ^ 3)⁻¹ ≤ T⁻¹ := inv_anti₀ w404670 (le_self_pow₀ w857782 (by norm_num))
  rw [h3, h2]
  nlinarith [mul_le_mul_of_nonneg_left w514551 hs0.le, mul_le_mul_of_nonneg_left w674330 hs0.le]

end w920300.v307400.w350218
