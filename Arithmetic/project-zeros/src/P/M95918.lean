module

public import P.M93831

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.w156733

theorem w017416 {S w856897 T z L : ℝ} (k : ℕ) (hS : 100 ≤ S) (hN1 : 1 ≤ w856897) (w690640 : w856897 ≤ T)
    (hT : Real.log T ≤ z) (hz : z ≤ S) (w262360 : 1 ≤ L) (hL : L ≤ 2 * S ^ 7) :
    2000 * (L * (2 * w856897 * S ^ k + 2)) * Real.log (2 * (L * (2 * w856897 * S ^ k + 2)) / (S ^ 10)⁻¹) ≤
      w856897 * S ^ (2 * k + 30) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have w988464 : (1 : ℝ) ≤ S ^ k := one_le_pow₀ hS1
  have w639091 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
  have hA : L * (2 * w856897 * S ^ k + 2) ≤ 8 * w856897 * S ^ (k + 7) := by
    have h1 : 2 * w856897 * S ^ k + 2 ≤ 4 * w856897 * S ^ k := by nlinarith
    calc L * (2 * w856897 * S ^ k + 2) ≤ (2 * S ^ 7) * (4 * w856897 * S ^ k) := by gcongr
      _ = 8 * w856897 * S ^ (k + 7) := by ring
  have w671926 : 1 ≤ L * (2 * w856897 * S ^ k + 2) := by
    have h2 : (1 : ℝ) ≤ 2 * w856897 * S ^ k + 2 := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ w856897) (by linarith : (0 : ℝ) ≤ S ^ k)]
    exact one_le_mul_of_one_le_of_one_le w262360 h2
  have hx : 2 * (L * (2 * w856897 * S ^ k + 2)) / (S ^ 10)⁻¹ ≤ 16 * w856897 * S ^ (k + 17) := by
    rw [div_inv_eq_mul]
    calc 2 * (L * (2 * w856897 * S ^ k + 2)) * S ^ 10 ≤ 2 * (8 * w856897 * S ^ (k + 7)) * S ^ 10 := by gcongr
      _ = 16 * w856897 * S ^ (k + 17) := by ring
  have hx1 : 1 ≤ 2 * (L * (2 * w856897 * S ^ k + 2)) / (S ^ 10)⁻¹ := by
    rw [div_inv_eq_mul]; nlinarith
  have w823810 : 0 ≤ Real.log (2 * (L * (2 * w856897 * S ^ k + 2)) / (S ^ 10)⁻¹) := Real.log_nonneg hx1
  have w463900 : Real.log (2 * (L * (2 * w856897 * S ^ k + 2)) / (S ^ 10)⁻¹) ≤ Real.log (16 * w856897 * S ^ (k + 17)) :=
    Real.log_le_log (by linarith) hx
  have w203211 : Real.log (16 * w856897 * S ^ (k + 17)) = Real.log 16 + Real.log w856897 + ((k : ℝ) + 17) * Real.log S := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  have w470208 : Real.log 16 ≤ S := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by linarith)
  have w160814 : Real.log w856897 ≤ S := (Real.log_le_log (by linarith) w690640).trans (hT.trans hz)
  have w604852 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w727036 : 0 ≤ Real.log S := Real.log_nonneg hS1
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w922451 : Real.log (2 * (L * (2 * w856897 * S ^ k + 2)) / (S ^ 10)⁻¹) ≤ ((k : ℝ) + 19) * S := by
    have : ((k : ℝ) + 17) * Real.log S ≤ ((k : ℝ) + 17) * S := mul_le_mul_of_nonneg_left w604852 (by linarith)
    linarith
  have hk : ((k : ℝ) + 19) ≤ S ^ (k + 19) := by
    have h2 : ((k + 19 : ℕ) : ℝ) < 2 ^ (k + 19) := by exact_mod_cast Nat.lt_two_pow_self
    calc (k : ℝ) + 19 = ((k + 19 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 2 ^ (k + 19) := h2.le
      _ ≤ S ^ (k + 19) := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have w578794 : (16000 : ℝ) ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    norm_num at this ⊢; linarith
  calc 2000 * (L * (2 * w856897 * S ^ k + 2)) * Real.log (2 * (L * (2 * w856897 * S ^ k + 2)) / (S ^ 10)⁻¹)
      ≤ 2000 * (8 * w856897 * S ^ (k + 7)) * (S ^ (k + 19) * S) := by
        gcongr
        exact w922451.trans (mul_le_mul_of_nonneg_right hk (by linarith))
    _ = 16000 * (w856897 * S ^ (2 * k + 27)) := by ring
    _ ≤ S ^ 3 * (w856897 * S ^ (2 * k + 27)) := by gcongr
    _ = w856897 * S ^ (2 * k + 30) := by ring

theorem w989146 {S M w856897 β : ℝ} (w432763 w719555 : ℕ) (w088852 : 100 ≤ S) (w595136 : 0 ≤ w856897) (hNM : w856897 ≤ M)
    (w195375 : 1 ≤ β) :
    2 * M * β * S ^ w432763 + 2 * w856897 * β * S ^ w719555 + w856897 * S ^ (2 * w719555 + 30) ≤
      2 * M * β * S ^ (w432763 + 2 * w719555 + 33) := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have w462571 : ∀ m, m + 1 ≤ w432763 + 2 * w719555 + 33 → S ^ m * 100 ≤ S ^ (w432763 + 2 * w719555 + 33) := fun m hm =>
    calc S ^ m * 100 ≤ S ^ m * S := mul_le_mul_of_nonneg_left w088852 (pow_nonneg hS0.le m)
      _ = S ^ (m + 1) := (pow_succ S m).symm
      _ ≤ S ^ (w432763 + 2 * w719555 + 33) := pow_le_pow_right₀ hS1 hm
  have w814361 : 0 < β := by linarith
  have w646646 : 0 ≤ M := w595136.trans hNM
  have w749884 : 0 ≤ M * β := mul_nonneg w646646 w814361.le
  have w205049 : 0 ≤ w856897 * β := mul_nonneg w595136 w814361.le
  have hP0 : 0 ≤ S ^ (w432763 + 2 * w719555 + 33) := pow_nonneg hS0.le _
  have p1 := mul_le_mul_of_nonneg_left (w462571 w432763 (by omega)) w749884
  have p2 := mul_le_mul_of_nonneg_left (w462571 w719555 (by omega)) w205049
  have w042049 := mul_le_mul_of_nonneg_left (w462571 (2 * w719555 + 30) (by omega)) w595136
  have w182631 := mul_le_mul_of_nonneg_right hNM (mul_nonneg w814361.le hP0)
  have w830218 : w856897 ≤ M * β := hNM.trans (le_mul_of_one_le_right w646646 w195375)
  have w682313 := mul_le_mul_of_nonneg_right w830218 hP0
  have w734003 := mul_nonneg w749884 hP0
  linarith

theorem w614339 {Λ M β S : ℝ} (w088852 : 100 ≤ S) (hE : 0 ≤ Λ * M * β) :
    Λ * M * β / S ^ 4 + 4 * (Λ * M * β / S ^ 4) + 48 * (Λ * M * β / S ^ 8) + 2 * (Λ * M * β / S ^ 5) ≤
      Λ * M * β / S ^ 3 := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hu : 0 ≤ Λ * M * β / S ^ 3 := div_nonneg hE (pow_nonneg hS0.le 3)
  have w157548 : ∀ k : ℕ, 4 ≤ k → Λ * M * β / S ^ k ≤ Λ * M * β / S ^ 3 / 100 := fun k hk => by
    rw [div_div]
    apply div_le_div_of_nonneg_left hE (by positivity)
    calc S ^ 3 * 100 ≤ S ^ 3 * S := mul_le_mul_of_nonneg_left w088852 (pow_nonneg hS0.le 3)
      _ = S ^ 4 := by ring
      _ ≤ S ^ k := pow_le_pow_right₀ hS1 hk
  linarith [w157548 4 le_rfl, w157548 5 (by norm_num), w157548 8 (by norm_num)]

end w920300.w156733

end
