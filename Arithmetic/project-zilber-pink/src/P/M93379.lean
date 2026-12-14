module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace w883580.Field.v690086.w993584.w553490

set_option maxHeartbeats 800000 in
theorem w436101 {w465045 T β w056814 k ε t lo w257478 ny w824006 w162549 Or : ℝ} (hT : 100 ≤ w465045) (w706548 : T = w465045 ^ 30)
    (hβ : 0 < β) (w106705 : β ≤ w056814) (hk : 0 ≤ k)
    (hOr : Or = k * w056814 * (β * T ^ 2) * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ)))
    (hε : β / (2 * w465045) ≤ ε) (w343387 : ε ≤ β) (w846707 : 0 ≤ t) (ht : t ≤ β * w465045 ^ 3) (w971163 : 0 ≤ lo)
    (hlo : lo ≤ β * w465045 ^ 3) (w443611 : 0 ≤ w257478) (w585771 : w257478 ≤ w465045 ^ (-145 : ℤ)) (hy0 : 0 ≤ ny)
    (hy : ny ^ 2 ≤ w465045 ^ 6) (hF0 : 0 ≤ w824006) (hF : w824006 ^ 2 ≤ w465045) (w038838 : 0 ≤ w162549) (hω : w162549 ^ 2 ≤ w465045 ^ 6 + 1) :
    t * w257478 + 20 * β * T ^ (-20 : ℤ) + 4 * T ^ (-9 : ℤ) * (t * w824006 + ε * ny) +
      w162549 * √(ε ^ 2 * ((ny + 1) * T ^ (-8 : ℤ)) + 2 * ε * (20 * β * T ^ (-20 : ℤ) + Or / (k * w056814) + lo * w257478 +
        β * (ny + 1) * T ^ (-8 : ℤ) + β * Or / (k * w056814 ^ 2) + t * w824006 * (4 * T ^ (-9 : ℤ) + √(2 * Or / k) / w056814))) ≤
      ε * w465045 ^ (-31 : ℤ) := by
  have hu : 0 < w465045 := by linarith
  have w847779 : 0 < w056814 := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  set v := w465045⁻¹ with w573381
  have w961853 : 0 < v := inv_pos.mpr hu
  have huv : w465045 * v = 1 := mul_inv_cancel₀ hu.ne'
  have hv1 : v ≤ 1 / 100 := by
    rw [w573381, inv_le_comm₀ hu (by norm_num)]
    norm_num
    linarith
  have r : ∀ m n : ℕ, w465045 ^ m * v ^ (m + n) = v ^ n := fun m n => by
    rw [pow_add, ← mul_assoc, ← mul_pow, huv, one_pow, one_mul]
  have w951490 : ∀ m n : ℕ, m ≤ n → v ^ n ≤ v ^ m := fun m n h =>
    pow_le_pow_of_le_one w961853.le (by linarith) h
  have hz : ∀ n : ℕ, w465045 ^ (-(n : ℤ)) = v ^ n := fun n => by
    rw [zpow_neg, zpow_natCast, w573381, inv_pow]
  have w270907 : ∀ n : ℕ, T ^ (-(n : ℤ)) = v ^ (30 * n) := fun n => by
    rw [w706548, zpow_neg, zpow_natCast, ← pow_mul, w573381, inv_pow]
  have w795835 : T ^ (-8 : ℤ) = v ^ 240 := by
    rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, w270907]
  have w102513 : T ^ (-9 : ℤ) = v ^ 270 := by
    rw [show (-9 : ℤ) = -((9 : ℕ) : ℤ) by norm_num, w270907]
  have w787238 : T ^ (-20 : ℤ) = v ^ 600 := by
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, w270907]
  have h31 : w465045 ^ (-31 : ℤ) = v ^ 31 := by
    rw [show (-31 : ℤ) = -((31 : ℕ) : ℤ) by norm_num, hz]
  have w878589 : w257478 ≤ v ^ 145 := by
    rw [show (-145 : ℤ) = -((145 : ℕ) : ℤ) by norm_num, hz] at w585771
    exact w585771
  have w944431 : T ^ 2 = w465045 ^ 60 := by rw [w706548]; ring
  have w941848 : √T = w465045 ^ 15 := by
    rw [w706548, show w465045 ^ 30 = (w465045 ^ 15) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [w944431, w102513, w795835, w941848] at hOr
  rw [w787238, w102513, w795835, h31]
  have w042393 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq ha, Real.sqrt_sq hb] at this
  have h1 : 1 ≤ w465045 ^ 3 := one_le_pow₀ (by linarith)
  have hny : ny ≤ w465045 ^ 3 := w042393 _ _ hy0 (by positivity) (by nlinarith)
  have w484146 : w824006 ≤ w465045 := w042393 _ _ hF0 hu.le (by nlinarith)
  have w646643 : w162549 ≤ 2 * w465045 ^ 3 := w042393 _ _ w038838 (by positivity) (by nlinarith)
  have w114571 : ny + 1 ≤ 2 * w465045 ^ 3 := by linarith
  have w814241 : β ≤ 2 * ε * w465045 := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * w465045)).mp hε
    linarith
  have ht' : t ≤ 2 * ε * w465045 ^ 4 := by
    calc t ≤ β * w465045 ^ 3 := ht
      _ ≤ (2 * ε * w465045) * w465045 ^ 3 := by gcongr
      _ = 2 * ε * w465045 ^ 4 := by ring
  have hW : w465045 ^ 60 * (6 * (4 * v ^ 270) * w465045 ^ 15 + v ^ 240) = 24 * v ^ 195 + v ^ 180 := by
    have a : w465045 ^ 75 * v ^ 270 = v ^ 195 := r 75 195
    have b : w465045 ^ 60 * v ^ 240 = v ^ 180 := r 60 180
    linear_combination 24 * a + b
  have w559574 : Or = k * w056814 * β * (24 * v ^ 195 + v ^ 180) := by
    rw [hOr]; linear_combination (k * w056814 * β) * hW
  have w571209 : 24 * v ^ 195 + v ^ 180 ≤ 25 * v ^ 180 := by
    have := w951490 180 195 (by norm_num); linarith
  have w547309 : 0 ≤ 24 * v ^ 195 + v ^ 180 := by positivity
  have e1 : β * (24 * v ^ 195 + v ^ 180) ≤ w056814 * (25 * v ^ 180) := mul_le_mul w106705 w571209 w547309 w847779.le
  have w971503 : Or / (k * w056814) ≤ 25 * β * v ^ 180 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, zero_mul, div_zero]; positivity
    · rw [div_le_iff₀ (mul_pos h w847779), w559574]
      have := mul_le_mul_of_nonneg_left w571209 (mul_nonneg (mul_nonneg h.le w847779.le) hβ.le)
      linarith
  have w643057 : β * Or / (k * w056814 ^ 2) ≤ 25 * β * v ^ 180 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, zero_mul, div_zero]; positivity
    · rw [div_le_iff₀ (mul_pos h (pow_pos w847779 2)), w559574]
      have := mul_le_mul_of_nonneg_left e1 (mul_nonneg (mul_nonneg h.le w847779.le) hβ.le)
      linarith
  have w101995 : √(2 * Or / k) / w056814 ≤ 8 * v ^ 90 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, div_zero, Real.sqrt_zero, zero_div]; positivity
    · rw [div_le_iff₀ w847779]
      have h2 : 2 * Or / k ≤ (8 * v ^ 90 * w056814) ^ 2 := by
        rw [div_le_iff₀ h, w559574]
        have := mul_le_mul_of_nonneg_left e1 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.le) w847779.le)
        have : 0 ≤ k * w056814 ^ 2 * v ^ 180 := by positivity
        linarith
      calc √(2 * Or / k) ≤ √((8 * v ^ 90 * w056814) ^ 2) := Real.sqrt_le_sqrt h2
        _ = 8 * v ^ 90 * w056814 := Real.sqrt_sq (by positivity)
  have w986238 : 20 * β * v ^ 600 ≤ 40 * ε * v ^ 85 := by
    calc 20 * β * v ^ 600 ≤ 20 * (2 * ε * w465045) * v ^ 600 := by gcongr
      _ = 40 * ε * (w465045 ^ 1 * v ^ (1 + 599)) := by ring
      _ = 40 * ε * v ^ 599 := by rw [r]
      _ ≤ 40 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (w951490 85 599 (by norm_num)) (by linarith)
  have w779527 : Or / (k * w056814) ≤ 50 * ε * v ^ 85 := by
    calc Or / (k * w056814) ≤ 25 * β * v ^ 180 := w971503
      _ ≤ 25 * (2 * ε * w465045) * v ^ 180 := by gcongr
      _ = 50 * ε * (w465045 ^ 1 * v ^ (1 + 179)) := by ring
      _ = 50 * ε * v ^ 179 := by rw [r]
      _ ≤ 50 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (w951490 85 179 (by norm_num)) (by linarith)
  have w382967 : lo * w257478 ≤ 2 * ε * v ^ 85 := by
    calc lo * w257478 ≤ (β * w465045 ^ 3) * v ^ 145 := mul_le_mul hlo w878589 w443611 (by positivity)
      _ ≤ ((2 * ε * w465045) * w465045 ^ 3) * v ^ 145 := by gcongr
      _ = 2 * ε * (w465045 ^ 4 * v ^ (4 + 141)) := by ring
      _ = 2 * ε * v ^ 141 := by rw [r]
      _ ≤ 2 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (w951490 85 141 (by norm_num)) (by linarith)
  have w644468 : β * (ny + 1) * v ^ 240 ≤ 4 * ε * v ^ 85 := by
    calc β * (ny + 1) * v ^ 240 ≤ (2 * ε * w465045) * (2 * w465045 ^ 3) * v ^ 240 := by gcongr
      _ = 4 * ε * (w465045 ^ 4 * v ^ (4 + 236)) := by ring
      _ = 4 * ε * v ^ 236 := by rw [r]
      _ ≤ 4 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (w951490 85 236 (by norm_num)) (by linarith)
  have w221971 : β * Or / (k * w056814 ^ 2) ≤ 50 * ε * v ^ 85 := by
    calc β * Or / (k * w056814 ^ 2) ≤ 25 * β * v ^ 180 := w643057
      _ ≤ 25 * (2 * ε * w465045) * v ^ 180 := by gcongr
      _ = 50 * ε * (w465045 ^ 1 * v ^ (1 + 179)) := by ring
      _ = 50 * ε * v ^ 179 := by rw [r]
      _ ≤ 50 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (w951490 85 179 (by norm_num)) (by linarith)
  have g : 4 * v ^ 270 + √(2 * Or / k) / w056814 ≤ 12 * v ^ 90 := by
    have := w951490 90 270 (by norm_num); linarith
  have w160708 : t * w824006 * (4 * v ^ 270 + √(2 * Or / k) / w056814) ≤ 24 * ε * v ^ 85 := by
    calc t * w824006 * (4 * v ^ 270 + √(2 * Or / k) / w056814) ≤ (2 * ε * w465045 ^ 4) * w465045 * (12 * v ^ 90) := by
          gcongr
      _ = 24 * ε * (w465045 ^ 5 * v ^ (5 + 85)) := by ring
      _ = 24 * ε * v ^ 85 := by rw [r]
  have eg : ε ^ 2 * ((ny + 1) * v ^ 240) ≤ 2 * ε ^ 2 * v ^ 85 := by
    calc ε ^ 2 * ((ny + 1) * v ^ 240) ≤ ε ^ 2 * ((2 * w465045 ^ 3) * v ^ 240) := by gcongr
      _ = 2 * ε ^ 2 * (w465045 ^ 3 * v ^ (3 + 237)) := by ring
      _ = 2 * ε ^ 2 * v ^ 237 := by rw [r]
      _ ≤ 2 * ε ^ 2 * v ^ 85 := mul_le_mul_of_nonneg_left (w951490 85 237 (by norm_num)) (by positivity)
  have hI : 20 * β * v ^ 600 + Or / (k * w056814) + lo * w257478 + β * (ny + 1) * v ^ 240 + β * Or / (k * w056814 ^ 2) +
      t * w824006 * (4 * v ^ 270 + √(2 * Or / k) / w056814) ≤ 170 * ε * v ^ 85 := by linarith
  have hI2 := mul_le_mul_of_nonneg_left hI (by linarith : (0 : ℝ) ≤ 2 * ε)
  have w677075 : v ^ 3 ≤ 1 / 1000000 := by
    calc v ^ 3 ≤ (1 / 100) ^ 3 := pow_le_pow_left₀ w961853.le hv1 3
      _ = 1 / 1000000 := by norm_num
  have hX : ε ^ 2 * ((ny + 1) * v ^ 240) + 2 * ε * (20 * β * v ^ 600 + Or / (k * w056814) + lo * w257478 +
      β * (ny + 1) * v ^ 240 + β * Or / (k * w056814 ^ 2) + t * w824006 * (4 * v ^ 270 + √(2 * Or / k) / w056814)) ≤
      (ε * v ^ 41) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : 342 * v ^ 3 ≤ 1) (by positivity : 0 ≤ ε ^ 2 * v ^ 82)
    linarith
  have hs := Real.sqrt_le_sqrt hX
  rw [Real.sqrt_sq (by positivity)] at hs
  have w005260 : w162549 * √(ε ^ 2 * ((ny + 1) * v ^ 240) + 2 * ε * (20 * β * v ^ 600 + Or / (k * w056814) + lo * w257478 +
      β * (ny + 1) * v ^ 240 + β * Or / (k * w056814 ^ 2) + t * w824006 * (4 * v ^ 270 + √(2 * Or / k) / w056814))) ≤
      2 * ε * v ^ 38 := by
    calc _ ≤ (2 * w465045 ^ 3) * (ε * v ^ 41) := mul_le_mul w646643 hs (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * ε * (w465045 ^ 3 * v ^ (3 + 38)) := by ring
      _ = 2 * ε * v ^ 38 := by rw [r]
  have S1 : t * w257478 ≤ 2 * ε * v ^ 85 := by
    calc t * w257478 ≤ (2 * ε * w465045 ^ 4) * v ^ 145 := mul_le_mul ht' w878589 w443611 (by positivity)
      _ = 2 * ε * (w465045 ^ 4 * v ^ (4 + 141)) := by ring
      _ = 2 * ε * v ^ 141 := by rw [r]
      _ ≤ 2 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (w951490 85 141 (by norm_num)) (by linarith)
  have w831177 : 4 * v ^ 270 * (t * w824006 + ε * ny) ≤ 12 * ε * v ^ 85 := by
    have h5 : w465045 ^ 3 ≤ w465045 ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc 4 * v ^ 270 * (t * w824006 + ε * ny) ≤ 4 * v ^ 270 * ((2 * ε * w465045 ^ 4) * w465045 + ε * w465045 ^ 5) := by
          gcongr
          exact hny.trans h5
      _ = 12 * ε * (w465045 ^ 5 * v ^ (5 + 265)) := by ring
      _ = 12 * ε * v ^ 265 := by rw [r]
      _ ≤ 12 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (w951490 85 265 (by norm_num)) (by linarith)
  have w461017 : v ^ 85 ≤ v ^ 38 := w951490 38 85 (by norm_num)
  have h7 : v ^ 7 ≤ 1 / 100 := by
    calc v ^ 7 ≤ v ^ 1 := w951490 1 7 (by norm_num)
      _ ≤ 1 / 100 := by simpa using hv1
  have hfin : 56 * v ^ 38 ≤ v ^ 31 := by
    have := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ v ^ 31)
    have : (0 : ℝ) ≤ v ^ 31 := by positivity
    linarith
  have := mul_le_mul_of_nonneg_left w461017 hε0.le
  have := mul_le_mul_of_nonneg_left hfin hε0.le
  linarith

end w883580.Field.v690086.w993584.w553490
