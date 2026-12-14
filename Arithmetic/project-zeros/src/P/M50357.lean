module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace w883580.Field.v690086.w993584.w520048

theorem w382672 {T β w056814 k : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (w106705 : β ≤ w056814) (hk : 0 < k) :
    4 * T ^ (-9 : ℤ) + √(2 * (k * w056814 * (β * T ^ 2) * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ))) / k) / w056814 ≤
      9 * T ^ (-3 : ℤ) := by
  have w404670 : 0 < T := by linarith
  have w671926 : 0 < w056814 := by linarith
  have w814361 : 0 ≤ β := by linarith
  set y := T⁻¹ with hy
  have hy0 : 0 < y := inv_pos.mpr w404670
  have w083031 : T * y = 1 := mul_inv_cancel₀ w404670.ne'
  have hy1 : y ≤ 1 := by rw [hy]; exact inv_le_one_of_one_le₀ (by linarith)
  have w089285 : T ^ (-9 : ℤ) = y ^ 9 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  have w734877 : T ^ (-8 : ℤ) = y ^ 8 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  have w694113 : T ^ (-3 : ℤ) = y ^ 3 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  rw [w089285, w734877, w694113]
  have hss : √T * √T = T := Real.mul_self_sqrt w404670.le
  have hs : 10 ≤ √T := by
    have h := Real.sqrt_le_sqrt (show (10 : ℝ) ^ 2 ≤ T by linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have w399611 : √T * y * √T = 1 := by rw [mul_right_comm, hss, w083031]
  have w125127 : 0 ≤ √T * y := mul_nonneg (Real.sqrt_nonneg _) hy0.le
  have hsy : √T * y ≤ 1 / 10 := by
    have h := mul_le_mul_of_nonneg_left hs w125127
    linarith
  have w660186 : 2 * (k * w056814 * (β * T ^ 2) * (6 * (4 * y ^ 9) * √T + y ^ 8)) / k =
      2 * w056814 * β * ((T * y) ^ 2 * (24 * (√T * y) * y ^ 6 + y ^ 6)) := by
    rw [div_eq_iff hk.ne']; ring
  rw [w660186, w083031, one_pow, one_mul]
  have w849434 : 0 < y ^ 6 := pow_pos hy0 6
  have h1 : 24 * (√T * y) * y ^ 6 + y ^ 6 ≤ 4 * y ^ 6 := by nlinarith
  have h2 : 2 * w056814 * β * (24 * (√T * y) * y ^ 6 + y ^ 6) ≤ 2 * w056814 * β * (4 * y ^ 6) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 2 * w056814 * β * (4 * y ^ 6) ≤ (3 * w056814 * y ^ 3) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg w671926.le w849434.le) (sub_nonneg.2 w106705),
      mul_nonneg (mul_nonneg w671926.le w849434.le) w814361]
  have h4 : √(2 * w056814 * β * (24 * (√T * y) * y ^ 6 + y ^ 6)) ≤ 3 * w056814 * y ^ 3 := by
    calc _ ≤ √((3 * w056814 * y ^ 3) ^ 2) := Real.sqrt_le_sqrt (h2.trans h3)
      _ = 3 * w056814 * y ^ 3 := Real.sqrt_sq (by positivity)
  have h5 : √(2 * w056814 * β * (24 * (√T * y) * y ^ 6 + y ^ 6)) / w056814 ≤ 3 * y ^ 3 := by
    rw [div_le_iff₀ w671926]; linarith
  have w911673 : y ^ 9 ≤ y ^ 3 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
  have h7 : 0 ≤ y ^ 3 := pow_nonneg hy0.le 3
  linarith

theorem w575642 {w687485 T β ε t nz w524383 w162549 o₂ w257478 w587689 Q w233144 o₁ g : ℝ} (hT : 100 ≤ w687485) (w414016 : T = w687485 ^ 30) (hβ : 1 ≤ β)
    (hε : β / (2 * w687485) ≤ ε) (w846707 : 0 ≤ t) (ht : t ≤ β * w687485 ^ 3) (w333658 : 0 ≤ nz) (hz : nz ≤ β * w687485 ^ 4)
    (w120671 : 0 ≤ w524383) (hΦ : w524383 ≤ w687485 ^ 3) (w038838 : 0 ≤ w162549) (hω : w162549 ≤ 2 * w687485 ^ 3) (w979433 : 0 ≤ o₂)
    (ho₂ : o₂ ≤ 9 * T ^ (-3 : ℤ)) (w443611 : 0 ≤ w257478) (w585771 : w257478 ≤ w687485 ^ (-145 : ℤ)) (w307765 : 0 ≤ Q) (hQ : Q ≤ 3 * w687485 ^ 3)
    (w308160 : 0 ≤ w587689) (hl : w587689 ≤ 3 * β * w687485 ^ 3) (w897846 : w233144 = 20 * β * T ^ (-20 : ℤ)) (w787560 : 0 ≤ o₁)
    (ho₁ : o₁ ≤ (w524383 + 1) * T ^ (-8 : ℤ)) (hg0 : 0 ≤ g)
    (hg : g ≤ w587689 * w257478 + Q * (20 * β * T ^ (-20 : ℤ)) + β * (w524383 + 1) * T ^ (-8 : ℤ) + nz * (4 * T ^ (-9 : ℤ))) :
    t * w257478 - -w233144 + o₂ * (nz + ε * w524383) + w162549 * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ ε * w687485 ^ (-31 : ℤ) := by
  subst w414016 w897846
  have w404670 : 0 < w687485 := by linarith
  have w814361 : 0 ≤ β := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hε
  have w814241 : β ≤ ε * (2 * w687485) := (div_le_iff₀ (by positivity)).mp hε
  set x := w687485⁻¹ with hx
  have hx0 : 0 < x := inv_pos.mpr w404670
  have w318454 : w687485 * x = 1 := mul_inv_cancel₀ w404670.ne'
  have hx1 : x ≤ 1 / 100 := by rw [hx, one_div]; exact inv_anti₀ (by norm_num) hT
  have w984379 : x ≤ 1 := by linarith
  have hxp : ∀ n : ℕ, 0 ≤ x ^ n := fun n => pow_nonneg hx0.le n
  have w337249 : ∀ n : ℕ, 0 ≤ w687485 ^ n := fun n => pow_nonneg w404670.le n
  have red : ∀ k m : ℕ, w687485 ^ k * x ^ (k + m) = x ^ m := fun k m => by
    rw [pow_add, ← mul_assoc, ← mul_pow, w318454, one_pow, one_mul]
  have small : ∀ m : ℕ, x ^ (m + 1) ≤ 1 / 100 := fun m =>
    (pow_le_of_le_one hx0.le w984379 (Nat.succ_ne_zero m)).trans hx1
  have w128227 : ∀ a m : ℕ, x ^ (a + (m + 1)) ≤ x ^ a / 100 := fun a m => by
    rw [pow_add]; have h := mul_le_mul_of_nonneg_left (small m) (hxp a); linarith
  have w694113 : (w687485 ^ 30) ^ (-3 : ℤ) = x ^ 90 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have w734877 : (w687485 ^ 30) ^ (-8 : ℤ) = x ^ 240 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have w089285 : (w687485 ^ 30) ^ (-9 : ℤ) = x ^ 270 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have w638318 : (w687485 ^ 30) ^ (-20 : ℤ) = x ^ 600 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have w835259 : w687485 ^ (-145 : ℤ) = x ^ 145 := by rw [zpow_neg, zpow_ofNat, hx, inv_pow]
  have w572148 : w687485 ^ (-31 : ℤ) = x ^ 31 := by rw [zpow_neg, zpow_ofNat, hx, inv_pow]
  rw [w694113] at ho₂
  rw [w734877] at ho₁
  rw [w734877, w089285, w638318] at hg
  rw [w835259] at w585771
  rw [w638318, w572148]
  have w857782 : 1 ≤ w687485 ^ 3 := one_le_pow₀ (by linarith)
  have w133111 : w524383 + 1 ≤ 2 * w687485 ^ 3 := by linarith
  have hA : t * w257478 ≤ 2 * ε * x ^ 141 :=
    calc t * w257478 ≤ (β * w687485 ^ 3) * x ^ 145 := mul_le_mul ht w585771 w443611 (mul_nonneg w814361 (w337249 3))
      _ ≤ (ε * (2 * w687485) * w687485 ^ 3) * x ^ 145 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w814241 (w337249 3)) (hxp 145)
      _ = 2 * ε * (w687485 ^ 4 * x ^ (4 + 141)) := by ring
      _ = 2 * ε * x ^ 141 := by rw [red]
  have hB : 20 * β * x ^ 600 ≤ 40 * ε * x ^ 599 :=
    calc 20 * β * x ^ 600 ≤ 20 * (ε * (2 * w687485)) * x ^ 600 :=
        mul_le_mul_of_nonneg_right (by linarith) (hxp 600)
      _ = 40 * ε * (w687485 ^ 1 * x ^ (1 + 599)) := by ring
      _ = 40 * ε * x ^ 599 := by rw [red]
  have hnz : nz ≤ ε * (2 * w687485) * w687485 ^ 4 := hz.trans (mul_le_mul_of_nonneg_right w814241 (w337249 4))
  have w457062 : ε * w524383 ≤ ε * w687485 ^ 3 := mul_le_mul_of_nonneg_left hΦ hε0.le
  have hC : o₂ * (nz + ε * w524383) ≤ 18 * ε * x ^ 85 + 9 * ε * x ^ 87 :=
    calc o₂ * (nz + ε * w524383) ≤ (9 * x ^ 90) * (ε * (2 * w687485) * w687485 ^ 4 + ε * w687485 ^ 3) :=
        mul_le_mul ho₂ (by linarith) (add_nonneg w333658 (mul_nonneg hε0.le w120671))
          (mul_nonneg (by norm_num) (hxp 90))
      _ = 18 * ε * (w687485 ^ 5 * x ^ (5 + 85)) + 9 * ε * (w687485 ^ 3 * x ^ (3 + 87)) := by ring
      _ = 18 * ε * x ^ 85 + 9 * ε * x ^ 87 := by rw [red, red]
  have g1 : w587689 * w257478 ≤ 3 * β * x ^ 142 :=
    calc w587689 * w257478 ≤ (3 * β * w687485 ^ 3) * x ^ 145 :=
        mul_le_mul hl w585771 w443611 (mul_nonneg (mul_nonneg (by norm_num) w814361) (w337249 3))
      _ = 3 * β * (w687485 ^ 3 * x ^ (3 + 142)) := by ring
      _ = 3 * β * x ^ 142 := by rw [red]
  have g2 : Q * (20 * β * x ^ 600) ≤ 60 * β * x ^ 597 :=
    calc Q * (20 * β * x ^ 600) ≤ (3 * w687485 ^ 3) * (20 * β * x ^ 600) :=
        mul_le_mul_of_nonneg_right hQ (mul_nonneg (mul_nonneg (by norm_num) w814361) (hxp 600))
      _ = 60 * β * (w687485 ^ 3 * x ^ (3 + 597)) := by ring
      _ = 60 * β * x ^ 597 := by rw [red]
  have w731638 : β * (w524383 + 1) * x ^ 240 ≤ 2 * β * x ^ 237 :=
    calc β * (w524383 + 1) * x ^ 240 ≤ β * (2 * w687485 ^ 3) * x ^ 240 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w133111 w814361) (hxp 240)
      _ = 2 * β * (w687485 ^ 3 * x ^ (3 + 237)) := by ring
      _ = 2 * β * x ^ 237 := by rw [red]
  have w969539 : nz * (4 * x ^ 270) ≤ 4 * β * x ^ 266 :=
    calc nz * (4 * x ^ 270) ≤ (β * w687485 ^ 4) * (4 * x ^ 270) :=
        mul_le_mul_of_nonneg_right hz (mul_nonneg (by norm_num) (hxp 270))
      _ = 4 * β * (w687485 ^ 4 * x ^ (4 + 266)) := by ring
      _ = 4 * β * x ^ 266 := by rw [red]
  have s1 := w128227 142 454
  have s2 := w128227 142 94
  have w624511 := w128227 142 123
  simp only [Nat.reduceAdd] at s1 s2 w624511
  have hgb : g ≤ 4 * β * x ^ 142 := by
    have w456038 := mul_le_mul_of_nonneg_left s1 w814361
    have w475049 := mul_le_mul_of_nonneg_left s2 w814361
    have w303567 := mul_le_mul_of_nonneg_left w624511 w814361
    linarith
  have w577136 : o₁ ≤ 2 * x ^ 237 :=
    ho₁.trans (calc (w524383 + 1) * x ^ 240 ≤ (2 * w687485 ^ 3) * x ^ 240 := mul_le_mul_of_nonneg_right w133111 (hxp 240)
      _ = 2 * (w687485 ^ 3 * x ^ (3 + 237)) := by ring
      _ = 2 * x ^ 237 := by rw [red])
  have w541667 : w687485 * x ^ 142 = x ^ 141 := by simpa using red 1 141
  have w087246 : ε ^ 2 * o₁ ≤ ε ^ 2 * (2 * x ^ 237) := mul_le_mul_of_nonneg_left w577136 (sq_nonneg ε)
  have w105579 : 2 * ε * g ≤ 2 * ε * (4 * β * x ^ 142) := mul_le_mul_of_nonneg_left hgb (by linarith)
  have w358612 : ε * (β * x ^ 142) ≤ ε * (ε * (2 * w687485) * x ^ 142) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w814241 (hxp 142)) hε0.le
  have w862949 : ε * (ε * (2 * w687485) * x ^ 142) = 2 * ε ^ 2 * x ^ 141 := by rw [← w541667]; ring
  have w886459 := w128227 140 96
  have w407511 := w128227 140 0
  simp only [Nat.reduceAdd] at w886459 w407511
  have w343697 := mul_le_mul_of_nonneg_left w886459 (sq_nonneg ε)
  have w330112 := mul_le_mul_of_nonneg_left w407511 (sq_nonneg ε)
  have hsq : (5 * ε * x ^ 70) ^ 2 = 25 * ε ^ 2 * x ^ 140 := by ring
  have w622047 : 0 ≤ ε ^ 2 * x ^ 140 := mul_nonneg (sq_nonneg ε) (hxp 140)
  have w660186 : ε ^ 2 * o₁ + 2 * ε * g ≤ (5 * ε * x ^ 70) ^ 2 := by
    rw [hsq]; linarith only [w087246, w105579, w358612, w862949, w343697, w330112, w622047]
  have w977415 : √(ε ^ 2 * o₁ + 2 * ε * g) ≤ 5 * ε * x ^ 70 :=
    calc _ ≤ √((5 * ε * x ^ 70) ^ 2) := Real.sqrt_le_sqrt w660186
      _ = 5 * ε * x ^ 70 := Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hε0.le) (hxp 70))
  have hD : w162549 * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ 10 * ε * x ^ 67 :=
    calc w162549 * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ (2 * w687485 ^ 3) * (5 * ε * x ^ 70) :=
        mul_le_mul hω w977415 (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (w337249 3))
      _ = 10 * ε * (w687485 ^ 3 * x ^ (3 + 67)) := by ring
      _ = 10 * ε * x ^ 67 := by rw [red]
  have f1 := mul_le_mul_of_nonneg_left (w128227 31 109) hε0.le
  have f2 := mul_le_mul_of_nonneg_left (w128227 31 567) hε0.le
  have w207706 := mul_le_mul_of_nonneg_left (w128227 31 53) hε0.le
  have w816711 := mul_le_mul_of_nonneg_left (w128227 31 55) hε0.le
  have w337210 := mul_le_mul_of_nonneg_left (w128227 31 35) hε0.le
  simp only [Nat.reduceAdd] at f1 f2 w207706 w816711 w337210
  have w392361 : 0 ≤ ε * x ^ 31 := mul_nonneg hε0.le (hxp 31)
  linarith

end w883580.Field.v690086.w993584.w520048
