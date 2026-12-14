module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section

namespace w920300.v705012.w616188

theorem w849977 {η w048350 : ℝ} (w458178 : 0 < η) (hη : η ≤ 1 / 50) (w010039 : η⁻¹ ≤ w048350) :
    0 < 1 - Real.exp (-η) ∧ 1 ≤ 2 * w048350 * (1 - Real.exp (-η)) := by
  have w441559 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have w166399 : Real.exp (-η) * (1 + η) ≤ 1 := by
    have h1 : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp η) (Real.exp_pos (-η)).le
    linarith
  have w908112 : (1 : ℝ) / 2 ≤ Real.exp (-η) := by linarith
  have h5 := mul_le_mul_of_nonneg_left w908112 w458178.le
  have w584012 : η ≤ 2 * (1 - Real.exp (-η)) := by linarith
  have w450733 : 1 ≤ w048350 * η := by
    have := mul_le_mul_of_nonneg_right w010039 w458178.le
    rwa [inv_mul_cancel₀ w458178.ne'] at this
  have w314553 : 0 ≤ w048350 := le_trans (inv_pos.mpr w458178).le w010039
  have w911673 := mul_le_mul_of_nonneg_left w584012 w314553
  exact ⟨by linarith [mul_pos (Real.exp_pos (-η)) w458178], by linarith⟩

theorem w897208 {x Z : ℝ} (hx : 0 ≤ x) (w512847 : 1 ≤ Z) (h : x ^ 2 ≤ Z) : x ≤ Z := by
  nlinarith

theorem w437611 {β w056814 w048350 k Or X U w : ℝ} (hβ : 0 < β) (w106705 : β ≤ w056814) (w051239 : 1 ≤ w048350) (hk : 0 ≤ k)
    (hU : 0 < U) (w562518 : w ^ 8 = U) (w966046 : 0 ≤ X) (w815779 : X ≤ β * w048350 * U)
    (hOr : Or = k * w056814 * X) :
    0 ≤ Or / (k * w056814) ∧ Or / (k * w056814) ≤ β * w048350 * U ∧
      0 ≤ β * Or / (k * w056814 ^ 2) ∧ β * Or / (k * w056814 ^ 2) ≤ β * w048350 * U ∧
      0 ≤ √(2 * Or / k) / w056814 ∧ √(2 * Or / k) / w056814 ≤ 2 * w048350 * w ^ 4 := by
  have w847779 : 0 < w056814 := by linarith
  have w314553 : 0 < w048350 := by linarith
  rcases hk.eq_or_lt with h0 | hkp
  · subst h0
    simp only [zero_mul, div_zero, Real.sqrt_zero, zero_div]
    exact ⟨le_rfl, by positivity, le_rfl, by positivity, le_rfl, by positivity⟩
  · have w532320 : k ≠ 0 := hkp.ne'
    have w285211 : w056814 ≠ 0 := w847779.ne'
    have w087246 : Or / (k * w056814) = X := by rw [hOr]; field_simp
    have w105579 : β * Or / (k * w056814 ^ 2) = β * X / w056814 := by rw [hOr]; field_simp
    have w358612 : 2 * Or / k = 2 * w056814 * X := by rw [hOr]; field_simp
    rw [w087246, w105579, w358612]
    refine ⟨w966046, w815779, by positivity, ?_, by positivity, ?_⟩
    · rw [div_le_iff₀ w847779]
      have h1 := mul_le_mul_of_nonneg_left w106705 w966046
      have h2 := mul_le_mul_of_nonneg_right w815779 w847779.le
      linarith
    · rw [div_le_iff₀ w847779, Real.sqrt_le_left (by positivity)]
      have e : (2 * w048350 * w ^ 4 * w056814) ^ 2 = 4 * w048350 ^ 2 * w056814 ^ 2 * U := by rw [← w562518]; ring
      rw [e]
      have h1 : β * w048350 * U ≤ w056814 * w048350 * U :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w106705 w314553.le) hU.le
      have h2 : w048350 ≤ w048350 ^ 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ w056814 ^ 2 * U)
      have h4 := mul_le_mul_of_nonneg_left (w815779.trans h1) (by positivity : (0 : ℝ) ≤ 2 * w056814)
      have h5 : 0 ≤ w056814 ^ 2 * U * w048350 ^ 2 := by positivity
      linarith

theorem w412816 {β w048350 s w930615 w t w497977 w709546 lo ny w824006 w162549 ε w590009 w916073 w824680 : ℝ}
    (hβ : 0 < β) (w051239 : 1 ≤ w048350) (hs0 : 0 < s) (hθ₀ : 0 ≤ w930615) (w721042 : w930615 + s < 1)
    (hw0 : 0 ≤ w) (huw : w930615 + s ≤ w ^ 4) (w336380 : w ^ 4 ≤ w ^ 2) (w503105 : w ^ 2 ≤ w)
    (hε0 : 0 < ε) (w814241 : β ≤ 2 * w048350 * ε) (w846707 : 0 ≤ t) (ht : t ≤ β * w048350)
    (hPb : w497977 ≤ w048350 ^ 3) (w446130 : w709546 ≤ w048350 ^ 3)
    (hlo : w709546 * lo ≤ β * w048350) (w083915 : 0 ≤ ny) (hny : ny ≤ w048350) (w587418 : 0 ≤ w824006) (w484146 : w824006 ≤ w048350)
    (w646643 : w162549 ≤ 2 * w048350) (w042587 : 0 ≤ w590009) (w390585 : w590009 ≤ β * w048350 * (w930615 + s))
    (w285317 : w916073 ≤ β * w048350 * (w930615 + s)) (w938680 : 0 ≤ w824680) (w182826 : w824680 ≤ 2 * w048350 * w ^ 4) :
    t * w930615 + w497977 * (20 * β * s ^ 20) + 4 * s ^ 9 * (t * w824006 + ε * ny) +
        w162549 * √(ε ^ 2 * ((ny + 1) * s ^ 8) +
          2 * ε * (w709546 * (lo * w930615 + 20 * β * s ^ 20 + w590009) + β * (ny + 1) * s ^ 8 + w916073 +
            t * w824006 * (4 * s ^ 9 + w824680))) ≤
      ε * (100 * w048350 ^ 6 * w) := by
  have w314553 : 0 < w048350 := by linarith
  have hs1 : s ≤ 1 := by linarith
  have w905690 : s ≤ w930615 + s := by linarith
  have w363537 : w930615 ≤ w930615 + s := by linarith
  have w462571 : ∀ n : ℕ, n ≠ 0 → s ^ n ≤ w930615 + s := fun n hn =>
    (pow_le_of_le_one hs0.le hs1 hn).trans w905690
  have w512847 : ∀ m n : ℕ, m ≤ n → w048350 ^ m ≤ w048350 ^ n := fun m n h => pow_le_pow_right₀ w051239 h
  have w416294 : 0 ≤ β * (w930615 + s) := by positivity
  have w819670 : w930615 + s ≤ w := huw.trans (w336380.trans w503105)
  have w747348 : t * w930615 ≤ 2 * w048350 ^ 2 * ε * (w930615 + s) := by
    have a := mul_le_mul ht w363537 hθ₀ (by positivity : 0 ≤ β * w048350)
    have b := mul_le_mul_of_nonneg_right w814241 (by positivity : 0 ≤ w048350 * (w930615 + s))
    linarith
  have w918712 : 20 * β * s ^ 20 ≤ 20 * β * (w930615 + s) :=
    mul_le_mul_of_nonneg_left (w462571 20 (by norm_num)) (by positivity)
  have w583709 : w497977 * (20 * β * s ^ 20) ≤ 40 * w048350 ^ 4 * ε * (w930615 + s) := by
    have b := mul_le_mul hPb w918712 (by positivity) (by positivity)
    have c := mul_le_mul_of_nonneg_right w814241 (by positivity : 0 ≤ 20 * w048350 ^ 3 * (w930615 + s))
    linarith
  have w211398 : t * w824006 ≤ 2 * w048350 ^ 3 * ε := by
    have a := mul_le_mul ht w484146 w587418 (by positivity)
    have b := mul_le_mul_of_nonneg_right w814241 (by positivity : 0 ≤ w048350 * w048350)
    linarith
  have w462446 : 4 * s ^ 9 * (t * w824006 + ε * ny) ≤ 12 * w048350 ^ 3 * ε * (w930615 + s) := by
    have c := mul_le_mul_of_nonneg_left hny hε0.le
    have d := mul_le_mul_of_nonneg_left (w512847 1 3 (by norm_num)) hε0.le
    have e : t * w824006 + ε * ny ≤ 3 * w048350 ^ 3 * ε := by linarith
    have f := mul_le_mul (show 4 * s ^ 9 ≤ 4 * (w930615 + s) by linarith [w462571 9 (by norm_num)]) e
      (by positivity) (by positivity)
    linarith
  have w836701 : w709546 * (lo * w930615 + 20 * β * s ^ 20 + w590009) + β * (ny + 1) * s ^ 8 + w916073 ≤
      50 * w048350 ^ 5 * ε * w ^ 4 := by
    have a1 := mul_le_mul hlo w363537 hθ₀ (by positivity : 0 ≤ β * w048350)
    have a2 := mul_le_mul w446130 w918712 (by positivity) (by positivity)
    have a3 := mul_le_mul w446130 w390585 w042587 (by positivity)
    have w560602 := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : ny + 1 ≤ w048350 + 1) hβ.le)
      (w462571 8 (by norm_num)) (by positivity) (by positivity)
    have w617143 := mul_le_mul_of_nonneg_right (w512847 1 4 (by norm_num)) w416294
    have w209388 := mul_le_mul_of_nonneg_right (w512847 3 4 (by norm_num)) w416294
    have z0 := mul_le_mul_of_nonneg_right (w512847 0 4 (by norm_num)) w416294
    have w429335 : w709546 * (lo * w930615 + 20 * β * s ^ 20 + w590009) + β * (ny + 1) * s ^ 8 + w916073 ≤
        25 * w048350 ^ 4 * (β * (w930615 + s)) := by simp only [pow_zero, pow_one] at z0 w617143; linarith
    have c := mul_le_mul_of_nonneg_right w814241 (by positivity : 0 ≤ 25 * w048350 ^ 4 * (w930615 + s))
    have d := mul_le_mul_of_nonneg_left huw (by positivity : 0 ≤ 50 * w048350 ^ 5 * ε)
    linarith
  have w080042 : t * w824006 * (4 * s ^ 9 + w824680) ≤ 12 * w048350 ^ 4 * ε * w ^ 4 := by
    have a : 4 * s ^ 9 + w824680 ≤ 6 * w048350 * w ^ 4 := by
      have := w462571 9 (by norm_num)
      have := mul_le_mul_of_nonneg_right w051239 (by positivity : 0 ≤ w ^ 4)
      linarith
    have b := mul_le_mul w211398 a (by positivity) (by positivity)
    linarith
  have r1 : ε ^ 2 * ((ny + 1) * s ^ 8) ≤ ε ^ 2 * (2 * w048350 * w ^ 4) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε)
    have a := mul_le_mul (by linarith : ny + 1 ≤ w048350 + 1) (w462571 8 (by norm_num)) (by positivity)
      (by positivity)
    have b := mul_le_mul_of_nonneg_right w051239 (by positivity : 0 ≤ w930615 + s)
    have c := mul_le_mul_of_nonneg_left huw (by positivity : 0 ≤ 2 * w048350)
    linarith
  have hR : ε ^ 2 * ((ny + 1) * s ^ 8) +
      2 * ε * (w709546 * (lo * w930615 + 20 * β * s ^ 20 + w590009) + β * (ny + 1) * s ^ 8 + w916073 +
        t * w824006 * (4 * s ^ 9 + w824680)) ≤ (12 * w048350 ^ 3 * ε * w ^ 2) ^ 2 := by
    have a := mul_le_mul_of_nonneg_left (add_le_add w836701 w080042) (by positivity : 0 ≤ 2 * ε)
    have p : 0 ≤ ε ^ 2 * w ^ 4 := by positivity
    have w617143 := mul_le_mul_of_nonneg_right (w512847 1 6 (by norm_num)) p
    have w574720 := mul_le_mul_of_nonneg_right (w512847 4 6 (by norm_num)) p
    have w251368 := mul_le_mul_of_nonneg_right (w512847 5 6 (by norm_num)) p
    have w640571 : 0 ≤ w048350 ^ 6 * (ε ^ 2 * w ^ 4) := by positivity
    simp only [pow_one] at w617143
    linarith
  have hsq : √(ε ^ 2 * ((ny + 1) * s ^ 8) +
      2 * ε * (w709546 * (lo * w930615 + 20 * β * s ^ 20 + w590009) + β * (ny + 1) * s ^ 8 + w916073 +
        t * w824006 * (4 * s ^ 9 + w824680))) ≤ 12 * w048350 ^ 3 * ε * w ^ 2 :=
    (Real.sqrt_le_left (by positivity)).mpr hR
  have w810668 := mul_le_mul w646643 hsq (Real.sqrt_nonneg _) (by positivity)
  have q : ε * (w930615 + s) ≤ ε * w := mul_le_mul_of_nonneg_left w819670 hε0.le
  have w105579 : ε * w ^ 2 ≤ ε * w := mul_le_mul_of_nonneg_left w503105 hε0.le
  have p2 : 0 ≤ ε * (w930615 + s) := by positivity
  have w042049 : 0 ≤ ε * w ^ 2 := by positivity
  have c2 := mul_le_mul (w512847 2 6 (by norm_num)) q p2 (by positivity)
  have w915672 := mul_le_mul (w512847 3 6 (by norm_num)) q p2 (by positivity)
  have w905775 := mul_le_mul (w512847 4 6 (by norm_num)) q p2 (by positivity)
  have w383179 := mul_le_mul (w512847 4 6 (by norm_num)) w105579 w042049 (by positivity)
  have w734003 : 0 ≤ w048350 ^ 6 * (ε * w) := by positivity
  linarith

end w920300.v705012.w616188
