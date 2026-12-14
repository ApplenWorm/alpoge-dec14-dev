module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import P.M68328

@[expose] public section

noncomputable section

namespace w920300.v705012.w616188

theorem w376974 {β w056814 w048350 T w930615 η t w497977 w709546 lo hi k Or ny w824006 w162549 ε w836701 : ℝ}
    (hβ : 0 < β) (w106705 : β ≤ w056814) (w051239 : 1 ≤ w048350) (hT : 100 ≤ T) (hθ₀ : 0 ≤ w930615) (hX : w930615 + T⁻¹ < 1)
    (w458178 : 0 < η) (hη : η ≤ 1 / 50) (w010039 : η⁻¹ ≤ w048350)
    (w846707 : 0 ≤ t) (ht : t ≤ β * w048350) (w772296 : 0 ≤ w497977) (hPb : w497977 ≤ w048350 ^ 3) (w293165 : 0 ≤ w709546) (w446130 : w709546 ≤ w048350 ^ 3)
    (w971163 : 0 ≤ lo) (hlo : w709546 * lo ≤ β * w048350) (w094699 : 0 ≤ hi) (hhi : hi ≤ β * w048350) (hk : 0 ≤ k)
    (hOr : Or = k * w056814 * (hi * w930615 + β * T ^ 2 * T ^ (-8 : ℤ)))
    (w083915 : 0 ≤ ny) (hny : ny ^ 2 ≤ w048350) (w587418 : 0 ≤ w824006) (w484146 : w824006 ^ 2 ≤ w048350) (w752054 : 0 ≤ w162549) (w646643 : w162549 ≤ 2 * w048350)
    (hε : ε = (1 - Real.exp (-η)) * β)
    (w730512 : w836701 = w709546 * (lo * w930615 + 20 * β * T ^ (-20 : ℤ) + Or / (k * w056814)) + β * (ny + 1) * T ^ (-8 : ℤ) +
      β * Or / (k * w056814 ^ 2)) :
    t * w930615 + w497977 * (20 * β * T ^ (-20 : ℤ)) + 4 * T ^ (-9 : ℤ) * (t * w824006 + ε * ny) +
        w162549 * √(ε ^ 2 * ((ny + 1) * T ^ (-8 : ℤ)) +
          2 * ε * (w836701 + t * w824006 * (4 * T ^ (-9 : ℤ) + √(2 * Or / k) / w056814))) ≤
      ε * (100 * w048350 ^ 6 * (w930615 + T⁻¹) ^ ((1 : ℝ) / 8)) := by
  have w404670 : 0 < T := by linarith
  have hz : ∀ n : ℕ, T ^ (-(n : ℤ)) = T⁻¹ ^ n := fun n => by
    rw [zpow_neg, zpow_natCast, inv_pow]
  have w734877 : T ^ (-8 : ℤ) = T⁻¹ ^ 8 := hz 8
  have w089285 : T ^ (-9 : ℤ) = T⁻¹ ^ 9 := hz 9
  have w638318 : T ^ (-20 : ℤ) = T⁻¹ ^ 20 := hz 20
  have w727708 : β * T ^ 2 * T ^ (-8 : ℤ) = β * T⁻¹ ^ 6 := by
    rw [w734877]
    have hTs : T * T⁻¹ = 1 := mul_inv_cancel₀ w404670.ne'
    calc β * T ^ 2 * T⁻¹ ^ 8 = β * (T * T⁻¹) ^ 2 * T⁻¹ ^ 6 := by ring
      _ = β * T⁻¹ ^ 6 := by rw [hTs]; ring
  rw [w727708] at hOr
  rw [w734877, w638318] at w730512
  rw [w734877, w089285, w638318]
  have hs0 : 0 < T⁻¹ := inv_pos.mpr w404670
  generalize T⁻¹ = s at hs0 hX hOr w730512 ⊢
  have hu0 : 0 < w930615 + s := by linarith
  have hs1 : s ≤ 1 := by linarith
  set w := (w930615 + s) ^ ((1 : ℝ) / 8) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hu0 _
  have hw1 : w < 1 := Real.rpow_lt_one hu0.le hX (by norm_num)
  have w562518 : w ^ 8 = w930615 + s := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have w503105 : w ^ 2 ≤ w := pow_le_of_le_one hw0.le hw1.le (by norm_num)
  have w336380 : w ^ 4 ≤ w ^ 2 := pow_le_pow_of_le_one hw0.le hw1.le (by norm_num)
  have huw : w930615 + s ≤ w ^ 4 := by
    rw [← w562518]; exact pow_le_pow_of_le_one hw0.le hw1.le (by norm_num)
  obtain ⟨hc0, w957186⟩ := w849977 w458178 hη w010039
  have hε0 : 0 < ε := by rw [hε]; positivity
  have w814241 : β ≤ 2 * w048350 * ε := by
    rw [hε]; linarith [mul_le_mul_of_nonneg_right w957186 hβ.le]
  have w114571 : ny ≤ w048350 := w897208 w083915 w051239 hny
  have w337887 : w824006 ≤ w048350 := w897208 w587418 w051239 w484146
  have w815779 : hi * w930615 + β * s ^ 6 ≤ β * w048350 * (w930615 + s) := by
    have h1 : hi * w930615 ≤ β * w048350 * w930615 := mul_le_mul_of_nonneg_right hhi hθ₀
    have h2 : β * s ^ 6 ≤ β * s := mul_le_mul_of_nonneg_left (pow_le_of_le_one hs0.le hs1 (by norm_num)) hβ.le
    have h3 : β * s ≤ β * s * w048350 := le_mul_of_one_le_right (by positivity) w051239
    linarith
  obtain ⟨w042587, w390585, -, w285317, w938680, w182826⟩ :=
    w437611 hβ w106705 w051239 hk hu0 w562518 (by positivity) w815779 hOr
  subst w730512
  exact w412816 hβ w051239 hs0 hθ₀ hX hw0.le huw w336380 w503105 hε0 w814241 w846707 ht hPb w446130 hlo w083915 w114571
    w587418 w337887 w646643 w042587 w390585 w285317 w938680 w182826

end w920300.v705012.w616188
