module
public import P.M97185

@[expose] public section

noncomputable section

namespace w920300.v705012.w045997

theorem w339506 {T β a hi w930615 e H : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (ha : T ^ 60 * β ≤ a)
    (hhi : hi ≤ β * T ^ 2) (hθ : 0 ≤ w930615) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) (hH : 3 * H ≤ e) :
    6 * e + (hi * a * (w930615 + √T * (4 * T ^ (-9 : ℤ))) + 3 * H) ≤ a * (β * T ^ 2) * (w930615 + T ^ (-8 : ℤ)) := by
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  set X : ℝ := T ^ (-9 : ℤ) with w836095
  have w966046 : 0 < X := zpow_pos w404670 _
  have w120189 : T ^ (-8 : ℤ) = T * X := by
    rw [w836095, ← zpow_one_add₀ w404670.ne']; norm_num
  have w029736 : T ^ 9 * X = 1 := by
    rw [w836095, ← zpow_natCast, ← zpow_add₀ w404670.ne']; norm_num
  have hs : 10 ≤ √T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have w941848 : 8 * √T ≤ T := by
    have := Real.mul_self_sqrt w404670.le
    nlinarith
  rw [w120189]
  have h1 : hi * a * w930615 ≤ a * (β * T ^ 2) * w930615 := by
    have : hi * a ≤ (β * T ^ 2) * a := mul_le_mul_of_nonneg_right hhi ha0
    nlinarith [mul_le_mul_of_nonneg_right this hθ]
  have h2 : hi * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have hs0 : 0 ≤ √T := Real.sqrt_nonneg _
    have e1 : hi * a * (√T * (4 * X)) ≤ (β * T ^ 2) * a * (√T * (4 * X)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi ha0) (by positivity)
    have e2 : (β * T ^ 2) * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
      have hb : 0 ≤ (β * T ^ 2) * a * X := by positivity
      nlinarith [mul_le_mul_of_nonneg_left w941848 hb]
    linarith
  have h3 : 7 * e ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have w714916 : 14 ≤ T ^ 24 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 24)
    have w456038 : T ^ 60 * β * (β * T ^ 2) * (T * X) ≤ a * (β * T ^ 2) * (T * X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)
    have w475049 : T ^ 60 * β * (β * T ^ 2) * (T * X) = β ^ 2 * T ^ 54 * (T ^ 9 * X) := by ring
    rw [w475049, w029736, mul_one] at w456038
    have w303567 : 14 * (β ^ 2 * T ^ 30) ≤ β ^ 2 * T ^ 54 := by
      have : β ^ 2 * T ^ 54 = (β ^ 2 * T ^ 30) * T ^ 24 := by ring
      rw [this]; nlinarith [show 0 ≤ β ^ 2 * T ^ 30 by positivity]
    linarith
  nlinarith [h1, h2, h3]

end w920300.v705012.w045997
