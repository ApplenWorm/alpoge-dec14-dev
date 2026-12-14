module

public import P.M48366
public import P.M08298
public import P.M19271
public import P.M38826
public import P.M52545
public import P.M83637
public import P.M37323
public import P.M19347
public import P.M14974
public import P.M73837

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w678941

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}


theorem w592807 (f g Θ : w.A.M.F) :
    dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 2 * (w530770 f (g ⊞₂ Θ) - w530770 f g - w530770 f Θ) := by
  have h1 := w909958 (f ⊞₂ g) Θ
  have h2 := w909958 f (g ⊞₂ Θ)
  have h3 := w909958 f g
  have h4 := w909958 g Θ
  have hd := v758105 ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ))
  have w674330 := w828581 ((f ⊞₂ g) ⊞₂ Θ) f (g ⊞₂ Θ)
  have w399631 := w828581 f (f ⊞₂ g) Θ
  have w514551 := w539883.w319931 f g
  have w532452 := w828581 (g ⊞₂ Θ) (f ⊞₂ g) Θ
  have w760360 := w828581 (f ⊞₂ g) g Θ
  have w852352 := w539883.w319931 g f
  have w771264 := w539883.w319931 Θ g
  rw [w661912 g f] at w852352
  rw [w661912 Θ g] at w771264
  have c1 := w044525 ((f ⊞₂ g) ⊞₂ Θ) f
  have c2 := w044525 ((f ⊞₂ g) ⊞₂ Θ) (g ⊞₂ Θ)
  have w915672 := w044525 (g ⊞₂ Θ) (f ⊞₂ g)
  have w905775 := w044525 (f ⊞₂ g) g
  have w383179 := w044525 (g ⊞₂ Θ) Θ
  have w550517 := w044525 g f
  have w548892 := w044525 Θ g
  nlinarith

theorem v078252 (y : w.A.M.F) : dist 0 y = w225675 y := by
  have h := w809199 (0 : w.A.M.F) y
  rwa [w305512] at h

theorem w491613 (y y' : w.A.M.F) : w225675 y ≤ w225675 y' + dist y y' := by
  have h := dist_triangle (0 : w.A.M.F) y' y
  rw [v078252, v078252, dist_comm y' y] at h
  exact h

theorem w185687 (x y y' : w.A.M.F) :
    w530770 x y - w530770 x y' ≤ dist y y' * (2 * w225675 x + w225675 y + w225675 y') := by
  have e1 := v758105 x y
  have e2 := v758105 x y'
  have t1 : dist x y ≤ w225675 x + w225675 y := by
    have := dist_triangle x 0 y
    rwa [dist_comm x 0, v078252, v078252] at this
  have t2 : dist x y' ≤ dist x y + dist y y' := dist_triangle x y y'
  have w823203 : dist x y ≤ dist x y' + dist y y' := by
    have := dist_triangle x y' y
    rwa [dist_comm y' y] at this
  have n1 := w491613 y y'
  have w570428 := w491613 y' y
  rw [dist_comm y' y] at w570428
  have w579870 := dist_nonneg (x := x) (y := y)
  have w110546 := dist_nonneg (x := x) (y := y')
  have w469865 := dist_nonneg (x := y) (y := y')
  have w143865 := w603083 x
  have hn1 := w603083 y
  have hn2 := w603083 y'
  have w368369 : dist x y' ≤ w225675 x + w225675 y' := by
    have := dist_triangle x 0 y'
    rwa [dist_comm x 0, v078252, v078252] at this
  have key : 2 * (w530770 x y - w530770 x y') = (w225675 y ^ 2 - w225675 y' ^ 2) + (dist x y' ^ 2 - dist x y ^ 2) := by
    linarith
  have w456038 : w225675 y ^ 2 - w225675 y' ^ 2 ≤ dist y y' * (w225675 y + w225675 y') := by
    nlinarith [mul_le_mul_of_nonneg_right n1 (add_nonneg hn1 hn2)]
  have w475049 : dist x y' ^ 2 - dist x y ^ 2 ≤ dist y y' * (dist x y' + dist x y) := by
    nlinarith [mul_le_mul_of_nonneg_right t2 (add_nonneg w110546 w579870)]
  have w303567 : dist y y' * (dist x y' + dist x y) ≤ dist y y' * (2 * w225675 x + w225675 y + w225675 y') :=
    mul_le_mul_of_nonneg_left (by linarith) w469865
  nlinarith [mul_nonneg w469865 w143865, mul_nonneg w469865 hn1, mul_nonneg w469865 hn2]

theorem w858294 {Γ Δ : Type} {Y : w131897 → Γ} {Z : w131897 → Δ} (h : w704569 Y Z) {y : w.A.M.F} (hy : v050344 Y y) :
    v050344 Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)


theorem w785592 (T : ℝ) (hT : (10 : ℝ) ^ 5000 ≤ T) :
    14 / T + √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) ≤
      T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w404670 : (0 : ℝ) < T := lt_of_lt_of_le one_pos w857782
  have w942014 : (32 : ℝ) ^ 8 ≤ T :=
    calc (32 : ℝ) ^ 8 ≤ 10 ^ 13 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ T := hT
  clear hT
  set p := T ^ (-(1 / 8 : ℝ)) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos w404670 _
  have w435719 : p ^ 8 = 1 / T := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
    rw [Real.rpow_neg_one]
  have w941848 : 1 / √T = p ^ 4 := by
    have h1 : √(1 / T) = p ^ 4 := by
      rw [← w435719, show p ^ 8 = (p ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [← h1, Real.sqrt_div' 1 w404670.le, Real.sqrt_one]
  have w234203 : 0 < √T := Real.sqrt_pos.2 w404670
  have w414016 : √T * √T = T := Real.mul_self_sqrt w404670.le
  have w791868 : 1 / T * √(2 * T) = √2 * p ^ 4 := by
    rw [Real.sqrt_mul (by norm_num) T, ← w941848]
    field_simp
    nlinarith [w414016]
  have w740289 : p ≤ 1 / 32 := by
    have h32 : ((1 : ℝ) / 32) ^ 8 = 1 / 32 ^ 8 := by norm_num
    have hle : p ^ 8 ≤ (1 / 32) ^ 8 := by
      rw [w435719, h32]
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      exact w942014
    exact (pow_le_pow_iff_left₀ hp0.le (by norm_num) (by norm_num)).1 hle
  have hp1 : p ≤ 1 := by linarith
  have w344415 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have w431311 : p ^ 4 ≤ p ^ 2 := pow_le_pow_of_le_one hp0.le hp1 (by norm_num)
  have w315874 : p ^ 8 ≤ p ^ 4 := pow_le_pow_of_le_one hp0.le hp1 (by norm_num)
  have hinner : 2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T) ≤ (18 * p ^ 2) ^ 2 := by
    have e1 : 2 / T = 2 * p ^ 8 := by rw [w435719]; ring
    have e2 : 1 / T * (6 * √(2 * T) + 1 / T) = 6 * (1 / T * √(2 * T)) + (1 / T) ^ 2 := by ring
    have w694113 : 36 / √T = 36 * (1 / √T) := by ring
    have w033666 : (1 / T) ^ 2 = (p ^ 8) ^ 2 := by rw [w435719]
    rw [e1, e2, w694113, w791868, w033666, w941848]
    nlinarith [pow_pos hp0 4, pow_pos hp0 8, pow_pos hp0 2, Real.sqrt_nonneg 2]
  have hr : √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) ≤ 18 * p ^ 2 := by
    calc _ ≤ √((18 * p ^ 2) ^ 2) := Real.sqrt_le_sqrt hinner
      _ = 18 * p ^ 2 := Real.sqrt_sq (by positivity)
  have w428469 : 14 / T = 14 * p ^ 8 := by rw [w435719]; ring
  have hpe : p ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hp2 : p ^ 2 ≤ p / 32 := by nlinarith
  nlinarith [pow_pos hp0 8]


theorem w514129 (T : ℝ) (hT : (10 : ℝ) ^ 5000 ≤ T) {δ : ℝ} (hδ : δ ≤ 6 / T) :
    2 / T + 2 * δ + √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + δ * (6 * √T))) ≤
      T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have hfin := w785592 T hT
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have w404670 : (0 : ℝ) < T := lt_of_lt_of_le one_pos w857782
  have w941848 : √T * √T = T := Real.mul_self_sqrt w404670.le
  have w234203 : 0 < √T := Real.sqrt_pos.2 w404670
  have w261080 : 6 / T * (6 * √T) = 36 / √T := by
    rw [div_mul_eq_mul_div, div_eq_div_iff w404670.ne' w234203.ne']
    linear_combination 36 * w941848
  have hm : δ * (6 * √T) ≤ 36 / √T := by
    rw [← w261080]
    exact mul_le_mul_of_nonneg_right hδ (by positivity)
  have hs : √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + δ * (6 * √T))) ≤
      √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) :=
    Real.sqrt_le_sqrt (by linarith)
  have w428469 : 2 / T + 2 * δ ≤ 14 / T := by
    rw [show 14 / T = 2 / T + 2 * (6 / T) by ring]
    linarith
  linarith

theorem w345026 {sc : w816080} {Q : ℕ} (hT : w841544 sc) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) :
    (100 : ℝ) ≤ sc.T ∧ 100 * sc.e * sc.T ≤ 1 / sc.T ∧ Real.log Q ≤ sc.T / 2 := by
  obtain ⟨w648977, -, w251178⟩ := hT
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w648977
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w879478 : (100 : ℝ) ≤ sc.T :=
    calc (100 : ℝ) ≤ 10 ^ 5000 := by
          calc (100 : ℝ) = 10 ^ 2 := by norm_num
            _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := w648977
  clear w648977
  refine ⟨w879478, ?_, ?_⟩
  · have w739633 : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
      rw [Real.rpow_neg w404670.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [w739633] at w251178
    have w099415 : (100 : ℝ) ≤ sc.T ^ 18 := le_trans w879478 (le_self_pow₀ w857782 (by norm_num))
    have w796932 : (0 : ℝ) < sc.T ^ 20 := by positivity
    have hmul : sc.e * sc.T ^ 20 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right w251178 w796932.le
      rwa [inv_mul_cancel₀ w796932.ne'] at this
    rw [le_div_iff₀ w404670]
    have : sc.T ^ 20 = sc.T ^ 18 * sc.T ^ 2 := by ring
    nlinarith [sc.w126749, pow_pos w404670 2, pow_pos w404670 18]
  · have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have hs := Real.mul_self_sqrt w404670.le
    have w344415 : (2 : ℝ) ≤ √sc.T := by
      rw [Real.le_sqrt (by norm_num) w404670.le]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right w344415 (Real.sqrt_nonneg sc.T)]

end w920300.w648824.w678941
