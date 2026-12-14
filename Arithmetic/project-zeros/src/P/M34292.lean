module

public import P.M59044

@[expose] public section

noncomputable section

namespace w920300.w535383.w808971


theorem w366656 {x K p r : ℝ} (hx : 1 ≤ x) (hK0 : 0 ≤ K) (hK : K ≤ x) (hpr : p + 2 ≤ r) :
    K * (x * x ^ p) ≤ x ^ r := by
  have hx0 : 0 < x := by linarith
  have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx0.le _
  calc K * (x * x ^ p) ≤ x * (x * x ^ p) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = x ^ (p + 2) := by rw [Real.rpow_add hx0, Real.rpow_two]; ring
    _ ≤ x ^ r := Real.rpow_le_rpow_of_exponent_le hx hpr

theorem w443157 {x p Z : ℝ} (hx : 1 ≤ x) (hp : 0 ≤ p) (w512847 : x ^ p ≤ Z) (k : ℕ) :
    x ^ (p * k) ≤ Z ^ k := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_mul_natCast hx0.le]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) w512847 k

theorem w505188 {τ T s : ℝ} (w551961 : 0 ≤ τ) (hs0 : 0 < s) (hs1 : s ≤ 1 / 100) (w941848 : s * T = 1)
    (hτ : τ ≤ s ^ 8) : w883580.w176568 (2 * τ) T ≤ 4 * s ^ 2 := by
  have w592849 : s ^ 8 ≤ s := pow_le_of_le_one hs0.le (by linarith) (by norm_num)
  have h12 : 2 * τ ≤ 1 / 2 := by nlinarith [pow_pos hs0 8]
  have h4 : 2 * τ ≤ (2 * s ^ 2) ^ 4 := by nlinarith [pow_pos hs0 8]
  have w376869 : s ^ 8 * T = s ^ 7 := by
    calc s ^ 8 * T = s ^ 7 * (s * T) := by ring
      _ = s ^ 7 := by rw [w941848, mul_one]
  have w404670 : 0 ≤ T := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  have w388520 : s ^ 7 ≤ s ^ 4 := pow_le_pow_of_le_one hs0.le (by linarith) (by norm_num)
  have h2 : 2 * τ * T ≤ (2 * s ^ 2) ^ 2 := by
    have : τ * T ≤ s ^ 8 * T := mul_le_mul_of_nonneg_right hτ w404670
    nlinarith [pow_pos hs0 4]
  have := w883580.Field.w273069.w482231 (by linarith) (by positivity) h12 h4 h2
  linarith

theorem v351515 {x a k d : ℝ} (hx1 : 1 ≤ x) (ha : 0 ≤ a) (hk : 0 ≤ k) (w579870 : 0 ≤ d) (hdx : 8 * d ≤ x) :
    2 * (d * (x ^ ((a + 12) * k) + 2)) ≤ x ^ ((a + 12) * (k + 1)) := by
  have hx0 : 0 < x := by linarith
  have w488907 : 1 ≤ x ^ ((a + 12) * k) := Real.one_le_rpow hx1 (mul_nonneg (by linarith) hk)
  have hsplit : x ^ ((a + 12) * (k + 1)) = x ^ ((a + 12) * k) * x ^ (a + 12) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hxa : x ≤ x ^ (a + 12) := by
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  rw [hsplit]
  have w526816 : 0 ≤ x ^ ((a + 12) * k) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hxa w526816, mul_nonneg (sub_nonneg.2 hdx) w526816,
    mul_nonneg w579870 (sub_nonneg.2 w488907), mul_nonneg w579870 w526816]

theorem w266498 {x a d D f eT s : ℝ} (hx : 200000 ≤ x) (ha : 0 ≤ a) (hd : d ≤ x) (hD0 : 0 ≤ D) (hD : D ≤ x)
    (w029106 : 0 ≤ f) (hf : f ≤ 4 * s ^ 2) (w251178 : eT ≤ s ^ 2) (w344415 : s ^ 2 ≤ x ^ (-(8 * a + 240))) :
    20 * d * x ^ (-(20 * (a + 12))) + (D * (1000 * x ^ (-(20 * (a + 12))) + 1000 * f) + eT) ≤
      x ^ (-(2 * a + 20)) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have he₀ : 0 ≤ x ^ (-(20 * (a + 12))) := Real.rpow_nonneg hx0.le _
  have w660186 : 1000 * x ^ (-(20 * (a + 12))) + 1000 * f ≤
      1000 * x ^ (-(20 * (a + 12))) + 4000 * x ^ (-(8 * a + 240)) := by linarith
  have hD' := mul_le_mul hD w660186 (by linarith) hx0.le
  have hsx : s ^ 2 ≤ x * x ^ (-(8 * a + 240)) :=
    w344415.trans (le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) hx1)
  have w739633 : d * x ^ (-(20 * (a + 12))) ≤ x * x ^ (-(20 * (a + 12))) := mul_le_mul_of_nonneg_right hd he₀
  have t1 := w366656 hx1 (K := 2040) (p := -(20 * (a + 12))) (r := -(2 * a + 20)) (by norm_num)
    (by linarith) (by linarith)
  have t2 := w366656 hx1 (K := 8002) (p := -(8 * a + 240)) (r := -(2 * a + 20)) (by norm_num)
    (by linarith) (by linarith)
  linarith

theorem v050269 {x a d h w809109 R₀ Z : ℝ} (hx1 : 1 ≤ x) (ha : 0 ≤ a) (w110546 : 1 ≤ d) (hdx : 8 * d ≤ x)
    (w610489 : 100 ≤ Z) (hh : Z ^ 100 ≤ h) (w859824 : x ≤ Z) (w628739 : 0 ≤ w809109) (w208064 : w809109 ≤ Z) (w488907 : 1 ≤ R₀)
    (w692529 : R₀ ≤ Z) (w169846 : x ^ (10 * a + 70) ≤ Z ^ 3) (w460004 : x ^ (20 * (a + 12)) ≤ Z ^ 5) :
    d * (h * x ^ (-(10 * a + 79))) + w809109 * d * (d * (R₀ + 2)) * Real.log (2 * (d * (R₀ + 2)) / x ^ (-(20 * (a + 12))))
      ≤ h * x ^ (-(10 * a + 70)) := by
  have hx0 : 0 < x := by linarith
  have w081952 : 1 ≤ Z := by linarith
  have w420040 : 1 ≤ h := (one_le_pow₀ w081952).trans hh
  have w961853 : 0 < x ^ (-(10 * a + 70)) := Real.rpow_pos_of_pos hx0 _
  have w742092 : x ^ (-(10 * a + 79)) = x ^ (-(10 * a + 70)) * x ^ (-9 : ℝ) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have w251914 : d * x ^ (-9 : ℝ) ≤ 1 / 2 := by
    have h1 : x ^ (-9 : ℝ) ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have h2 : d * x⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hx0]; linarith
    calc d * x ^ (-9 : ℝ) ≤ d * x⁻¹ := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ 1 / 2 := h2
  have w527667 : 0 ≤ h * x ^ (-(10 * a + 70)) := mul_nonneg (by linarith) w961853.le
  have w679396 : d * (h * x ^ (-(10 * a + 79))) ≤ h * x ^ (-(10 * a + 70)) / 2 := by
    rw [w742092]
    calc d * (h * (x ^ (-(10 * a + 70)) * x ^ (-9 : ℝ)))
        = h * x ^ (-(10 * a + 70)) * (d * x ^ (-9 : ℝ)) := by ring
      _ ≤ h * x ^ (-(10 * a + 70)) * (1 / 2) := mul_le_mul_of_nonneg_left w251914 w527667
      _ = h * x ^ (-(10 * a + 70)) / 2 := by ring
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = d * (R₀ + 2) := ⟨_, rfl⟩
  rw [← hS]
  have w522437 : d ≤ Z := by linarith
  have w578794 : S ≤ 3 * Z ^ 2 := by
    rw [hS]
    calc d * (R₀ + 2) ≤ Z * (3 * Z) :=
          mul_le_mul w522437 (by linarith) (by linarith) (by linarith)
      _ = 3 * Z ^ 2 := by ring
  have hS1 : 1 ≤ S := by rw [hS]; nlinarith
  have hy : 2 * S / x ^ (-(20 * (a + 12))) = 2 * S * x ^ (20 * (a + 12)) := by
    rw [Real.rpow_neg hx0.le, div_inv_eq_mul]
  have hP0 : 1 ≤ x ^ (20 * (a + 12)) := Real.one_le_rpow hx1 (by linarith)
  have hy1 : 1 ≤ 2 * S * x ^ (20 * (a + 12)) := by nlinarith
  have w823810 : 0 ≤ Real.log (2 * S / x ^ (-(20 * (a + 12)))) := by rw [hy]; exact Real.log_nonneg hy1
  have w985095 : Real.log (2 * S / x ^ (-(20 * (a + 12)))) ≤ 6 * Z ^ 7 := by
    rw [hy]
    refine (Real.log_le_sub_one_of_pos (by linarith)).trans ?_
    have h1 : 2 * S * x ^ (20 * (a + 12)) ≤ (6 * Z ^ 2) * Z ^ 5 :=
      mul_le_mul (by linarith) w460004 (by linarith) (by positivity)
    have h2 : (6 * Z ^ 2) * Z ^ 5 = 6 * Z ^ 7 := by ring
    linarith
  have w671254 : w809109 * d * S * Real.log (2 * S / x ^ (-(20 * (a + 12)))) ≤ 18 * Z ^ 11 := by
    have h1 : w809109 * d ≤ Z * Z := mul_le_mul w208064 w522437 (by linarith) (by linarith)
    have h2 : w809109 * d * S ≤ Z * Z * (3 * Z ^ 2) := mul_le_mul h1 w578794 (by linarith) (by positivity)
    have h3 := mul_le_mul h2 w985095 w823810 (by positivity)
    have h4 : Z * Z * (3 * Z ^ 2) * (6 * Z ^ 7) = 18 * Z ^ 11 := by ring
    linarith
  have w334929 : (Z ^ 3)⁻¹ ≤ x ^ (-(10 * a + 70)) := by
    rw [Real.rpow_neg hx0.le]; exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) w169846
  have w913487 : Z ^ 97 ≤ h * x ^ (-(10 * a + 70)) := by
    have h1 : Z ^ 97 = Z ^ 100 * (Z ^ 3)⁻¹ := by
      rw [show (100 : ℕ) = 97 + 3 from rfl, pow_add, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    rw [h1]
    exact mul_le_mul hh w334929 (by positivity) (by linarith)
  have w859713 : 36 * Z ^ 11 ≤ Z ^ 97 := by
    have h1 : 36 ≤ Z ^ 86 := by
      have := le_self_pow₀ w081952 (show (86 : ℕ) ≠ 0 by norm_num); linarith
    have h2 : Z ^ 97 = Z ^ 11 * Z ^ 86 := by rw [← pow_add]
    rw [h2]; nlinarith [pow_pos (show (0 : ℝ) < Z by linarith) 11]
  linarith

end w920300.w535383.w808971
