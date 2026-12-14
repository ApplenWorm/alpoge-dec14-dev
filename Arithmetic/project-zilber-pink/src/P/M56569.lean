module
public import P.M08549

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w883580.Field.v690086.w020183

theorem w555045 {T β Y d w809109 : ℝ} {n R a cH aH w396367 w189078 c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β)
    (w110546 : 1 ≤ d) (hd : d ≤ T) (w336675 : 1 ≤ w809109) (w916902 : w809109 ≤ T) (hR1 : 1 ≤ R) (hR : (R : ℝ) ≤ T + 1)
    (hY : 1 ≤ Y) (w560400 : (β * T) ^ c ≤ Y) (hn : 1 ≤ n) (w981415 : (n : ℝ) * Real.log Y ≤ T)
    (ha : a = 20 * w189078 + 5) (w934672 : aH = a * cH) (w223204 : w396367 = aH + a + 200) (w190810 : 2 ≤ w189078)
    (hc : 20 * (aH + 2 * a) ≤ c) :
    ((R : ℝ) + 2) * d ≤ T ^ 20 ∧
    ((R : ℝ) + 1) * d * (T ^ a)⁻¹ + (T ^ (20 * w189078))⁻¹ / 2 ≤ 1 / 10 ∧
    60 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * w189078))⁻¹ ∧
    3600 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * w189078))⁻¹ ∧
    Real.log ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ≤ T ^ 20 ∧
    50 * w809109 * (((R : ℝ) + 1) * d) ^ 2 * T ^ 20 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ w396367 ∧
    (50 * w809109 * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ w396367 ∧
    16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T ≤ 1 ∧
    100 * d ^ 2 * (T ^ (20 * w189078))⁻¹ * √(T ^ 20) ≤ 1 / (4 * T) ∧
    (T ^ (20 * w189078))⁻¹ ≤ ((T ^ 20) ^ 2)⁻¹ := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have w337249 : ∀ k : ℕ, 0 < T ^ k := fun k => pow_pos w404670 k
  have w579870 : (0 : ℝ) ≤ d := by linarith
  have w944431 : (10000 : ℝ) ≤ T ^ 2 := by nlinarith [mul_le_mul hT hT (by norm_num) w404670.le]
  have ha0 : a ≠ 0 := by omega
  have w553500 : T ^ a = T ^ (20 * w189078) * T ^ 5 := by rw [ha, pow_add]
  have w400209 : (100 : ℝ) ≤ T ^ (20 * w189078) := hT.trans (le_self_pow₀ w857782 (by omega))
  have hP : ((R : ℝ) + 1) * d ≤ 2 * T ^ 2 := by
    calc ((R : ℝ) + 1) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd w579870 (by linarith)
      _ = 2 * T ^ 2 := by ring
  have hP0 : (0 : ℝ) ≤ ((R : ℝ) + 1) * d := mul_nonneg (by positivity) w579870
  have w460004 : 3600 * ((R : ℝ) + 1) * d ≤ T ^ 5 := by
    have h3 : (1000000 : ℝ) ≤ T ^ 3 := by nlinarith [mul_le_mul hT w944431 (by norm_num) w404670.le]
    calc 3600 * ((R : ℝ) + 1) * d = 3600 * (((R : ℝ) + 1) * d) := by ring
      _ ≤ 3600 * (2 * T ^ 2) := mul_le_mul_of_nonneg_left hP (by norm_num)
      _ = T ^ 2 * 7200 := by ring
      _ ≤ T ^ 2 * T ^ 3 := mul_le_mul_of_nonneg_left (by linarith) (w337249 2).le
      _ = T ^ 5 := by ring
  have h1 : ((R : ℝ) + 2) * d ≤ T ^ 20 := by
    calc ((R : ℝ) + 2) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd w579870 (by linarith)
      _ ≤ T * T * T := by
          nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ T by linarith) (mul_self_nonneg T)]
      _ = T ^ 3 := by ring
      _ ≤ T ^ 20 := pow_le_pow_right₀ w857782 (by norm_num)
  have h4 : 3600 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * w189078))⁻¹ := by
    rw [w553500, mul_inv]
    calc 3600 * ((R : ℝ) + 1) * d * ((T ^ (20 * w189078))⁻¹ * (T ^ 5)⁻¹)
        = 3600 * ((R : ℝ) + 1) * d / T ^ 5 * (T ^ (20 * w189078))⁻¹ := by ring
      _ ≤ 1 * (T ^ (20 * w189078))⁻¹ :=
          mul_le_mul_of_nonneg_right ((div_le_one (w337249 5)).2 w460004) (inv_nonneg.2 (w337249 _).le)
      _ = (T ^ (20 * w189078))⁻¹ := one_mul _
  have hX : 0 ≤ ((R : ℝ) + 1) * d * (T ^ a)⁻¹ := mul_nonneg hP0 (inv_nonneg.2 (w337249 a).le)
  have h3 : 60 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * w189078))⁻¹ := by linarith [h4, hX]
  have h2 : ((R : ℝ) + 1) * d * (T ^ a)⁻¹ + (T ^ (20 * w189078))⁻¹ / 2 ≤ 1 / 10 := by
    have hE : (T ^ (20 * w189078))⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) w400209
    linarith [h4, hX, hE]
  have w814361 : 0 < β := by linarith
  have w813904 : 1 ≤ β * T := one_le_mul_of_one_le_of_one_le hβ w857782
  have w300150 : 0 < β * T := by linarith
  have w231552 : T ≤ β * T := le_mul_of_one_le_left w404670.le hβ
  have w014993 : β * T ^ a ≤ (β * T) ^ a := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ ha0) (w337249 a).le
  have hG : (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
    calc (β * T ^ a) ^ (cH + 1) ≤ ((β * T) ^ a) ^ (cH + 1) :=
          pow_le_pow_left₀ (mul_nonneg w814361.le (w337249 a).le) w014993 _
      _ = (β * T) ^ (aH + a) := by rw [← pow_mul, w934672]; congr 1
  have w736210 : 0 < (β * T ^ a) ^ (cH + 1) := pow_pos (mul_pos w814361 (w337249 a)) _
  have h5 : Real.log ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ≤ T ^ 20 := by
    rw [div_inv_eq_mul]
    have hXY : (β * T ^ a) ^ (cH + 1) * T ^ a ≤ Y := by
      calc (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + a) * (β * T) ^ a :=
            mul_le_mul hG (pow_le_pow_left₀ w404670.le w231552 a) (w337249 a).le (pow_pos w300150 _).le
        _ = (β * T) ^ (aH + 2 * a) := by rw [← pow_add]; congr 1; ring
        _ ≤ (β * T) ^ c := pow_le_pow_right₀ w813904 (by omega)
        _ ≤ Y := w560400
    calc Real.log ((β * T ^ a) ^ (cH + 1) * T ^ a) ≤ Real.log Y :=
          Real.log_le_log (mul_pos w736210 (w337249 a)) hXY
      _ ≤ (n : ℝ) * Real.log Y := le_mul_of_one_le_left (Real.log_nonneg hY) (by exact_mod_cast hn)
      _ ≤ T := w981415
      _ ≤ T ^ 20 := le_self_pow₀ w857782 (by norm_num)
  have hQ : ∀ Q : ℝ, 0 ≤ Q → Q ≤ T ^ 200 → Q * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ w396367 := by
    intro Q w307765 hQ
    calc Q * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ 200 * (β * T) ^ (aH + a) :=
          mul_le_mul (hQ.trans (pow_le_pow_left₀ w404670.le w231552 200)) hG w736210.le (pow_pos w300150 _).le
      _ = (β * T) ^ w396367 := by rw [← pow_add, w223204]; congr 1; omega
  have hS : ∀ x : ℝ, 0 ≤ x → x ≤ 3 * T ^ 2 → 50 * w809109 * x ^ 2 * T ^ 20 ≤ T ^ 27 := by
    intro x hx0 hx
    have hx2 : x ^ 2 ≤ (3 * T ^ 2) ^ 2 := pow_le_pow_left₀ hx0 hx 2
    calc 50 * w809109 * x ^ 2 * T ^ 20 ≤ 50 * T * (3 * T ^ 2) ^ 2 * T ^ 20 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left w916902 (by norm_num)) hx2 (sq_nonneg x) (by linarith))
            (w337249 20).le
      _ = 450 * T ^ 25 := by ring
      _ ≤ T ^ 2 * T ^ 25 := mul_le_mul_of_nonneg_right (by linarith) (w337249 25).le
      _ = T ^ 27 := by ring
  have hB0 : ∀ x : ℝ, 0 ≤ 50 * w809109 * x ^ 2 * T ^ 20 := fun x =>
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg x)) (w337249 20).le
  have w911673 : 50 * w809109 * (((R : ℝ) + 1) * d) ^ 2 * T ^ 20 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ w396367 :=
    hQ _ (hB0 _) ((hS _ hP0 (by linarith)).trans (pow_le_pow_right₀ w857782 (by norm_num)))
  have h7 : (50 * w809109 * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 * (β * T ^ a) ^ (cH + 1) ≤
      (β * T) ^ w396367 := by
    refine hQ _ (sq_nonneg _) ?_
    calc (50 * w809109 * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 ≤ (T ^ 27) ^ 2 :=
          pow_le_pow_left₀ (hB0 _) (hS _ (by linarith) (by linarith)) 2
      _ = T ^ 54 := by ring
      _ ≤ T ^ 200 := pow_le_pow_right₀ w857782 (by norm_num)
  have w376869 : 16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T ≤ 1 := by
    have w528665 : (R : ℝ) * d ≤ 2 * T ^ 2 := by
      calc (R : ℝ) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd w579870 (by linarith)
        _ = 2 * T ^ 2 := by ring
    have hnum : 1600 * ((R : ℝ) * d) * T ^ 2 ≤ T ^ a := by
      calc 1600 * ((R : ℝ) * d) * T ^ 2 ≤ 1600 * (2 * T ^ 2) * T ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w528665 (by norm_num)) (w337249 2).le
        _ = 3200 * T ^ 4 := by ring
        _ ≤ T ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (w337249 4).le
        _ = T ^ 6 := by ring
        _ ≤ T ^ a := pow_le_pow_right₀ w857782 (by omega)
    calc 16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T = 1600 * ((R : ℝ) * d) * T ^ 2 / T ^ a := by
          ring
      _ ≤ 1 := (div_le_one (w337249 a)).2 hnum
  have w004267 : 100 * d ^ 2 * (T ^ (20 * w189078))⁻¹ * √(T ^ 20) ≤ 1 / (4 * T) := by
    have hs : √(T ^ 20) = T ^ 10 := by
      rw [show T ^ 20 = (T ^ 10) ^ 2 by ring]; exact Real.sqrt_sq (w337249 10).le
    have w469865 : d ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ w579870 hd 2
    have w341882 : T ^ 15 ≤ T ^ (20 * w189078) := pow_le_pow_right₀ w857782 (by omega)
    rw [hs]
    calc 100 * d ^ 2 * (T ^ (20 * w189078))⁻¹ * T ^ 10 = 100 * d ^ 2 * T ^ 10 / T ^ (20 * w189078) := by ring
      _ ≤ 1 / (4 * T) := by
        rw [div_le_div_iff₀ (w337249 _) (by linarith)]
        calc 100 * d ^ 2 * T ^ 10 * (4 * T) = 400 * (d ^ 2 * T ^ 11) := by ring
          _ ≤ 400 * (T ^ 2 * T ^ 11) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w469865 (w337249 11).le) (by norm_num)
          _ = 400 * T ^ 13 := by ring
          _ ≤ T ^ 2 * T ^ 13 := mul_le_mul_of_nonneg_right (by linarith) (w337249 13).le
          _ = T ^ 15 := by ring
          _ ≤ 1 * T ^ (20 * w189078) := by rw [one_mul]; exact w341882
  have w754179 : (T ^ (20 * w189078))⁻¹ ≤ ((T ^ 20) ^ 2)⁻¹ := by
    rw [← pow_mul]; exact inv_anti₀ (w337249 _) (pow_le_pow_right₀ w857782 (by omega))
  exact ⟨h1, h2, h3, h4, h5, w911673, h7, w376869, w004267, w754179⟩

end w883580.Field.v690086.w020183
