module
public import P.M20042

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w771498.w361931
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w665743 w920300.w771498


theorem w480170 (w809109 : ℕ) (c c₁ Θ T h η M N len ϖ o k t : ℝ)
    (hc₁ : (4 * w809109 + 20 : ℝ) ≤ c₁) (hc : (1000000 : ℝ) * w809109 + 1000000 * c₁ + 1000000 ≤ c)
    (hΘ : 10 ^ 9 ≤ Θ) (hT : 10 ^ 5000 ≤ T) (w731313 : Θ ^ c ≤ T) (w671688 : Θ ≤ T) (w112154 : T ≤ h)
    (w967419 : T ^ 30 ≤ h) (w458178 : 0 < η) (hη : η ≤ Θ ^ (-c)) (w116903 : 0 ≤ o) (ho : o ≤ Θ ^ (-(c / 243)))
    (hM : 2 ≤ M) (w595136 : 0 ≤ N) (hN : N ≤ 2 * Θ) (w308160 : 0 ≤ len) (hl : len ≤ N)
    (w532320 : 0 ≤ k) (hk : k ≤ 2 * ((Θ ^ 4) ^ w809109 * Θ ^ 20)) (w845218 : 0 ≤ ϖ) (hϖ : ϖ ≤ Θ ^ (-(c / 10)))
    (w846707 : 0 ≤ t) (ht : t ≤ 2 * h / Θ ^ (4 * w809109 + 10))
    (B : ℝ) (hB : B = 2 * h * Θ ^ 10 * (Θ ^ (-c₁) / 4 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + t +
      Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) + (2 * h * Θ ^ 10 + h) * T ^ (-(1 / 300 : ℝ)))
    (X : ℝ) (w660390 : X = (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) :
    0 ≤ M * (Θ ^ 4) ^ w809109 * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) ∧
    N * (M * (Θ ^ 4) ^ w809109 * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) + (len + 2) * X ≤
      h * M / (100 * Θ) ∧
    N * ((Θ ^ 4) ^ w809109 * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o) + len * o ≤ Θ ^ (-c₁) / 100 ∧
    o ≤ Θ ^ (-c₁) / 100 := by
  have w423507 : 0 < Θ := lt_of_lt_of_le (by norm_num) hΘ
  have w515283 : Θ ≠ 0 := w423507.ne'
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have w472762 : (10000 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w024314 : (360000 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (360000 : ℝ) ≤ 10 ^ 6) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have w767044 : 0 < h := lt_of_lt_of_le w404670 w112154
  have w420040 : (1 : ℝ) ≤ h := le_trans w857782 w112154
  have w916902 : (0 : ℝ) ≤ w809109 := Nat.cast_nonneg _
  have w646646 : 0 ≤ M := by linarith
  have w828807 : ∀ n : ℕ, Θ ^ n = Θ ^ (n : ℝ) := fun n => (Real.rpow_natCast Θ n).symm
  have mono : ∀ a b : ℝ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b hab => Real.rpow_le_rpow_of_exponent_le w650868 hab
  have hA : (Θ ^ 4) ^ w809109 = Θ ^ (4 * (w809109 : ℝ)) := by
    rw [← pow_mul, w828807, Nat.cast_mul, Nat.cast_ofNat]
  have w671926 : 0 ≤ (Θ ^ 4) ^ w809109 := by positivity
  have hP : (Θ ^ 4) ^ w809109 * Θ ^ 10 = Θ ^ (4 * (w809109 : ℝ) + 10) := by
    rw [hA, w828807 10, ← Real.rpow_add w423507]; norm_num
  have hu : Θ ^ (-10 : ℝ) = (Θ ^ 10)⁻¹ := by
    rw [Real.rpow_neg w423507.le, w828807 10]; norm_num
  have hu0 : 0 ≤ Θ ^ (-10 : ℝ) := Real.rpow_nonneg w423507.le _
  have w985149 : ∀ s y r : ℝ, 0 ≤ s → s ≤ Θ ^ y → 0 ≤ r → s ^ r ≤ Θ ^ (y * r) := by
    intro s y r hs hsy hr
    rw [Real.rpow_mul w423507.le]
    exact Real.rpow_le_rpow hs hsy hr
  have w055744 : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → Real.sqrt s ≤ Θ ^ (y * (1 / 2)) := by
    intro s y hs hsy
    rw [Real.sqrt_eq_rpow]
    exact w985149 s y _ hs hsy (by norm_num)
  have small : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → y ≤ -(4 * w809109 + 20) →
      Θ ^ (4 * (w809109 : ℝ) + 10) * s ≤ Θ ^ (-10 : ℝ) := by
    intro s y hs hsy hy
    calc Θ ^ (4 * (w809109 : ℝ) + 10) * s ≤ Θ ^ (4 * (w809109 : ℝ) + 10) * Θ ^ y :=
          mul_le_mul_of_nonneg_left hsy (Real.rpow_nonneg w423507.le _)
      _ = Θ ^ (4 * (w809109 : ℝ) + 10 + y) := (Real.rpow_add w423507 _ _).symm
      _ ≤ Θ ^ (-10 : ℝ) := mono _ _ (by linarith)
  have w652699 : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → y ≤ -(4 * w809109 + c₁ + 10) →
      (Θ ^ 4) ^ w809109 * s ≤ Θ ^ (-c₁ - 10) := by
    intro s y hs hsy hy
    rw [hA]
    calc Θ ^ (4 * (w809109 : ℝ)) * s ≤ Θ ^ (4 * (w809109 : ℝ)) * Θ ^ y :=
          mul_le_mul_of_nonneg_left hsy (Real.rpow_nonneg w423507.le _)
      _ = Θ ^ (4 * (w809109 : ℝ) + y) := (Real.rpow_add w423507 _ _).symm
      _ ≤ Θ ^ (-c₁ - 10) := mono _ _ (by linarith)
  have w848621 := w055744 ϖ _ w845218 hϖ
  have w428549 := w985149 η (-c) (1 / 4) w458178.le hη (by norm_num)
  have hso := w055744 o _ w116903 ho
  have hTs : T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-(c / 300)) := by
    have h1 : Θ ^ (c / 300) ≤ T ^ (1 / 300 : ℝ) := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg w423507.le c) w731313 (by norm_num : (0 : ℝ) ≤ 1 / 300)
      rwa [← Real.rpow_mul w423507.le, mul_one_div] at this
    rw [Real.rpow_neg w404670.le, Real.rpow_neg w423507.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos w423507 _) h1
  have w331296 : 0 ≤ T ^ (-(1 / 300 : ℝ)) := Real.rpow_nonneg w404670.le _
  have w747348 : (Θ ^ 4) ^ w809109 * Θ ^ 10 * Θ ^ (-c₁) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.rpow_nonneg w423507.le _) le_rfl (by linarith)
  have w583709 : (Θ ^ 4) ^ w809109 * Θ ^ 10 * Real.sqrt ϖ ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.sqrt_nonneg _) w848621 (by linarith only [hc, hc₁, w916902])
  have w462446 : (Θ ^ 4) ^ w809109 * Θ ^ 10 * η ^ (1 / 4 : ℝ) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.rpow_nonneg w458178.le _) w428549 (by linarith only [hc, hc₁, w916902])
  have w810668 : (Θ ^ 4) ^ w809109 * Θ ^ 10 * Real.sqrt o ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.sqrt_nonneg _) hso (by linarith)
  have w331617 : (Θ ^ 4) ^ w809109 * Θ ^ 10 * T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ w331296 hTs (by linarith)
  have w835393 : (Θ ^ 4) ^ w809109 * T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-10 : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ w331296) w331617
    exact le_mul_of_one_le_right w671926 (one_le_pow₀ w650868)
  have w623347 : (Θ ^ 4) ^ w809109 * t ≤ 2 * h * Θ ^ (-10 : ℝ) := by
    have e : Θ ^ (4 * w809109 + 10) = (Θ ^ 4) ^ w809109 * Θ ^ 10 := by ring
    have w346887 : (Θ ^ 4) ^ w809109 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ w515283)
    calc (Θ ^ 4) ^ w809109 * t ≤ (Θ ^ 4) ^ w809109 * (2 * h / Θ ^ (4 * w809109 + 10)) :=
          mul_le_mul_of_nonneg_left ht w671926
      _ = 2 * h * Θ ^ (-10 : ℝ) := by
          rw [e, hu]; field_simp
  have hQ : ((Θ ^ 4) ^ w809109) ^ 3 * Θ ^ 30 = Θ ^ (12 * (w809109 : ℝ) + 30) := by
    rw [show ((Θ ^ 4) ^ w809109) ^ 3 * Θ ^ 30 = Θ ^ (12 * w809109 + 30) by ring, w828807]; norm_num
  have w659561 : Θ ^ (12 * (w809109 : ℝ) + 30) * ϖ ≤ Θ ^ (-10 : ℝ) * Θ ^ (-10 : ℝ) := by
    rw [← Real.rpow_add w423507]
    calc Θ ^ (12 * (w809109 : ℝ) + 30) * ϖ ≤ Θ ^ (12 * (w809109 : ℝ) + 30) * Θ ^ (-(c / 10)) :=
          mul_le_mul_of_nonneg_left hϖ (Real.rpow_nonneg w423507.le _)
      _ = Θ ^ (12 * (w809109 : ℝ) + 30 + -(c / 10)) := (Real.rpow_add w423507 _ _).symm
      _ ≤ Θ ^ (-10 + -10 : ℝ) := mono _ _ (by linarith)
  have w355749 : (Θ ^ 4) ^ w809109 * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) ≤ 2 * h * Θ ^ (-10 : ℝ) := by
    have h2u : 0 ≤ 2 * h * Θ ^ (-10 : ℝ) := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) w767044.le) hu0
    have key : ((Θ ^ 4) ^ w809109) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ) ≤ (2 * h * Θ ^ (-10 : ℝ)) ^ 2 := by
      have e1 : ((Θ ^ 4) ^ w809109) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ) =
          2 * h ^ 2 * (((Θ ^ 4) ^ w809109) ^ 2 * Θ ^ 10 * k) * ϖ := by ring
      have e2 : ((Θ ^ 4) ^ w809109) ^ 2 * Θ ^ 10 * k ≤ 2 * Θ ^ (12 * (w809109 : ℝ) + 30) := by
        rw [← hQ]
        calc ((Θ ^ 4) ^ w809109) ^ 2 * Θ ^ 10 * k
            ≤ ((Θ ^ 4) ^ w809109) ^ 2 * Θ ^ 10 * (2 * ((Θ ^ 4) ^ w809109 * Θ ^ 20)) :=
              mul_le_mul_of_nonneg_left hk (by positivity)
          _ = 2 * (((Θ ^ 4) ^ w809109) ^ 3 * Θ ^ 30) := by ring
      rw [e1]
      calc 2 * h ^ 2 * (((Θ ^ 4) ^ w809109) ^ 2 * Θ ^ 10 * k) * ϖ
          ≤ 2 * h ^ 2 * (2 * Θ ^ (12 * (w809109 : ℝ) + 30)) * ϖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (by positivity)) w845218
        _ = 4 * h ^ 2 * (Θ ^ (12 * (w809109 : ℝ) + 30) * ϖ) := by ring
        _ ≤ 4 * h ^ 2 * (Θ ^ (-10 : ℝ) * Θ ^ (-10 : ℝ)) := mul_le_mul_of_nonneg_left w659561 (by positivity)
        _ = (2 * h * Θ ^ (-10 : ℝ)) ^ 2 := by ring
    calc (Θ ^ 4) ^ w809109 * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ)
        = Real.sqrt (((Θ ^ 4) ^ w809109) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq w671926]
      _ ≤ Real.sqrt ((2 * h * Θ ^ (-10 : ℝ)) ^ 2) := Real.sqrt_le_sqrt key
      _ = 2 * h * Θ ^ (-10 : ℝ) := Real.sqrt_sq h2u
  have hAB : (Θ ^ 4) ^ w809109 * B ≤ 14 * (h * Θ ^ (-10 : ℝ)) := by
    have e : (Θ ^ 4) ^ w809109 * B = h / 2 * ((Θ ^ 4) ^ w809109 * Θ ^ 10 * Θ ^ (-c₁)) +
        2 * h * ((Θ ^ 4) ^ w809109 * Θ ^ 10 * Real.sqrt ϖ) + 2 * h * ((Θ ^ 4) ^ w809109 * Θ ^ 10 * η ^ (1 / 4 : ℝ)) +
        2 * h * ((Θ ^ 4) ^ w809109 * Θ ^ 10 * Real.sqrt o) + (Θ ^ 4) ^ w809109 * t +
        (Θ ^ 4) ^ w809109 * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) +
        2 * h * ((Θ ^ 4) ^ w809109 * Θ ^ 10 * T ^ (-(1 / 300 : ℝ))) + h * ((Θ ^ 4) ^ w809109 * T ^ (-(1 / 300 : ℝ))) := by
      rw [hB]; ring
    rw [e]
    have t1 := mul_le_mul_of_nonneg_left w747348 w767044.le
    have t2 := mul_le_mul_of_nonneg_left w583709 w767044.le
    have w823203 := mul_le_mul_of_nonneg_left w462446 w767044.le
    have w748634 := mul_le_mul_of_nonneg_left w810668 w767044.le
    have w105799 := mul_le_mul_of_nonneg_left w331617 w767044.le
    have t8 := mul_le_mul_of_nonneg_left w835393 w767044.le
    have t9 : 0 ≤ h * Θ ^ (-10 : ℝ) := mul_nonneg w767044.le hu0
    linear_combination (1 / 2 : ℝ) * t1 + 2 * t2 + 2 * w823203 + 2 * w748634 + w623347 + w355749 + 2 * w105799 + t8 + (1 / 2 : ℝ) * t9
  have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt w767044.le
  have w555552 : 0 < Real.sqrt h := Real.sqrt_pos.mpr w767044
  have w570767 : Real.log h ≤ 2 * Real.sqrt h := by
    have e := Real.log_sqrt w767044.le
    have := Real.log_le_sub_one_of_pos w555552
    linarith
  have w345303 : Real.log ((h * T) ^ 3) ≤ 12 * Real.sqrt h := by
    rw [Real.log_pow]
    have h1 : Real.log (h * T) ≤ Real.log (h * h) :=
      Real.log_le_log (mul_pos w767044 w404670) (mul_le_mul_of_nonneg_left w112154 w767044.le)
    rw [Real.log_mul w767044.ne' w767044.ne'] at h1
    push_cast
    linarith
  have w823810 : 0 ≤ Real.log ((h * T) ^ 3) :=
    Real.log_nonneg (one_le_pow₀ (one_le_mul_of_one_le_of_one_le w420040 w857782))
  have w313106 : T ^ 15 ≤ Real.sqrt h := by
    calc T ^ 15 = Real.sqrt ((T ^ 15) ^ 2) := (Real.sqrt_sq (pow_nonneg w404670.le 15)).symm
      _ ≤ Real.sqrt h := Real.sqrt_le_sqrt (by
          have e : (T ^ 15) ^ 2 = T ^ 30 := by ring
          rw [e]; exact w967419)
  have hX : X ≤ h / (10000 * Θ ^ 2) / 3 := by
    rw [w660390, div_div, le_div_iff₀ (mul_pos (mul_pos (by norm_num) (pow_pos w423507 2)) (by norm_num))]
    have w155282 : Θ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ w423507.le w671688 2
    have w224057 : 0 ≤ (T ^ 2) ^ 6 := by positivity
    calc (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) * (10000 * Θ ^ 2 * 3)
        ≤ (T ^ 2) ^ 6 * (12 * Real.sqrt h) * (10000 * T ^ 2 * 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left w345303 w224057) (by linarith only [w155282]) (by positivity) (by positivity)
      _ = 360000 * T ^ 14 * Real.sqrt h := by ring
      _ ≤ T * T ^ 14 * Real.sqrt h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w024314 (pow_nonneg w404670.le _)) w555552.le
      _ = T ^ 15 * Real.sqrt h := by ring
      _ ≤ Real.sqrt h * Real.sqrt h := mul_le_mul_of_nonneg_right w313106 w555552.le
      _ = h := hsq
  have w966046 : 0 ≤ X := by rw [w660390]; exact mul_nonneg (by positivity) w823810
  have w573381 : Θ ^ (-10 : ℝ) ≤ 1 / (10000 * Θ ^ 2) := by
    rw [hu, one_div]
    apply inv_anti₀ (mul_pos (by norm_num) (pow_pos w423507 2))
    have w376869 : Θ ≤ Θ ^ 8 := le_self_pow₀ w650868 (by norm_num)
    calc 10000 * Θ ^ 2 ≤ Θ ^ 8 * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [w472762, w376869]) (by positivity)
      _ = Θ ^ 10 := by ring
  have w547309 : 0 ≤ h / (10000 * Θ ^ 2) := by positivity
  have w952557 : (Θ ^ 4) ^ w809109 * B ≤ 14 * (h / (10000 * Θ ^ 2)) := by
    have := mul_le_mul_of_nonneg_left w573381 w767044.le
    rw [mul_one_div] at this
    linarith only [this, hAB]
  have hB0 : 0 ≤ B := by
    rw [hB]
    have h2 : 0 ≤ 2 * h * Θ ^ 10 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) w767044.le) (by positivity)
    have s1 : 0 ≤ Θ ^ (-c₁) / 4 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o :=
      add_nonneg (add_nonneg (add_nonneg (div_nonneg (Real.rpow_nonneg w423507.le _) (by norm_num))
        (Real.sqrt_nonneg _)) (Real.rpow_nonneg w458178.le _)) (Real.sqrt_nonneg _)
    have s2 := Real.sqrt_nonneg (k * (2 * h * Θ ^ 10) * h * ϖ)
    have w410485 : 0 ≤ 2 * h * Θ ^ 10 + h := add_nonneg h2 w767044.le
    have w624511 : 0 ≤ (2 * h * Θ ^ 10 + h) * T ^ (-(1 / 300 : ℝ)) := mul_nonneg w410485 w331296
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg h2 s1) w846707) s2) w624511
  have hD0 : 0 ≤ M * (Θ ^ 4) ^ w809109 * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) :=
    add_nonneg (mul_nonneg (mul_nonneg w646646 w671926) hB0) (mul_nonneg (by positivity) w823810)
  have hw0 : 0 ≤ Θ ^ (-c₁ - 10) := Real.rpow_nonneg w423507.le _
  have g1 := w652699 _ _ (Real.sqrt_nonneg _) w848621 (by linarith)
  have g2 := w652699 _ _ (Real.rpow_nonneg w458178.le _) w428549 (by linarith)
  have w731638 := w652699 _ _ (Real.sqrt_nonneg _) hso (by linarith only [hc, hc₁, w916902])
  have w969539 : o ≤ Θ ^ (-c₁ - 10) := le_trans ho (mono _ _ (by linarith only [hc, hc₁, w916902]))
  have w450995 : Θ ^ (-c₁) = Θ ^ (-c₁ - 10) * Θ ^ 10 := by
    rw [w828807 10, ← Real.rpow_add w423507]; congr 1; push_cast; ring
  have w319785 : 1600 * Θ ≤ Θ ^ 10 := by
    calc 1600 * Θ ≤ Θ ^ 9 * Θ :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith only [w472762]) (le_self_pow₀ w650868 (by norm_num))) w423507.le
      _ = Θ ^ 10 := by ring
  have w672474 : 1600 * (Θ * Θ ^ (-c₁ - 10)) ≤ Θ ^ 10 * Θ ^ (-c₁ - 10) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right w319785 hw0
  have hw1 : Θ ^ (-c₁ - 10) ≤ Θ * Θ ^ (-c₁ - 10) := le_mul_of_one_le_left hw0 w650868
  refine ⟨hD0, ?_, ?_, ?_⟩
  · have hR : h * M / (100 * Θ) = 100 * (Θ * M * (h / (10000 * Θ ^ 2))) := by
      field_simp <;> ring
    rw [hR]
    have t1 : N * (M * ((Θ ^ 4) ^ w809109 * B)) ≤ 2 * Θ * (M * (14 * (h / (10000 * Θ ^ 2)))) :=
      mul_le_mul hN (mul_le_mul_of_nonneg_left w952557 w646646) (mul_nonneg w646646 (mul_nonneg w671926 hB0)) (mul_nonneg (by norm_num) w423507.le)
    have t2 : (200 * N + len + 2) * X ≤ 403 * Θ * (h / (10000 * Θ ^ 2) / 3) :=
      mul_le_mul (by linarith only [hN, hl, w472762]) hX w966046 (mul_nonneg (by norm_num) w423507.le)
    have w823203 : 2 * (Θ * (h / (10000 * Θ ^ 2))) ≤ Θ * M * (h / (10000 * Θ ^ 2)) := by
      have := mul_le_mul_of_nonneg_right hM (mul_nonneg w423507.le w547309)
      linarith only [this]
    have e : N * (M * (Θ ^ 4) ^ w809109 * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) + (len + 2) * X =
        N * (M * ((Θ ^ 4) ^ w809109 * B)) + (200 * N + len + 2) * X := by
      rw [w660390]; ring
    rw [e]
    have w748634 := mul_nonneg w423507.le w547309
    linarith only [t1, t2, w823203, w748634]
  · rw [w450995]
    have hI0 : 0 ≤ (Θ ^ 4) ^ w809109 * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o :=
      add_nonneg (mul_nonneg w671926 (by positivity)) (by linarith only [w116903])
    have hI : (Θ ^ 4) ^ w809109 * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o ≤ 7 * Θ ^ (-c₁ - 10) := by
      have e : (Θ ^ 4) ^ w809109 * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) =
          (Θ ^ 4) ^ w809109 * Real.sqrt ϖ + (Θ ^ 4) ^ w809109 * η ^ (1 / 4 : ℝ) + (Θ ^ 4) ^ w809109 * Real.sqrt o := by ring
      rw [e]; linarith only [g1, g2, w731638, w969539]
    have t1 := mul_le_mul hN hI hI0 (by linarith : (0 : ℝ) ≤ 2 * Θ)
    have t2 := mul_le_mul (le_trans hl hN) w969539 w116903 (by linarith : (0 : ℝ) ≤ 2 * Θ)
    linarith only [t1, t2, w672474]
  · rw [w450995]; linarith only [w969539, hw1, w672474, hw0]

theorem w392764 (w809109 : ℕ) (c₁ : ℝ) (hc₁ : (4 * w809109 + 20 : ℝ) ≤ c₁) (c : ℕ) (hc : 10 ^ 6 * (w809109 + ⌈c₁⌉₊ + 1) ≤ c)
    {Θ : ℝ} {sc : w816080} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] {e e' : ℕ → ℕ} {G : ℕ} {L : List ℕ}
    (F : w487459 w809109 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    0 ≤ w713965 w809109 sc h η (Fintype.card (Λ × Fin (m + 1))) (w320304 w809109 Θ) (Θ ^ 4) (w171419 h Θ) (Θ ^ (-c₁) / 4)
      (w325261 (w494796 sc G (w320304 w809109 Θ))) (v924429 w809109 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    (L.sum : ℝ) * w713965 w809109 sc h η (Fintype.card (Λ × Fin (m + 1))) (w320304 w809109 Θ) (Θ ^ 4) (w171419 h Θ) (Θ ^ (-c₁) / 4)
      (w325261 (w494796 sc G (w320304 w809109 Θ))) (v924429 w809109 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      ((L.length : ℝ) + 2) * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤
      h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / (100 * Θ) ∧
    (L.sum : ℝ) * ((Θ ^ 4) ^ w809109 * (Real.sqrt (w325261 (w494796 sc G (w320304 w809109 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) +
      4 * o₁ sc) + L.length * o₁ sc ≤ Θ ^ (-c₁) / 100 ∧
    o₁ sc ≤ Θ ^ (-c₁) / 100 := by
  have hcR : (1000000 : ℝ) * w809109 + 1000000 * c₁ + 1000000 ≤ c := by
    have h1 : ((10 ^ 6 * (w809109 + ⌈c₁⌉₊ + 1) : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
    push_cast at h1
    have h2 := Nat.le_ceil c₁
    norm_num at h1
    linarith
  have w105879 : 30 ≤ c := by
    have h := hc
    norm_num at h
    omega
  have w404670 : 0 ≤ sc.T := le_trans (by positivity) F.w487912
  have w116903 : 0 ≤ o₁ sc := by
    unfold o₁ w648824.v670591
    exact Real.rpow_nonneg w404670 _
  have w731313 : Θ ^ (c : ℝ) ≤ sc.T := by
    rw [Real.rpow_natCast]; exact F.w241964 c le_rfl
  have w671688 : Θ ≤ sc.T := by simpa using F.w241964 1 (by omega)
  have w112154 : sc.T ≤ h := by simpa using F.T_pow 1 (by omega)
  unfold w713965 w171419
  exact w480170 w809109 (c : ℝ) c₁ Θ sc.T h η (Fintype.card (Λ × Fin (m + 1)) : ℝ) (L.sum : ℝ)
    (L.length : ℝ) (w325261 (w494796 sc G (w320304 w809109 Θ))) (o₁ sc) (w320304 w809109 Θ : ℝ) (v924429 w809109 h Θ : ℝ) hc₁ hcR F.w076532 F.w487912
    w731313 w671688 w112154 (F.T_pow 30 w105879) F.w890138 F.w551512 w116903 F.w912930 F.w313133 (Nat.cast_nonneg _) F.w880545
    (Nat.cast_nonneg _) F.w417895 (Nat.cast_nonneg _) F.w470813 F.w230822 F.w288759 (NNReal.coe_nonneg _)
    F.w318159 _ rfl _ rfl

end w920300.w771498.w361931
