import P.M73269

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

section w246312

variable {κ : Type} [Field κ]

theorem w585987 {p q u v : κ[X]} {r : κ} (h : u * p + v * q = C r)
    (hr : r ≠ 0) : IsCoprime p q :=
  ⟨C r⁻¹ * u, C r⁻¹ * v, by
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ hr, C_1]⟩

theorem w133385 (a b c d e g : κ)
    (h : (a * g - c * d) ^ 2 - (a * e - b * d) * (b * g - c * e) ≠ 0) :
    IsCoprime (C a * X ^ 2 + C b * X + C c) (C d * X ^ 2 + C e * X + C g) := by
  have key : (C (a * d * e - b * d ^ 2) * X + C (-a * d * g + a * e ^ 2 - b * d * e + c * d ^ 2))
      * (C a * X ^ 2 + C b * X + C c) + (C (-a ^ 2 * e + a * b * d) * X
        + C (a ^ 2 * g - a * b * e - a * c * d + b ^ 2 * d)) * (C d * X ^ 2 + C e * X + C g)
      = C ((a * g - c * d) ^ 2 - (a * e - b * d) * (b * g - c * e)) := by
    simp only [map_add, map_sub, map_mul, map_neg, map_pow]
    ring
  exact w585987 key h

theorem w524205 (a b c : κ) (h : b ^ 2 - 4 * a * c ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).Separable := by
  have key : C (-4 * a) * (C a * X ^ 2 + C b * X + C c)
      + (C (2 * a) * X + C b) * derivative (C a * X ^ 2 + C b * X + C c)
      = C (b ^ 2 - 4 * a * c) := by
    rw [derivative_add, derivative_add, derivative_C_mul_X_sq, derivative_C_mul_X, derivative_C,
      add_zero]
    simp only [map_sub, map_mul, map_neg, map_pow, map_ofNat]
    ring
  exact w585987 key h

theorem w314913 (t : κ) : v220501 t =
    (C 4 * X ^ 2 + C (-4) * X + C 3) * (C (t + 1) * X ^ 2 + C (2 - 2 * t) * X + C t) *
      (C (t + 1) * X ^ 2 + C (-4 * t) * X + C (3 * t)) := by
  simp only [v220501, map_add, map_sub, map_mul, map_neg, map_ofNat, map_one]
  ring

theorem w879226 (t : κ) : v220501 t =
    C (4 * (t + 1) ^ 2) * X ^ 6 + C (-4 * (t + 1) * (7 * t - 1)) * X ^ 5
      + C (75 * t ^ 2 + 6 * t - 5) * X ^ 4 + C (-2 * (53 * t ^ 2 - 14 * t - 3)) * X ^ 3
      + C (4 * t * (22 * t - 9)) * X ^ 2 + C (-6 * t * (7 * t - 3)) * X + C (9 * t ^ 2) := by
  simp only [v220501, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one]
  ring

theorem w256046 (w911673 : (6 : κ) ≠ 0) : (2 : κ) ≠ 0 ∧ (3 : κ) ≠ 0 :=
  ⟨fun h => w911673 (by linear_combination 3 * h), fun h => w911673 (by linear_combination 2 * h)⟩

theorem w430951 (t : κ) (w911673 : (6 : κ) ≠ 0)
    (ht : t * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0) : v407544 2 (v220501 t) := by
  obtain ⟨h2, h3⟩ := w256046 w911673
  obtain ⟨⟨⟨w846707, w038255⟩, w098222⟩, w000344⟩ :
      ((t ≠ 0 ∧ t + 1 ≠ 0) ∧ 3 * t - 1 ≠ 0) ∧ t - 3 ≠ 0 := by
    simpa only [mul_ne_zero_iff] using ht
  have h4 : (4 : κ) ≠ 0 := by
    rw [show (4 : κ) = 2 ^ 2 by norm_num]; exact pow_ne_zero _ h2
  have w094685 : (C 4 * X ^ 2 + C (-4) * X + C 3 : κ[X]) ≠ 0 :=
    leadingCoeff_ne_zero.mp (by rw [leadingCoeff_quadratic h4]; exact h4)
  have w423175 : (C (t + 1) * X ^ 2 + C (2 - 2 * t) * X + C t : κ[X]) ≠ 0 :=
    leadingCoeff_ne_zero.mp (by rw [leadingCoeff_quadratic w038255]; exact w038255)
  have hq3 : (C (t + 1) * X ^ 2 + C (-4 * t) * X + C (3 * t) : κ[X]) ≠ 0 :=
    leadingCoeff_ne_zero.mp (by rw [leadingCoeff_quadratic w038255]; exact w038255)
  refine ⟨h2, ?_, ?_, ?_⟩
  · rw [w314913]
    refine ((w524205 _ _ _ ?_).mul
      (w524205 _ _ _ ?_)
      (w133385 _ _ _ _ _ _ ?_)).mul
      (w524205 _ _ _ ?_)
      ((w133385 _ _ _ _ _ _ ?_).mul_left
        (w133385 _ _ _ _ _ _ ?_))
    · exact fun h => pow_ne_zero 5 h2 (by linear_combination -h)
    · exact fun h => mul_ne_zero (pow_ne_zero 2 h2) w098222 (by linear_combination -h)
    · exact fun h => mul_ne_zero (pow_ne_zero 2 h3) (pow_ne_zero 2 w000344) (by linear_combination h)
    · exact fun h => mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) w846707) w000344 (by linear_combination h)
    · exact fun h => mul_ne_zero (pow_ne_zero 2 h3) (pow_ne_zero 2 w098222) (by linear_combination h)
    · exact fun h => mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) h3) w846707)
        (pow_ne_zero 2 w038255) (by linear_combination h)
  · rw [w314913, natDegree_mul (mul_ne_zero w094685 w423175) hq3,
      natDegree_mul w094685 w423175, natDegree_quadratic h4, natDegree_quadratic w038255,
      natDegree_quadratic w038255]
  · rw [w314913, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_quadratic h4,
      leadingCoeff_quadratic w038255, leadingCoeff_quadratic w038255]
    exact ⟨2 * (t + 1), by ring⟩

theorem w018486 (t x : κ) :
    (v220501 t).eval x =
      4 * t^2 * x^6 - 28 * t^2 * x^5 + 75 * t^2 * x^4 - 106 * t^2 * x^3 + 88 * t^2 * x^2
        - 42 * t^2 * x + 9 * t^2 + 8 * t * x^6 - 24 * t * x^5 + 6 * t * x^4 + 28 * t * x^3
        - 36 * t * x^2 + 18 * t * x + 4 * x^6 + 4 * x^5 - 5 * x^4 + 6 * x^3 ∧
    (derivative (v220501 t)).eval x =
      24 * t^2 * x^5 - 140 * t^2 * x^4 + 300 * t^2 * x^3 - 318 * t^2 * x^2 + 176 * t^2 * x
        - 42 * t^2 + 48 * t * x^5 - 120 * t * x^4 + 24 * t * x^3 + 84 * t * x^2 - 72 * t * x
        + 18 * t + 24 * x^5 + 20 * x^4 - 20 * x^3 + 18 * x^2 ∧
    (derivative (derivative (v220501 t))).eval x =
      120 * t^2 * x^4 - 560 * t^2 * x^3 + 900 * t^2 * x^2 - 636 * t^2 * x + 176 * t^2
        + 240 * t * x^4 - 480 * t * x^3 + 72 * t * x^2 + 168 * t * x - 72 * t + 120 * x^4
        + 80 * x^3 - 60 * x^2 + 36 * x := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [w879226, derivative_add, derivative_C_mul_X_pow,
      derivative_C_mul_X, derivative_C, eval_add, eval_mul, eval_C, eval_pow, eval_X, add_zero,
      Nat.cast_ofNat] <;> norm_num <;> ring

theorem w903938 (t x : κ) (w911673 : (6 : κ) ≠ 0)
    (h : ∀ i ≤ 2, (derivative^[i] (v220501 t)).eval x = 0) : t = 0 ∧ x = 0 := by
  obtain ⟨h2, h3⟩ := w256046 w911673
  obtain ⟨e0, e1, e2⟩ := w018486 t x
  have w085608 : (v220501 t).eval x = 0 := h 0 (by norm_num)
  have f1 : (derivative (v220501 t)).eval x = 0 := h 1 (by norm_num)
  have f2 : (derivative (derivative (v220501 t))).eval x = 0 := h 2 (by norm_num)
  rw [e0] at w085608
  rw [e1] at f1
  rw [e2] at f2
  have ht : (2 ^ 15 * 3 ^ 10 : κ) * t = 0 := by
    linear_combination
      (856341072 * t^4 * x^3 - 3247102188 * t^4 * x^2 + 3482480952 * t^4 * x - 109244106 * t^4
        - 16910481792 * t^3 * x^4 + 84791454496 * t^3 * x^3 - 136033934208 * t^3 * x^2
        + 80487811416 * t^3 * x - 21372796108 * t^3 - 30387849216 * t^2 * x^4
        + 47982308736 * t^2 * x^3 + 46538700424 * t^2 * x^2 - 49899388936 * t^2 * x
        + 20822572920 * t^2 - 10044253056 * t * x^4 - 29011224352 * t * x^3
        - 10162578720 * t * x^2 + 6370348104 * t * x - 8477592084 * t + 3433114368 * x^4
        + 6941580336 * x^3 + 1774735812 * x^2 + 227849328 * x + 1940626674) * w085608
      + (-142723512 * t^4 * x^4 + 707694462 * t^4 * x^3 - 1132503633 * t^4 * x^2
        + 197589564 * t^4 * x + 369943119 * t^4 + 2818413632 * t^3 * x^5 - 17420058320 * t^3 * x^4
        + 37403466264 * t^3 * x^3 - 37176363548 * t^3 * x^2 + 23989318064 * t^3 * x
        - 8189043495 * t^3 + 5064641536 * t^2 * x^5 - 10147915072 * t^2 * x^4
        - 9871467628 * t^2 * x^3 + 19982370130 * t^2 * x^2 - 21679680480 * t^2 * x
        + 10452176613 * t^2 + 1674042176 * t * x^5 + 5877125392 * t * x^4 + 1077742296 * t * x^3
        - 1361474892 * t * x^2 + 4923724320 * t * x - 2813340357 * t - 572185728 * x^5
        - 1252294344 * x^4 - 170730018 * x^3 - 218044521 * x^2 - 678710988 * x + 107495424) * f1
      + (93868227 * t^4 * x^2 - 187736454 * t^4 * x + 93868227 * t^4 - 936105444 * t^3 * x^2
        + 1563192702 * t^3 * x - 860710941 * t^3 + 2127064194 * t^2 * x^2 - 3361127058 * t^2 * x
        + 1914885549 * t^2 - 475960644 * t * x^2 + 1084650858 * t * x - 523462419 * t
        - 13942125 * x^2 - 53747712 * x) * f2
  have w846707 : t = 0 :=
    (mul_eq_zero.mp ht).resolve_left (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3))
  subst w846707
  have hx : (2 ^ 2 * 3 ^ 8 : κ) * x = 0 := by
    linear_combination (-35760 * x^2 - 58720 * x + 6840) * w085608
      + (5960 * x^3 + 10780 * x^2 - 2820 * x + 2430) * f1 + 729 * f2
  exact ⟨rfl, (mul_eq_zero.mp hx).resolve_left (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3))⟩

theorem w435954 (t : κ) (w911673 : (6 : κ) ≠ 0) :
    ∃ i ≤ 2, (derivative^[i] (reflect 6 (v220501 t))).eval 0 ≠ 0 := by
  obtain ⟨h2, -⟩ := w256046 w911673
  have key : ∀ i ≤ 6, (derivative^[i] (reflect 6 (v220501 t))).eval 0 =
      (i.factorial : κ) * (v220501 t).coeff (6 - i) := by
    intro i hi
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      coeff_reflect, revAt_le hi, nsmul_eq_mul]
  have w550517 : (v220501 t).coeff 6 = 4 * (t + 1) ^ 2 := by
    rw [w879226]
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have w905775 : (v220501 t).coeff 4 = 75 * t ^ 2 + 6 * t - 5 := by
    rw [w879226]
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  by_cases h1 : t + 1 = 0
  · refine ⟨2, le_refl _, ?_⟩
    rw [key 2 (by norm_num)]
    show ((Nat.factorial 2 : ℕ) : κ) * (v220501 t).coeff 4 ≠ 0
    rw [w905775, show t = -1 by linear_combination h1,
      show ((Nat.factorial 2 : ℕ) : κ) * (75 * (-1) ^ 2 + 6 * -1 - 5) = 2 ^ 7 by
        norm_num [Nat.factorial]]
    exact pow_ne_zero _ h2
  · refine ⟨0, by norm_num, ?_⟩
    rw [key 0 (by norm_num)]
    show ((Nat.factorial 0 : ℕ) : κ) * (v220501 t).coeff 6 ≠ 0
    rw [w550517, Nat.factorial_zero, Nat.cast_one, one_mul, show (4 : κ) = 2 ^ 2 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h1)

end w246312

theorem w355677 : w272473 := by
  intro κ _ t w911673
  exact ⟨w430951 t w911673, fun x hx => w903938 t x w911673 hx,
    w435954 t w911673⟩

end w439130.w705092.w113691
