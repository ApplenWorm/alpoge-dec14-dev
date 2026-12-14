module

public import P.M35235

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w953319

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w622029 (a : ℝ) (ha : 0 ≤ a) (cH d K₀ : ℕ) (hd : 1 ≤ d) (w896681 B : ℝ) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ (lo Y w809109 q : ℝ) (q₀ : ℕ), 1 ≤ lo → lo ≤ Y → Real.log Y ≤ B * Real.log x → w809109 ^ 10 ≤ Real.log x →
      x ^ 2 ≤ Real.log q → 0 < q → x ^ w552118 a cH ≤ q₀ → (q₀ : ℝ) ≤ 2 * x ^ w552118 a cH →
      w808377 d q₀ x a ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) ∧ 100 ≤ w808377 d q₀ x a ∧
      x ≤ w808377 d q₀ x a ∧ w809109 ^ 10 ≤ w808377 d q₀ x a ∧ Real.log lo ≤ Real.sqrt (w808377 d q₀ x a) ∧
      Real.log Y ≤ Real.sqrt (w808377 d q₀ x a) ∧ 10 * |w896681| * max w809109 1 ≤ w808377 d q₀ x a ∧ (K₀ : ℝ) < q₀ ∧
      x ≤ q₀ ∧ (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ w808377 d q₀ x a ∧ ((q₀ : ℝ) ^ 2) ^ d ≤ w808377 d q₀ x a ∧
      (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ w808377 d q₀ x a ∧ Real.log ((q₀ : ℝ) ^ 2) ≤ w808377 d q₀ x a ∧
      (q₀ : ℝ) ^ ⌈x⌉₊ * lo ^ 3 ≤ q := by
  set C := w552118 a cH with w517777
  have w969312 : 80 ≤ C := by
    have h0 : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    simp only [w517777, w552118]
    linarith
  have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  have hB0 := abs_nonneg B
  have hc0 := abs_nonneg w896681
  set T : ℝ := 4 * |B| + 50 * |w896681| + 4 * C + K₀ + 10 with hT
  refine ⟨T ^ 4, fun x hx lo Y w809109 q q₀ hlo w726002 hY w916902 w423175 hq w697412 w128369 => ?_⟩
  have w957931 : 10 ≤ T := by linarith
  have w414016 : T ≤ T ^ 4 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w318454 : T ≤ x := le_trans w414016 hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have w715732 : (100 : ℝ) ≤ x := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) w957931 4
    norm_num at h
    linarith
  set t : ℝ := x ^ ((1 : ℝ) / 4) with ht
  have w846707 : 0 ≤ t := Real.rpow_nonneg hx0.le _
  have w404545 : t ^ 4 = x := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have w421401 : T ≤ t := by
    have h4 : T ^ 4 ≤ t ^ 4 := by rw [w404545]; exact hx
    exact le_of_pow_le_pow_left₀ (by norm_num) w846707 h4
  have w122504 : 10 ≤ t := le_trans w957931 w421401
  have w922451 : Real.log x ≤ 4 * t := by
    rw [← w404545, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < t)
    push_cast
    linarith
  have w792959 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have w268390 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  have w877602 : Real.sqrt x = t ^ 2 := by
    rw [← w404545, show t ^ 4 = (t ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hxC : x ≤ x ^ C := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ C := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hxq : x ≤ (q₀ : ℝ) := le_trans hxC w697412
  have w094685 : (1 : ℝ) ≤ q₀ := by linarith
  have w801041 : (2 : ℝ) ≤ q₀ := by linarith
  have w975906 : (0 : ℝ) < q₀ := by linarith
  have w060408 : 0 ≤ x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have hxa : 1 ≤ x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have w322756 : x ≤ x ^ (4 * (a + 30)) := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have w645993 : (1 : ℝ) ≤ (q₀ : ℝ) ^ (10 * d) := one_le_pow₀ w094685
  have w512847 : w808377 d q₀ x a = (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30)) := rfl
  have w859824 : x ≤ w808377 d q₀ x a :=
    le_trans w322756 (by rw [w512847]; exact le_mul_of_one_le_left w060408 w645993)
  have w774880 : (q₀ : ℝ) ^ (10 * d) ≤ w808377 d q₀ x a := by
    rw [w512847]; exact le_mul_of_one_le_right (by positivity) hxa
  have w862527 : t ^ 2 ≤ Real.sqrt (w808377 d q₀ x a) := by
    rw [← w877602]; exact Real.sqrt_le_sqrt w859824
  have hBt : 4 * |B| ≤ t := by linarith
  have w406254 : B * Real.log x ≤ t ^ 2 := by
    have h1 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) w792959
    have h2 : |B| * Real.log x ≤ |B| * (4 * t) := mul_le_mul_of_nonneg_left w922451 hB0
    have h3 : 4 * |B| * t ≤ t * t := mul_le_mul_of_nonneg_right hBt w846707
    linarith
  have w741047 : Real.log lo ≤ Real.log Y := Real.log_le_log (by linarith) w726002
  have w971163 : 0 ≤ Real.log lo := Real.log_nonneg hlo
  have hE : w808377 d q₀ x a ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) := by
    have w374593 : (q₀ : ℝ) ^ (10 * d) ≤ (2 * x ^ C) ^ (10 * d) := pow_le_pow_left₀ w975906.le w128369 _
    have w951793 : (2 * x ^ C) ^ (10 * d) ≤ x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) := by
      rw [mul_pow, Real.rpow_natCast, Real.rpow_mul hx0.le, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _)
        (pow_nonneg (Real.rpow_nonneg hx0.le C) _)
    have hsum : x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) * x ^ (4 * (a + 30))
        = x ^ (((10 * d : ℕ) : ℝ) + C * ((10 * d : ℕ) : ℝ) + 4 * (a + 30)) := by
      rw [Real.rpow_add hx0, Real.rpow_add hx0]
    have w354342 : ((10 * d : ℕ) : ℝ) + C * ((10 * d : ℕ) : ℝ) + 4 * (a + 30)
        ≤ 40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31)) := by
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have h1 : 0 ≤ (d : ℝ) * ((a + 12) * cH) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
      have h2 : 0 ≤ ((d : ℝ) - 1) * a := mul_nonneg (by linarith) ha
      simp only [w517777, w552118]
      push_cast
      linarith
    calc w808377 d q₀ x a = (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30)) := rfl
      _ ≤ (2 * x ^ C) ^ (10 * d) * x ^ (4 * (a + 30)) := mul_le_mul_of_nonneg_right w374593 w060408
      _ ≤ x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) * x ^ (4 * (a + 30)) :=
          mul_le_mul_of_nonneg_right w951793 w060408
      _ = _ := hsum
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 w354342
  have w410505 : 10 * |w896681| * max w809109 1 ≤ w808377 d q₀ x a := by
    have hm : max w809109 1 ≤ 1 + 4 * t := by
      rcases le_or_gt w809109 1 with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h.le]
        have : w809109 ≤ w809109 ^ 10 := by
          calc w809109 = w809109 ^ 1 := (pow_one _).symm
            _ ≤ w809109 ^ 10 := pow_le_pow_right₀ h.le (by norm_num)
        linarith
    have hct : 50 * |w896681| ≤ t := by linarith
    have h1 : 10 * |w896681| * max w809109 1 ≤ 10 * |w896681| * (1 + 4 * t) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    have h2 : |w896681| * 1 ≤ |w896681| * t := mul_le_mul_of_nonneg_left (by linarith) hc0
    have h3 : 50 * |w896681| * t ≤ t * t := mul_le_mul_of_nonneg_right hct w846707
    have h4 : t * t ≤ x := by
      rw [← w404545]
      have h5 : (1 : ℝ) ≤ t * t := by nlinarith only [w122504]
      have w911673 := mul_le_mul_of_nonneg_left h5 (mul_nonneg w846707 w846707)
      linarith
    linarith
  have hlast : (q₀ : ℝ) ^ ⌈x⌉₊ * lo ^ 3 ≤ q := by
    have w511883 : 0 < lo := by linarith
    have w671926 : 0 < (q₀ : ℝ) ^ ⌈x⌉₊ := pow_pos w975906 _
    have w262360 : 0 < lo ^ 3 := pow_pos w511883 3
    rw [← Real.log_le_log_iff (mul_pos w671926 w262360) hq, Real.log_mul w671926.ne' w262360.ne', Real.log_pow,
      Real.log_pow]
    have hn : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0.le).le
    have hlq : Real.log q₀ ≤ 1 + C * (4 * t) := by
      have h1 : Real.log q₀ ≤ Real.log (2 * x ^ C) := Real.log_le_log w975906 w128369
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 C).ne', Real.log_rpow hx0] at h1
      have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      have h3 : C * Real.log x ≤ C * (4 * t) := mul_le_mul_of_nonneg_left w922451 (by linarith)
      linarith
    have w881253 : 0 ≤ Real.log q₀ := Real.log_nonneg w094685
    have w888618 : Real.log lo ≤ t ^ 2 := by linarith
    have w039145 : 1 + C * (4 * t) ≤ t ^ 2 := by
      have h4 : 4 * C + 10 ≤ t := by linarith
      have h5 : (4 * C + 10) * t ≤ t * t := mul_le_mul_of_nonneg_right h4 w846707
      linarith
    have hA : (⌈x⌉₊ : ℝ) * Real.log q₀ ≤ (x + 1) * t ^ 2 := by
      calc (⌈x⌉₊ : ℝ) * Real.log q₀ ≤ (x + 1) * Real.log q₀ := mul_le_mul_of_nonneg_right hn w881253
        _ ≤ (x + 1) * t ^ 2 := by
          have hlt : Real.log (q₀ : ℝ) ≤ t ^ 2 := by linarith
          have w132172 : (0 : ℝ) ≤ x + 1 := by linarith
          exact mul_le_mul_of_nonneg_left hlt w132172
    have hfin : (x + 1) * t ^ 2 + 3 * t ^ 2 ≤ x ^ 2 := by
      rw [← w404545]
      have hs0 : (0 : ℝ) ≤ t ^ 2 := by positivity
      have hs : (100 : ℝ) ≤ t ^ 2 := by nlinarith only [w122504]
      have e1 : 4 * t ^ 2 ≤ t ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hs0
      have e2 : t ^ 2 * t ^ 2 ≤ t ^ 2 * t ^ 2 * t ^ 2 := by
        have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ t ^ 2) (mul_nonneg hs0 hs0)
        linarith
      have w694113 : 2 * (t ^ 2 * t ^ 2 * t ^ 2) ≤ t ^ 2 * (t ^ 2 * t ^ 2 * t ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hs0 hs0) hs0)
      linarith
    push_cast
    linarith
  have w754179 : (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ w808377 d q₀ x a := by
    rw [w512847]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w094685 (by omega)) w060408
  have w206190 : ((q₀ : ℝ) ^ 2) ^ d ≤ w808377 d q₀ x a := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ w094685 (by omega)) w774880
  have h12 : (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ w808377 d q₀ x a := by
    have hdn : d < 2 ^ d := by first | exact Nat.lt_two_pow_self | exact Nat.w986511 d
    have w469865 : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hdn.le
    calc (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ (q₀ : ℝ) ^ d * (q₀ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans w469865 (pow_le_pow_left₀ (by norm_num) w801041 d)) (by positivity)
      _ = (q₀ : ℝ) ^ (d + 2) := by ring
      _ ≤ (q₀ : ℝ) ^ (10 * d) := pow_le_pow_right₀ w094685 (by omega)
      _ ≤ w808377 d q₀ x a := w774880
  have h13 : Real.log ((q₀ : ℝ) ^ 2) ≤ w808377 d q₀ x a := by
    have h1 := Real.log_le_sub_one_of_pos (pow_pos w975906 2)
    have h2 : (q₀ : ℝ) ^ 2 ≤ (q₀ : ℝ) ^ (10 * d) := pow_le_pow_right₀ w094685 (by omega)
    linarith
  refine ⟨hE, by linarith, w859824, by linarith, by linarith, by linarith, w410505, by linarith, hxq, w754179, w206190,
    h12, h13, hlast⟩

end w920300.w953319
