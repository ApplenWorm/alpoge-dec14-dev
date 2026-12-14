module

public import P.M71969

@[expose] public section

noncomputable section

namespace w920300

theorem w996573 {θ Z : ℝ} {m : ℕ} (w512847 : 0 ≤ Z) (w965683 : 0 ≤ θ)
    (hθ : θ ≤ Real.exp (Z ^ m)) : Real.log (1 + θ) ≤ 1 + Z ^ m := by
  have he : 1 ≤ Real.exp (Z ^ m) := Real.one_le_exp (pow_nonneg w512847 m)
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  calc Real.log (1 + θ) ≤ Real.log (2 * Real.exp (Z ^ m)) :=
        Real.log_le_log (by linarith) (by linarith)
    _ = Real.log 2 + Z ^ m := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ 1 + Z ^ m := by linarith

theorem w180385 {h : ℝ} (hh : 1 ≤ h) : Real.log h ^ 2 ≤ 16 * Real.sqrt h := by
  have h0 : 0 ≤ h := by linarith
  set r := Real.sqrt (Real.sqrt h) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))
  have w367731 : r ^ 2 = Real.sqrt h := Real.sq_sqrt (Real.sqrt_nonneg h)
  have w807921 : r ^ 4 = h := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, w367731, Real.sq_sqrt h0]
  have w463900 : Real.log h = 4 * Real.log r := by
    rw [← w807921, Real.log_pow]; norm_num
  have hlr : Real.log r ≤ r := by
    have := Real.log_le_sub_one_of_pos hr0; linarith
  have w308160 : 0 ≤ Real.log h := Real.log_nonneg hh
  have w673743 : 0 ≤ Real.log r := by linarith
  calc Real.log h ^ 2 = 16 * Real.log r ^ 2 := by rw [w463900]; ring
    _ ≤ 16 * r ^ 2 := by gcongr
    _ = 16 * Real.sqrt h := by rw [w367731]

theorem w247988 (C Z h θ x s w809109 : ℝ) (m : ℕ) (w512847 : 100 ≤ Z) (w858106 : 6000 * |C| + 2 ≤ Z) (hx : 1 ≤ x)
    (w859824 : x ≤ Z) (w965683 : 0 ≤ θ) (hθ : θ ≤ Real.exp (Z ^ m)) (w916902 : |w809109| ≤ Z)
    (hh : Z ^ (10 * m + 100) ≤ h) (hs0 : 0 ≤ s) (w573381 : x ^ 6 * s ≤ Z) :
    C * w809109 * Z ^ 20 * Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) ^ 2 + 10 ≤ h := by
  have w081952 : 1 ≤ Z := by linarith
  have w019127 : 0 < Z := by linarith
  have w420040 : 1 ≤ h := le_trans (one_le_pow₀ w081952) hh
  have w767044 : 0 < h := by linarith
  have hx0 : 0 < x := by linarith
  have hw0 : 0 ≤ h * x * x ^ 5 * s := by positivity
  have hy : Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹ =
      Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) * (x * (1 + θ)) := by rw [div_inv_eq_mul]
  have w463900 : Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) =
      20 * Real.log Z + Real.log (1 + θ + h * x * x ^ 5 * s) + (Real.log x + Real.log (1 + θ)) := by
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have w672429 : Real.log Z ≤ Z := by have := Real.log_le_sub_one_of_pos w019127; linarith
  have w246520 : Real.log x ≤ Z := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have w458740 := w996573 w019127.le w965683 hθ
  have w961853 : 0 ≤ x ^ 6 * s := by positivity
  have w815067 : Real.log (1 + θ + h * x * x ^ 5 * s) ≤ Real.log (1 + θ) + Real.log h + Z := by
    have hle : 1 + θ + h * x * x ^ 5 * s ≤ (1 + θ) * (h * (1 + x ^ 6 * s)) := by
      have e : h * x * x ^ 5 * s = h * (x ^ 6 * s) := by ring
      have e2 : (1 + θ) * (h * (1 + x ^ 6 * s)) = h + h * (x ^ 6 * s) + θ * h + θ * (h * (x ^ 6 * s)) := by ring
      rw [e, e2]
      have t1 := mul_nonneg w965683 (mul_nonneg w767044.le w961853)
      have t2 := mul_le_mul_of_nonneg_left w420040 w965683
      rw [mul_one] at t2
      linarith
    have w239942 : Real.log (1 + x ^ 6 * s) ≤ x ^ 6 * s := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + x ^ 6 * s by linarith); linarith
    calc Real.log (1 + θ + h * x * x ^ 5 * s) ≤ Real.log ((1 + θ) * (h * (1 + x ^ 6 * s))) :=
          Real.log_le_log (by positivity) hle
      _ = Real.log (1 + θ) + (Real.log h + Real.log (1 + x ^ 6 * s)) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      _ ≤ Real.log (1 + θ) + Real.log h + Z := by linarith
  have w802420 : 0 ≤ Real.log Z := Real.log_nonneg w081952
  have w844479 : 0 ≤ Real.log x := Real.log_nonneg hx
  have w519718 : 0 ≤ Real.log (1 + θ) := Real.log_nonneg (by linarith)
  have w929670 : 0 ≤ Real.log (1 + θ + h * x * x ^ 5 * s) := Real.log_nonneg (by linarith)
  have w345157 : 0 ≤ Real.log h := Real.log_nonneg w420040
  set M : ℝ := Z ^ (m + 1) with hM
  have w032197 : Z ≤ M := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (m + 1) := pow_le_pow_right₀ w081952 (by omega)
  have w925608 : Z ^ m ≤ M := pow_le_pow_right₀ w081952 (by omega)
  have hM1 : 1 ≤ M := le_trans w081952 w032197
  generalize hΛ : Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) = Λ at w463900 ⊢
  have w437587 : 0 ≤ Λ := by rw [w463900]; positivity
  have w398075 : Λ ≤ Real.log h + 26 * M := by rw [w463900]; linarith
  have w331545 : Λ ^ 2 ≤ 32 * Real.sqrt h + 1352 * M ^ 2 := by
    have h1 : Λ ^ 2 ≤ (Real.log h + 26 * M) ^ 2 := pow_le_pow_left₀ w437587 w398075 2
    have h2 := w180385 w420040
    have e : (Real.log h + 26 * M) ^ 2 + (Real.log h - 26 * M) ^ 2 = 2 * Real.log h ^ 2 + 1352 * M ^ 2 := by ring
    have t := sq_nonneg (Real.log h - 26 * M)
    linarith
  have w766735 : C * w809109 * Z ^ 20 ≤ |C| * Z ^ 21 := by
    calc C * w809109 * Z ^ 20 ≤ |C * w809109 * Z ^ 20| := le_abs_self _
      _ = |C| * |w809109| * Z ^ 20 := by rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Z ^ 20)]
      _ ≤ |C| * Z * Z ^ 20 := by gcongr
      _ = |C| * Z ^ 21 := by ring
  have w428388 : 0 ≤ Λ ^ 2 := sq_nonneg _
  have w563147 : C * w809109 * Z ^ 20 * Λ ^ 2 ≤ |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) := by
    calc C * w809109 * Z ^ 20 * Λ ^ 2 ≤ |C| * Z ^ 21 * Λ ^ 2 := mul_le_mul_of_nonneg_right w766735 w428388
      _ ≤ |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) := by gcongr
  have hsq : Z ^ 50 ≤ Real.sqrt h := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (Z ^ 50) ^ 2 = Z ^ 100 := by ring
      _ ≤ Z ^ (10 * m + 100) := pow_le_pow_right₀ w081952 (by omega)
      _ ≤ h := hh
  have w819175 : 0 ≤ |C| := abs_nonneg C
  have w773646 : 64 * |C| * Z ^ 21 ≤ Z ^ 50 := by
    have : 64 * |C| ≤ Z ^ 29 := by
      calc 64 * |C| ≤ Z := by linarith
        _ = Z ^ 1 := (pow_one Z).symm
        _ ≤ Z ^ 29 := pow_le_pow_right₀ w081952 (by omega)
    calc 64 * |C| * Z ^ 21 ≤ Z ^ 29 * Z ^ 21 := by gcongr
      _ = Z ^ 50 := by ring
  have w800729 : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt w767044.le
  have w679396 : |C| * Z ^ 21 * (32 * Real.sqrt h) ≤ h / 2 := by
    have w936455 : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
    have : 64 * |C| * Z ^ 21 * Real.sqrt h ≤ Real.sqrt h * Real.sqrt h :=
      mul_le_mul_of_nonneg_right (le_trans w773646 hsq) w936455
    have e : |C| * Z ^ 21 * (32 * Real.sqrt h) = (64 * |C| * Z ^ 21 * Real.sqrt h) / 2 := by ring
    rw [e]
    linarith
  have hM2 : Z ^ 21 * M ^ 2 = Z ^ (2 * m + 23) := by rw [hM]; ring
  have w619423 : Z ^ (2 * m + 24) ≤ h :=
    le_trans (pow_le_pow_right₀ w081952 (by omega)) hh
  have w562232 : Z ≤ Z ^ (2 * m + 24) := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (2 * m + 24) := pow_le_pow_right₀ w081952 (by omega)
  have w462571 : Z ^ (2 * m + 24) = Z * Z ^ (2 * m + 23) := by ring
  have hP0 : 0 ≤ Z ^ (2 * m + 23) := by positivity
  have w671254 : |C| * Z ^ 21 * (1352 * M ^ 2) + 10 ≤ h / 2 := by
    have e : |C| * Z ^ 21 * (1352 * M ^ 2) = 1352 * |C| * Z ^ (2 * m + 23) := by
      rw [← hM2]; ring
    rw [e]
    have w426181 : 5408 * |C| * Z ^ (2 * m + 23) ≤ Z * Z ^ (2 * m + 23) :=
      mul_le_mul_of_nonneg_right (by linarith) hP0
    rw [← w462571] at w426181
    linarith
  have e : |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) =
      |C| * Z ^ 21 * (32 * Real.sqrt h) + |C| * Z ^ 21 * (1352 * M ^ 2) := by ring
  linarith
  
end w920300
