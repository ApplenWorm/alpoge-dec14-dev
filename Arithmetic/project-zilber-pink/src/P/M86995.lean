import Mathlib
import P.M28223
import P.M62824
import P.M45796
import P.M11158

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.F

open w733392

namespace w435240

theorem w360929 (n c κ k X d h : ℝ) (hn : 1 ≤ n) (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hk : 2 ≤ k) (hX : 1 ≤ X)
    (w579870 : 0 ≤ d) (hd : d ≤ k) (w767044 : 0 ≤ h) (hh : h ≤ X * Real.log (6 * n))
    (hIE : n ≤ c * (d * (1 + h)) ^ κ) :
    n ≤ 6 * c ^ 2 * (2 * κ * (X * k ^ 2)) ^ (2 * κ) := by
  have hy : (6 : ℝ) ≤ 6 * n := by linarith
  have hy0 : (0 : ℝ) ≤ 6 * n := by linarith
  have w502370 : 1 ≤ Real.log (6 * n) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hε : (0 : ℝ) < 1 / (2 * κ) := by positivity
  have w203211 : Real.log (6 * n) ≤ 2 * κ * (6 * n) ^ (1 / (2 * κ)) := by
    have := Real.log_le_rpow_div hy0 hε
    rw [div_div_eq_mul_div, div_one] at this
    linarith
  set r : ℝ := (6 * n) ^ (1 / (2 * κ)) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hy0 _
  have h1 : d * (1 + h) ≤ (4 * κ * k * X) * r := by
    have a1 : 1 + h ≤ 2 * (X * Real.log (6 * n)) := by nlinarith
    have a2 : 2 * (X * Real.log (6 * n)) ≤ 2 * (X * (2 * κ * r)) := by
      have := mul_le_mul_of_nonneg_left w203211 (by linarith : (0 : ℝ) ≤ X)
      linarith
    have a3 : 0 ≤ 2 * (X * (2 * κ * r)) := by positivity
    calc d * (1 + h) ≤ k * (2 * (X * (2 * κ * r))) :=
          mul_le_mul hd (a1.trans a2) (by linarith) (by linarith)
      _ = (4 * κ * k * X) * r := by ring
  have w055743 : 0 ≤ 4 * κ * k * X := by positivity
  have h2 : n ≤ c * ((4 * κ * k * X) ^ κ * (6 * n) ^ (1 / 2 : ℝ)) := by
    have e1 : ((4 * κ * k * X) * r) ^ κ = (4 * κ * k * X) ^ κ * (6 * n) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow w055743 hr0, hr, ← Real.rpow_mul hy0]
      congr 2
      field_simp
    rw [← e1]
    refine hIE.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact Real.rpow_le_rpow (by positivity) h1 (by linarith)
  set P : ℝ := (4 * κ * k * X) ^ κ with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg w055743 _
  set s : ℝ := (6 * n) ^ (1 / 2 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hy0 _
  have w344415 : s ^ 2 = 6 * n := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hy0]; norm_num
  have h3 : n ^ 2 ≤ (c * (P * s)) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  have h4 : n * n ≤ (6 * c ^ 2 * P ^ 2) * n := by
    calc n * n = n ^ 2 := by ring
      _ ≤ (c * (P * s)) ^ 2 := h3
      _ = c ^ 2 * P ^ 2 * s ^ 2 := by ring
      _ = (6 * c ^ 2 * P ^ 2) * n := by rw [w344415]; ring
  have h5 : n ≤ 6 * c ^ 2 * P ^ 2 := le_of_mul_le_mul_right h4 (by linarith)
  have w911673 : P ^ 2 = (4 * κ * k * X) ^ (2 * κ) := by
    rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul w055743]; congr 1; push_cast; ring
  have h7 : (4 * κ * k * X) ^ (2 * κ) ≤ (2 * κ * (X * k ^ 2)) ^ (2 * κ) := by
    refine Real.rpow_le_rpow w055743 ?_ (by linarith)
    have : 0 ≤ 2 * κ * X * k := by positivity
    nlinarith
  calc n ≤ 6 * c ^ 2 * P ^ 2 := h5
    _ ≤ _ := by rw [w911673]; exact mul_le_mul_of_nonneg_left h7 (by positivity)

theorem w663510 {F : Type*} [Field F] [CharZero F] (t : F) : 0 ≤ v818239 t := by
  unfold v818239 NumberField.absLogHeight₁
  apply Real.log_nonneg
  unfold NumberField.absMulHeight₁
  split_ifs with h
  · have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {t}) := IntermediateField.adjoin.finiteDimensional h
    have : NumberField (IntermediateField.adjoin ℚ {t}) := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · exact le_refl _

theorem w818374 {A : ℝ} (hA : 1 ≤ A) (B d : ℕ) : (d : ℝ) ≤ (w176945 A B d : ℝ) := by
  unfold w176945
  refine le_trans ?_ (Nat.le_ceil _)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have w911673 : (1 : ℝ) ≤ 6 * (d : ℝ) := by linarith
  have h1 : 6 * (d : ℝ) ≤ (6 * (d : ℝ)) ^ (B + 4) := le_self_pow₀ w911673 (by omega)
  nlinarith

end w435240

open w435240 in
theorem w998112 : w733392.F.w421781 := by
  intro h0 A B c κ hA hU hc hκ hIE K _ _ W _ N w624850 hS
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have w609487 : (1024 : ℝ) ≤ (w176945 A B (Module.finrank ℚ K) : ℝ) := by
    exact_mod_cast w936218 hA B hd
  have hdk := w818374 hA B (Module.finrank ℚ K)
  have w278394 := hIE K W N w624850 hS
  have w783849 := h0 A B hA hU K W N hS
  generalize w456038 = e at w783849 ⊢
  set k : ℝ := (w176945 A B (Module.finrank ℚ K) : ℝ) with hk
  have hX : 1 ≤ k ^ e := one_le_pow₀ (by linarith)
  have w462571 : k ^ (e + 2) = k ^ e * k ^ 2 := pow_add _ _ _
  rw [w462571]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero]; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases w783849 with h1 | h2
  · have w860464 : (N : ℝ) ≤ k ^ e := by rw [hk]; exact_mod_cast h1
    have w512847 : k ^ e ≤ 2 * κ * (k ^ e * k ^ 2) := by
      have t1 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ (by linarith)
      have t2 : k ^ e ≤ k ^ e * k ^ 2     := le_mul_of_one_le_right (by linarith) t1
      have w823203 : k ^ e * k ^ 2 ≤ 2 * κ * (k ^ e * k ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      exact t2.trans w823203
    have w081952 : 1 ≤ 2 * κ * (k ^ e * k ^ 2) := hX.trans w512847
    have hZ2 := Real.self_le_rpow_of_one_le w081952 (by linarith : (1 : ℝ) ≤ 2 * κ)
    have w009678 : (1 : ℝ) ≤ 6 * c ^ 2 := by nlinarith
    have hpos : 0 ≤ (2 * κ * (k ^ e *     k ^ 2)) ^ (2 * κ) := by linarith
    nlinarith
  · have w767044 : 0 ≤ v818239 W.j := w663510 _
    exact w360929 N c κ k (k ^ e) _ _ hN' hc hκ (by linarith) hX (by positivity) hdk w767044 h2 w278394


end w733392.F
