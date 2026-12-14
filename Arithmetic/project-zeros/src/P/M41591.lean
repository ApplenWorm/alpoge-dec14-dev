module
public import P.M42569

@[expose] public section

noncomputable section

namespace w920300.v468098.w167928.w777880.Base

variable {T h Y w743383 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y w743383 Θ η s c K n)
include b

set_option maxHeartbeats 400000 in
theorem w036505 {C₃ w089285 w586233 r rr o a ρ ε m C : ℝ} (w512983 : |C₃| ≤ K) (w004267 : Θ ^ 100 * w089285 ≤ η) (w726358 : w586233 ≤ w089285)
    (w547613 : 0 ≤ w586233) (hr0 : 0 ≤ r) (hr : r ≤ n) (w942115 : 0 ≤ rr) (w227885 : rr ≤ w743383) (w116903 : 0 ≤ o)
    (w939206 : o ≤ T ^ (-(1 / 2 : ℝ))) (ha : a = 7 / 5 * h) (w653026 : 1 ≤ ρ) (hε : 0 ≤ ε) (hm : 1 ≤ m) (hC : |C₃| ≤ C) :
    (C₃ * (ε + 2 / T) + C₃ * w586233 + C₃ * η * Real.sqrt (r * w743383) + C₃ * Real.sqrt (rr + 1) * o + C₃ * T⁻¹) * m +
        C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + w586233) ≤ (C * ε + Real.sqrt η) * m := by
  have hK' : C₃ ≤ K := (le_abs_self C₃).trans w512983
  have w775492 : C₃ ≤ C := (le_abs_self C₃).trans hC
  have key : ∀ x : ℝ, 0 ≤ x → C₃ * x ≤ K * x := fun x hx => mul_le_mul_of_nonneg_right hK' hx
  have hK1 := b.w178812
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hΘ := b.w076532
  have w796717 := b.w625377
  have w101576 := b.w183412
  have hT := b.v407331
  have w836543 := b.w545131
  have w404670 : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
  have hη := b.w890138
  have w190203 : 0 ≤ Real.sqrt (rr + 1) := Real.sqrt_nonneg _
  have hq : Real.sqrt (rr + 1) ≤ Θ + 1 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith only [w227885, w101576, hΘ, w942115]
  have w155282 : 2 * (Θ + 1) ≤ Θ ^ 2 := by nlinarith only [hΘ]
  have w854993 : K ≤ K * Θ ^ 2 := le_mul_of_one_le_right hK0 (by nlinarith only [hΘ])
  have t1 : C₃ * (ε + 2 / T) ≤ C * ε + Real.sqrt η / 100 := by
    have h2 : C₃ * (2 / T) ≤ Real.sqrt η / 100 := by
      have h1 : C₃ * (2 / T) ≤ (2 * K) * T ^ (-(1 / 2 : ℝ)) := by
        calc C₃ * (2 / T) ≤ K * (2 / T) := key _ (div_nonneg (by norm_num) hT.le)
          _ = (2 * K) * T⁻¹ := by ring
          _ ≤ (2 * K) * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left w836543 (by linarith)
      exact h1.trans (b.w263107 (by linarith only [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ ^ 2 by nlinarith only [hΘ]) hK0]))
    rw [mul_add]; linarith only [h2, mul_le_mul_of_nonneg_right w775492 hε]
  have w654577 : C₃ * w586233 ≤ Real.sqrt η / 100 := (key w586233 w547613).trans (b.w172089 w004267 w726358 w547613)
  have w823203 : C₃ * η * Real.sqrt (r * w743383) ≤ Real.sqrt η / 100 := by
    have hs : Real.sqrt (r * w743383) ≤ w743383 := by
      have w156941 : r ≤ w743383 := hr.trans b.w804391
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_right w156941 (by linarith : (0 : ℝ) ≤ w743383)]
    calc C₃ * η * Real.sqrt (r * w743383) = C₃ * (η * Real.sqrt (r * w743383)) := by ring
      _ ≤ K * (η * Real.sqrt (r * w743383)) := key _ (mul_nonneg hη.le (Real.sqrt_nonneg _))
      _ ≤ K * (η * w743383) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left   hs hη.le) hK0
      _ = K * η * w743383 := by ring
      _ ≤ Real.sqrt η / 100 := b.w900754
  have w748634 : C₃ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    calc C₃ * Real.sqrt (rr + 1) * o = C₃ * (Real.sqrt (rr + 1) * o) := by ring
      _ ≤ K * (Real.sqrt (rr + 1) * o) := key _ (mul_nonneg w190203 w116903)
      _ = (K * Real.sqrt (rr + 1)) * o := by ring
      _ ≤ (K * Real.sqrt (rr + 1)) * T ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left w939206 (mul_nonneg hK0 w190203)
      _ ≤ Real.sqrt η / 100 :=
          b.w263107 (mul_le_mul_of_nonneg_left (hq.trans (by linarith)) hK0)
  have w874698 : C₃ * T⁻¹ ≤ Real.sqrt η / 100 := by
    calc C₃ * T⁻¹ ≤ K * T⁻¹ := key _ w404670
      _ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left w836543 hK0
      _ ≤ Real.sqrt η / 100 := b.w263107 w854993
  have w494859 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have hA : C₃ * (ε + 2 / T) + C₃ * w586233 + C₃ * η * Real.sqrt (r * w743383) + C₃ * Real.sqrt (rr + 1) * o + C₃ * T⁻¹ ≤
      C * ε + Real.sqrt η / 2 := by linarith only [t1, w654577, w823203, w748634, w874698, w494859]
  have w832663 : T ≤ a * ρ := by
    rw [ha]
    have h1 := b.w398418
    linarith only [b.w888788, h1, mul_le_mul_of_nonneg_left w653026 (by linarith : (0 : ℝ) ≤ h)]
  have w700479 : 0 < a * ρ := lt_of_lt_of_le hT w832663
  have hinv : 1 / (a * ρ) ≤ T⁻¹ := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le hT w832663
  have w966046 : 0 ≤ Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + w586233 :=
    add_nonneg (add_nonneg (mul_nonneg w190203 (add_nonneg w116903 w404670)) (one_div_nonneg.mpr w700479.le)) w547613
  have hB : C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + w586233) ≤ Real.sqrt η / 2 := by
    have s1 : K * (Real.sqrt (rr + 1) * (o + T⁻¹)) ≤ Real.sqrt η / 100 := by
      calc K * (Real.sqrt (rr + 1) * (o + T⁻¹)) ≤ K * (Real.sqrt (rr + 1) * (2 * T ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) w190203) hK0
        _ = (2 * K * Real.sqrt (rr + 1)) * T ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ Real.sqrt η / 100 := b.w263107 (by
            linarith only [mul_le_mul_of_nonneg_left (show 2 * Real.sqrt (rr + 1) ≤ Θ ^ 2 by linarith only [hq, w155282]) hK0])
    have s2 : K * (1 / (a * ρ)) ≤ Real.sqrt η / 100 :=
      (mul_le_mul_of_nonneg_left hinv hK0).trans
        ((mul_le_mul_of_nonneg_left w836543 hK0).trans (b.w263107 w854993))
    have w624511 : K * w586233 ≤ Real.sqrt η / 100 := b.w172089 w004267 w726358 w547613
    calc C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + w586233)
        ≤ K * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + w586233) := key _ w966046
      _ = K * (Real.sqrt (rr + 1) * (o + T⁻¹)) + K * (1 / (a * ρ)) + K * w586233 := by ring
      _ ≤ Real.sqrt η / 2 := by linarith only [s1, s2, w624511, w494859]
  have hm0 : 0 ≤ m := by linarith
  calc _ ≤ (C * ε + Real.sqrt η / 2) * m + Real.sqrt η / 2 * m :=
        add_le_add (mul_le_mul_of_nonneg_right hA hm0)
          (hB.trans (le_mul_of_one_le_right (by linarith) hm))
    _ = (C * ε + Real.sqrt η) * m := by ring

theorem w364844 {τ : ℝ} {E : ℕ} (hτ : h⁻¹ ≤ τ) (hlo : 3 * (n : ℝ) * Real.log Y ≤ E * Real.log 2) :
    10 * Y ^ n * T ≤ τ * (2 : ℝ) ^ E := by
  have hh := b.w398418
  have w767044 : 0 < h := by linarith
  have hT := b.w487912
  have w646872 := b.w882368
  have w597482 : 0 < Y := lt_of_lt_of_le w646872 b.w005310
  have w754179 : (10 : ℝ) ≤ h * T := by nlinarith
  have w108215 := b.w172226
  have w239942 : 1 ≤ Real.log (h * T) := b.w606607.trans b.w943696
  have w840171 : Real.log 10 ≤ Real.log (h * T) := Real.log_le_log (by norm_num) w754179
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast b.w917391
  have h2n : 2 * Real.log Y ≤ n * Real.log Y := mul_le_mul_of_nonneg_right hn2 (by linarith)
  have hP0 : 0 < 10 * (h * T) * Y ^ n := by positivity
  have hP : 10 * (h * T) * Y ^ n ≤ (2 : ℝ) ^ E := by
    rw [← Real.log_le_log_iff hP0 (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) w646872.ne', Real.log_pow, Real.log_pow]
    linarith only [hlo, h2n, w840171, w108215, w239942]
  have e : 10 * Y ^ n * T = (10 * (h * T) * Y ^ n) * h⁻¹ := by
    rw [show 10 * (h * T) * Y ^ n * h⁻¹ = 10 * Y ^ n * T * (h * h⁻¹) by ring, mul_inv_cancel₀ w767044.ne', mul_one]
  rw [e, mul_comm τ]
  exact mul_le_mul hP hτ (inv_nonneg.mpr w767044.le) (by positivity)

end w920300.v468098.w167928.w777880.Base
