module
public import P.M40988

@[expose] public section

namespace w883580

open Real MeasureTheory Set

private theorem w210614 {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    w155627 y = 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
  have h : max (1 - y) 0 = 1 - y := max_eq_left (by linarith)
  rw [w155627, h, div_eq_iff hy.ne']
  ring

private theorem w351082 {y : ℝ} (hy : 1 ≤ y) : w155627 y = 1 / y := by
  have h : max (1 - y) 0 = 0 := max_eq_right (by linarith)
  rw [w155627, h]
  norm_num

theorem w673745 {y : ℝ} (hy1 : y ≤ 1) : 1 ≤ 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
  have h : 0 ≤ (1 - y) * (3 - 3 * y + y ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg (y - 3 / 2)])
  nlinarith [h]

theorem w750538 {y : ℝ} (hy : 0 < y) : 0 ≤ w155627 y := by
  rcases le_total y 1 with h | h
  · rw [w210614 hy h]
    linarith [w673745 h]
  · rw [w351082 h]
    positivity

theorem w735965 {y : ℝ} (hy : 0 < y) : w155627 y ≤ 4 := by
  rcases le_total y 1 with h | h
  · rw [w210614 hy h]
    have : 0 ≤ y * (6 - 4 * y + y ^ 2) := mul_nonneg hy.le (by nlinarith [sq_nonneg (y - 2)])
    nlinarith [this]
  · rw [w351082 h, div_le_iff₀ (by linarith)]
    linarith

theorem w895735 {y : ℝ} (hy : 0 < y) : 4 - 6 * y ≤ w155627 y := by
  rcases le_total y 1 with h | h
  · rw [w210614 hy h]
    nlinarith [mul_nonneg (sq_nonneg y) (by linarith : (0 : ℝ) ≤ 4 - y)]
  · rw [w351082 h]
    have : (0 : ℝ) ≤ 1 / y := by positivity
    linarith

theorem w329058 {y : ℝ} (hy : 0 ≤ y) : 0 ≤ w155627 y := by
  rcases hy.lt_or_eq with h | h
  · exact w750538 h
  · subst h
    simp [w155627]

theorem w187354 {y : ℝ} (hy : 0 ≤ y) : w155627 y ≤ 4 := by
  rcases hy.lt_or_eq with h | h
  · exact w735965 h
  · subst h
    simp [w155627]

theorem w615608 : Measurable w155627 := by
  show Measurable fun y : ℝ => (1 - (max (1 - y) 0) ^ 4) / y
  exact (measurable_const.sub (((measurable_const.sub measurable_id).max measurable_const).pow_const 4)).div
    measurable_id

theorem w687635 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable w155627 volume a b := by
  refine (intervalIntegrable_const (c := (4 : ℝ))).mono_fun' w615608.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono fun x hx => ?_
  have hx0 : 0 ≤ x := le_trans (le_min ha hb) hx.1.le
  show ‖w155627 x‖ ≤ 4
  rw [Real.norm_eq_abs, abs_of_nonneg (w329058 hx0)]
  exact w187354 hx0

private theorem w150666 {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    w873176 y = 4 * y - 3 * y ^ 2 + 4 / 3 * y ^ 3 - y ^ 4 / 4 := by
  have hc : ∫ u in (0 : ℝ)..y, w155627 u = ∫ u in (0 : ℝ)..y, (4 - 6 * u + 4 * u ^ 2 - u ^ 3) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le hy] at hu
    exact w210614 hu.1 (hu.2.trans hy1)
  rw [w873176, hc]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) y, HasDerivAt (fun v : ℝ => 4 * v - 3 * v ^ 2 + 4 / 3 * v ^ 3 - v ^ 4 / 4)
      (4 - 6 * u + 4 * u ^ 2 - u ^ 3) u := by
    intro u _
    have h := ((((hasDerivAt_id u).const_mul 4).sub ((hasDerivAt_pow 2 u).const_mul 3)).add
      ((hasDerivAt_pow 3 u).const_mul (4 / 3))).sub ((hasDerivAt_pow 4 u).div_const 4)
    exact h.congr_deriv (by norm_num <;> ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

private theorem w274622 {y : ℝ} (hy : 1 ≤ y) :
    w873176 y = 25 / 12 + log y := by
  have w254759 := w687635 (le_refl (0 : ℝ)) zero_le_one
  have w443835 := w687635 zero_le_one (by linarith : (0 : ℝ) ≤ y)
  rw [w873176, ← intervalIntegral.integral_add_adjacent_intervals w254759 w443835]
  have e1 : ∫ u in (0 : ℝ)..1, w155627 u = 25 / 12 := by
    have h := w150666 (y := 1) zero_le_one le_rfl
    rw [w873176] at h
    rw [h]
    norm_num
  have w214820 : Set.EqOn w155627 (fun u => 1 / u) (Set.uIcc 1 y) := fun u hu => by
    rw [Set.uIcc_of_le hy] at hu
    exact w351082 hu.1
  rw [e1, intervalIntegral.integral_congr w214820, integral_one_div_of_pos zero_lt_one (by linarith), div_one]

theorem w273368 {y : ℝ} (hy : 0 ≤ y) : 0 ≤ w873176 y :=
  intervalIntegral.integral_nonneg hy fun u hu => w329058 hu.1

theorem w519856 {y : ℝ} (hy : 0 ≤ y) : w873176 y ≤ 4 * y := by
  have h := intervalIntegral.integral_mono_on hy (w687635 le_rfl hy)
    (intervalIntegrable_const (c := (4 : ℝ))) fun u hu => w187354 hu.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  rw [w873176]
  linarith

theorem w906806 {y : ℝ} (hy : 0 < y) : w873176 y ≤ 4 + max (log y) 0 := by
  rcases le_total y 1 with h | h
  · rw [w150666 hy.le h]
    have : 0 ≤ y ^ 2 * (3 - 4 / 3 * y + y ^ 2 / 4) := mul_nonneg (sq_nonneg y) (by nlinarith)
    nlinarith [le_max_right (log y) 0, this]
  · rw [w274622 h]
    linarith [le_max_left (log y) 0]

theorem w530678 {y : ℝ} (hy : 0 < y) :
    HasDerivAt w873176 (w155627 y) y := by
  have hc : ContinuousAt w155627 y := by
    show ContinuousAt (fun y : ℝ => (1 - (max (1 - y) 0) ^ 4) / y) y
    exact ((continuous_const.sub (((continuous_const.sub continuous_id).max continuous_const).pow 4))).continuousAt.div
      continuousAt_id hy.ne'
  exact intervalIntegral.integral_hasDerivAt_right (w687635 le_rfl hy.le)
    w615608.aestronglyMeasurable.stronglyMeasurableAtFilter hc

theorem w365342 {y₀ y₁ : ℝ} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) :
    |w873176 y₁ / y₁ - w873176 y₀ / y₀| ≤ 8 * |log (y₁ / y₀)| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => w873176 (exp s) * exp (-s))
      (w155627 (exp t) - w873176 (exp t) * exp (-t)) t := by
    intro t
    have h1 := (w530678 (exp_pos t)).comp t (hasDerivAt_exp t)
    have h2 := (hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have e : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
    have d : w155627 (exp t) * exp t * exp (-t) + w873176 (exp t) * (exp (-t) * -1) =
        w155627 (exp t) - w873176 (exp t) * exp (-t) := by
      linear_combination w155627 (exp t) * e
    exact (h1.mul h2).congr_deriv d
  have hb : ∀ t : ℝ, ‖w155627 (exp t) - w873176 (exp t) * exp (-t)‖ ≤ 4 := by
    intro t
    have w586492 := w750538 (exp_pos t)
    have w969539 := w735965 (exp_pos t)
    have w450000 : 0 ≤ w873176 (exp t) * exp (-t) :=
      mul_nonneg (w273368 (exp_pos t).le) (exp_pos _).le
    have w824431 : w873176 (exp t) * exp (-t) ≤ 4 := by
      have e : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
      calc w873176 (exp t) * exp (-t) ≤ 4 * exp t * exp (-t) :=
            mul_le_mul_of_nonneg_right (w519856 (exp_pos t).le) (exp_pos _).le
        _ = 4 := by rw [mul_assoc, e, mul_one]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have key := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t) (Set.mem_univ (log y₀)) (Set.mem_univ (log y₁))
  simp only [exp_neg, exp_log hy₀, exp_log hy₁, Real.norm_eq_abs] at key
  rw [log_div hy₁.ne' hy₀.ne', div_eq_mul_inv, div_eq_mul_inv]
  linarith [abs_nonneg (log y₁ - log y₀)]

end w883580
