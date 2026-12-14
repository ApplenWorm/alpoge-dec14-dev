import Mathlib
import P.M33870
import P.M62015

namespace v648205
namespace w122608

open Complex

private lemma w727594 (a t : ℝ) (ha : 1 < a) (ht : a ≤ t) : 0 < Real.log t :=
  Real.log_pos (ha.trans_le ht)

private lemma w578353 (a b : ℝ) (ha : 0 < a) : ContinuousOn Real.log (Set.Icc a b) :=
  Real.continuousOn_log.mono (fun t ht => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact (ha.trans_le ht.1).ne')

private lemma w959285 (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / √t = 2 * √b - 2 * √a := by
  have hc : ContinuousOn (fun t : ℝ => 1 / √t) (Set.Icc a b) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro t ht; exact (Real.sqrt_pos.2 (ha.trans_le ht.1)).ne'
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => 2 * √t)
  · intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htp : 0 < t := ha.trans_le ht.1
    have hs : 0 < √t := Real.sqrt_pos.2 htp
    convert (Real.hasDerivAt_sqrt htp.ne').const_mul 2 using 1
    field_simp
  · exact hc.intervalIntegrable_of_Icc hab

private lemma w268607 (a b c : ℝ) (f : ℝ → ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (h : ∀ t ∈ Set.Icc a b, f t ≤ c * (1 / √t)) :
    ∫ t in a..b, f t ≤ c * (2 * √b - 2 * √a) := by
  have hc : ContinuousOn (fun t : ℝ => c * (1 / √t)) (Set.Icc a b) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro t ht; exact (Real.sqrt_pos.2 (ha.trans_le ht.1)).ne'
  calc ∫ t in a..b, f t ≤ ∫ t in a..b, c * (1 / √t) :=
        intervalIntegral.integral_mono_on hab (hf.intervalIntegrable_of_Icc hab)
          (hc.intervalIntegrable_of_Icc hab) h
    _ = c * (2 * √b - 2 * √a) := by
        rw [intervalIntegral.integral_const_mul, w959285 a b ha hab]

private lemma w551765 (a b c : ℝ) (f : ℝ → ℝ) (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (h : ∀ t ∈ Set.Icc a b, f t ≤ c) :
    ∫ t in a..b, f t ≤ (b - a) * c := by
  calc ∫ t in a..b, f t ≤ ∫ _ in a..b, c :=
        intervalIntegral.integral_mono_on hab (hf.intervalIntegrable_of_Icc hab)
          intervalIntegrable_const h
    _ = (b - a) * c := by simp [intervalIntegral.integral_const]

private lemma w947821 (x : ℝ) (hx : 0 ≤ x) : √(√x) = x ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; norm_num

private lemma w640803 : Real.log 256 = 2 * Real.log 16 := by
  rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.log_pow]; norm_num

private lemma w002126 : √(16 : ℝ) = 4 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma w500800 (a b : ℝ) (ha : 1 < a) :
    ContinuousOn (fun t : ℝ => 1 / (√t * Real.log t)) (Set.Icc a b) := by
  apply ContinuousOn.div continuousOn_const
  · exact (by fun_prop : ContinuousOn (fun t : ℝ => √t) _).mul (w578353 a b (by linarith))
  · intro t ht
    have h1 : 0 < t := by linarith [ht.1]
    exact mul_ne_zero (Real.sqrt_pos.2 h1).ne' (w727594 a t ha ht.1).ne'

private lemma w915136 (a b : ℝ) (ha : 1 < a) :
    ContinuousOn (fun t : ℝ => 1 / (√t * Real.log t ^ 2)) (Set.Icc a b) := by
  apply ContinuousOn.div continuousOn_const
  · exact (by fun_prop : ContinuousOn (fun t : ℝ => √t) _).mul
      ((w578353 a b (by linarith)).pow 2)
  · intro t ht
    have h1 : 0 < t := by linarith [ht.1]
    exact mul_ne_zero (Real.sqrt_pos.2 h1).ne' (pow_ne_zero 2 (w727594 a t ha ht.1).ne')

private lemma w023841 (t m : ℝ) (ht : 0 < t) (hm : 0 < m) (hmt : m ≤ Real.log t) :
    1 / (√t * Real.log t) ≤ 1 / m * (1 / √t) := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  rw [div_mul_div_comm, one_mul, mul_comm m]
  exact one_div_le_one_div_of_le (mul_pos hs hm) (mul_le_mul_of_nonneg_left hmt hs.le)

private lemma w766462 (t m : ℝ) (ht : 0 < t) (hm : 0 < m) (hmt : m ≤ Real.log t) :
    1 / (√t * Real.log t ^ 2) ≤ 1 / m ^ 2 * (1 / √t) := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  rw [div_mul_div_comm, one_mul, mul_comm (m ^ 2)]
  exact one_div_le_one_div_of_le (mul_pos hs (pow_pos hm 2))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hmt 2) hs.le)

theorem w173014 (x : ℝ) (hx : 16 ≤ x) :
    ∫ t in (16 : ℝ)..x, 1 / (√t * Real.log t) ≤
      4 * √x / Real.log x + 2 * x ^ (1 / 4 : ℝ) / Real.log 16 := by
  have hx0 : (0:ℝ) < x := by linarith
  have w762896 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hL : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hLp : 0 < Real.log x := w762896.trans_le hL
  have hL2 : 0 < Real.log x / 2 := div_pos hLp two_pos
  rcases le_or_gt x 256 with h | h
  · have w328808 : Real.log x ≤ 2 * Real.log 16 := w640803 ▸ Real.log_le_log hx0 h
    have key := w268607 16 x (1 / (Real.log x / 2)) _ (by norm_num) hx
      (w500800 16 x (by norm_num)) (fun t ht => w023841 t _ (by linarith [ht.1]) hL2
        (by linarith [Real.log_le_log (by norm_num : (0:ℝ) < 16) ht.1]))
    rw [w002126] at key
    have e : 4 * √x / Real.log x - 1 / (Real.log x / 2) * (2 * √x - 2 * 4) = 16 / Real.log x := by
      field_simp; ring
    have hq : 0 ≤ 2 * x ^ (1/4:ℝ) / Real.log 16 :=
      div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _)) w762896.le
    have w306891 : 0 ≤ 16 / Real.log x := div_nonneg (by norm_num) hLp.le
    linarith
  · have w385473 : 16 ≤ √x := by
      rw [show (16:ℝ) = √256 by rw [show (256:ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h.le
    have hsle : √x ≤ x := by nlinarith [Real.mul_self_sqrt hx0.le]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := √x)
      ((w500800 16 (√x) (by norm_num)).intervalIntegrable_of_Icc w385473)
      ((w500800 (√x) x (by linarith)).intervalIntegrable_of_Icc hsle)]
    have w456038 := w268607 16 (√x) (1 / Real.log 16) _ (by norm_num) w385473
      (w500800 16 (√x) (by norm_num)) (fun t ht => w023841 t _ (by linarith [ht.1]) w762896
        (Real.log_le_log (by norm_num) ht.1))
    have w475049 := w268607 (√x) x (1 / (Real.log x / 2)) _ (by linarith) hsle
      (w500800 (√x) x (by linarith)) (fun t ht => w023841 t _ (by linarith [ht.1]) hL2
        (by rw [← Real.log_sqrt hx0.le]; exact Real.log_le_log (by linarith) ht.1))
    rw [w002126, w947821 x hx0.le] at w456038
    rw [w947821 x hx0.le] at w475049
    have e1 : 2 * x ^ (1/4:ℝ) / Real.log 16 - 1 / Real.log 16 * (2 * x ^ (1/4:ℝ) - 2 * 4)
        = 8 / Real.log 16 := by field_simp; ring
    have e2 : 4 * √x / Real.log x - 1 / (Real.log x / 2) * (2 * √x - 2 * x ^ (1/4:ℝ))
        = 4 * x ^ (1/4:ℝ) / Real.log x := by field_simp; ring
    have p1 : 0 ≤ 8 / Real.log 16 := div_nonneg (by norm_num) w762896.le
    have p2 : 0 ≤ 4 * x ^ (1/4:ℝ) / Real.log x :=
      div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _)) hLp.le
    linarith

theorem w804343 (x : ℝ) (hx : 16 ≤ x) :
    ∫ t in (16 : ℝ)..x, 1 / (√t * Real.log t ^ 2) ≤
      8 * √x / Real.log x ^ 2 + 2 * x ^ (1 / 4 : ℝ) / Real.log 16 ^ 2 := by
  have hx0 : (0:ℝ) < x := by linarith
  have w762896 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hL : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hLp : 0 < Real.log x := w762896.trans_le hL
  have hL2 : 0 < Real.log x / 2 := div_pos hLp two_pos
  rcases le_or_gt x 256 with h | h
  · have w328808 : Real.log x ≤ 2 * Real.log 16 := w640803 ▸ Real.log_le_log hx0 h
    have key := w268607 16 x (1 / (Real.log x / 2) ^ 2) _ (by norm_num) hx
      (w915136 16 x (by norm_num)) (fun t ht => w766462 t _ (by linarith [ht.1]) hL2
        (by linarith [Real.log_le_log (by norm_num : (0:ℝ) < 16) ht.1]))
    rw [w002126] at key
    have e : 8 * √x / Real.log x ^ 2 - 1 / (Real.log x / 2) ^ 2 * (2 * √x - 2 * 4)
        = 32 / Real.log x ^ 2 := by
      field_simp; ring
    have hq : 0 ≤ 2 * x ^ (1/4:ℝ) / Real.log 16 ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _)) (sq_nonneg _)
    have w306891 : 0 ≤ 32 / Real.log x ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    linarith
  · have w385473 : 16 ≤ √x := by
      rw [show (16:ℝ) = √256 by rw [show (256:ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h.le
    have hsle : √x ≤ x := by nlinarith [Real.mul_self_sqrt hx0.le]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := √x)
      ((w915136 16 (√x) (by norm_num)).intervalIntegrable_of_Icc w385473)
      ((w915136 (√x) x (by linarith)).intervalIntegrable_of_Icc hsle)]
    have w456038 := w268607 16 (√x) (1 / Real.log 16 ^ 2) _ (by norm_num) w385473
      (w915136 16 (√x) (by norm_num)) (fun t ht => w766462 t _ (by linarith [ht.1]) w762896
        (Real.log_le_log (by norm_num) ht.1))
    have w475049 := w268607 (√x) x (1 / (Real.log x / 2) ^ 2) _ (by linarith) hsle
      (w915136 (√x) x (by linarith)) (fun t ht => w766462 t _ (by linarith [ht.1]) hL2
        (by rw [← Real.log_sqrt hx0.le]; exact Real.log_le_log (by linarith) ht.1))
    rw [w002126, w947821 x hx0.le] at w456038
    rw [w947821 x hx0.le] at w475049
    have e1 : 2 * x ^ (1/4:ℝ) / Real.log 16 ^ 2 - 1 / Real.log 16 ^ 2 * (2 * x ^ (1/4:ℝ) - 2 * 4)
        = 8 / Real.log 16 ^ 2 := by field_simp; ring
    have e2 : 8 * √x / Real.log x ^ 2 - 1 / (Real.log x / 2) ^ 2 * (2 * √x - 2 * x ^ (1/4:ℝ))
        = 8 * x ^ (1/4:ℝ) / Real.log x ^ 2 := by field_simp; ring
    have p1 : 0 ≤ 8 / Real.log 16 ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    have p2 : 0 ≤ 8 * x ^ (1/4:ℝ) / Real.log x ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _)) (sq_nonneg _)
    linarith

theorem w898656 : ∫ t in (2 : ℝ)..16, 1 / Real.log t ^ 2 ≤ 11 := by
  have w667311 := Real.log_two_gt_d9
  have w209183 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w040100 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have w616404 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have cg : ∀ a b : ℝ, 1 < a → ContinuousOn (fun t : ℝ => 1 / Real.log t ^ 2) (Set.Icc a b) :=
    fun a b ha => ContinuousOn.div continuousOn_const ((w578353 a b (by linarith)).pow 2)
      (fun t ht => pow_ne_zero 2 (w727594 a t ha ht.1).ne')
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 4)
    ((cg 2 4 (by norm_num)).intervalIntegrable_of_Icc (by norm_num))
    ((cg 4 16 (by norm_num)).intervalIntegrable_of_Icc (by norm_num))]
  have w456038 := w551765 2 4 (1 / Real.log 2 ^ 2) _ (by norm_num) (cg 2 4 (by norm_num))
    (fun t ht => one_div_le_one_div_of_le (pow_pos w209183 2)
      (pow_le_pow_left₀ w209183.le (Real.log_le_log (by norm_num) ht.1) 2))
  have w475049 := w551765 4 16 (1 / Real.log 4 ^ 2) _ (by norm_num) (cg 4 16 (by norm_num))
    (fun t ht => one_div_le_one_div_of_le (pow_pos w616404 2)
      (pow_le_pow_left₀ w616404.le (Real.log_le_log (by norm_num) ht.1) 2))
  rw [w040100] at w475049
  have e : (4 - 2) * (1 / Real.log 2 ^ 2) + (16 - 4) * (1 / (2 * Real.log 2) ^ 2)
      = 5 / Real.log 2 ^ 2 := by field_simp; ring
  have f : 5 / Real.log 2 ^ 2 ≤ 11 := by
    rw [div_le_iff₀ (pow_pos w209183 2)]; nlinarith
  linarith

theorem w971054 (x : ℝ) (hx : 16 ≤ x) :
    ∫ t in (16 : ℝ)..x, t ^ (-(2 / 3) : ℝ) / Real.log t ≤ 3 / Real.log 16 * x ^ (1 / 3 : ℝ) := by
  have hx0 : (0:ℝ) < x := by linarith
  have w762896 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hr : ContinuousOn (fun t : ℝ => t ^ (-(2 / 3) : ℝ)) (Set.Icc 16 x) :=
    ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (by
      show t ≠ 0
      exact ne_of_gt (by linarith [ht.1])))
  have c1 : ContinuousOn (fun t : ℝ => t ^ (-(2 / 3) : ℝ) / Real.log t) (Set.Icc 16 x) :=
    hr.div (w578353 16 x (by norm_num)) (fun t ht => (w727594 16 t (by norm_num) ht.1).ne')
  have c2 : ContinuousOn (fun t : ℝ => 1 / Real.log 16 * t ^ (-(2 / 3) : ℝ)) (Set.Icc 16 x) :=
    continuousOn_const.mul hr
  calc ∫ t in (16 : ℝ)..x, t ^ (-(2 / 3) : ℝ) / Real.log t
      ≤ ∫ t in (16 : ℝ)..x, 1 / Real.log 16 * t ^ (-(2 / 3) : ℝ) :=
        intervalIntegral.integral_mono_on hx (c1.intervalIntegrable_of_Icc hx)
          (c2.intervalIntegrable_of_Icc hx) (fun t ht => by
            have w846707 : (0:ℝ) < t := by linarith [ht.1]
            have := div_le_div_of_nonneg_left (Real.rpow_nonneg w846707.le (-(2 / 3) : ℝ)) w762896
              (Real.log_le_log (by norm_num) ht.1)
            calc t ^ (-(2 / 3) : ℝ) / Real.log t ≤ t ^ (-(2 / 3) : ℝ) / Real.log 16 := this
              _ = 1 / Real.log 16 * t ^ (-(2 / 3) : ℝ) := by ring)
    _ = 1 / Real.log 16 * ((x ^ (-(2 / 3) + 1 : ℝ) - 16 ^ (-(2 / 3) + 1 : ℝ)) / (-(2 / 3) + 1)) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    _ ≤ 3 / Real.log 16 * x ^ (1 / 3 : ℝ) := by
        have e : (-(2 / 3) + 1 : ℝ) = 1 / 3 := by norm_num
        rw [e]
        have p : 0 ≤ 3 / Real.log 16 * (16:ℝ) ^ (1 / 3 : ℝ) :=
          mul_nonneg (div_nonneg (by norm_num) w762896.le) (Real.rpow_nonneg (by norm_num) _)
        have q : 1 / Real.log 16 * ((x ^ (1 / 3 : ℝ) - 16 ^ (1 / 3 : ℝ)) / (1 / 3))
            = 3 / Real.log 16 * x ^ (1 / 3 : ℝ) - 3 / Real.log 16 * (16:ℝ) ^ (1 / 3 : ℝ) := by
          field_simp
        linarith

theorem w795692 (x : ℝ) (hx : 16 ≤ x) :
    ∫ t in (16 : ℝ)..x, (Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) / (t * Real.log t ^ 2) ≤
      Real.log (x / 16) / 50 + 16 / 5 * Real.log (Real.log x / Real.log 16) + 20 / Real.log 16 := by
  have hx0 : (0:ℝ) < x := by linarith
  have w762896 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hLp : 0 < Real.log x := w762896.trans_le (Real.log_le_log (by norm_num) hx)
  have hl := w578353 16 x (by norm_num)
  have hc : ContinuousOn (fun t : ℝ => (Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) /
      (t * Real.log t ^ 2)) (Set.Icc 16 x) :=
    ContinuousOn.div ((((hl.pow 2).div_const 50).add (continuousOn_const.mul hl)).add
      continuousOn_const) (continuousOn_id.mul (hl.pow 2)) (fun t ht => mul_ne_zero
        (by show t ≠ 0; exact ne_of_gt (by linarith [ht.1]))
        (pow_ne_zero 2 (w727594 16 t (by norm_num) ht.1).ne'))
  have hI : ∫ t in (16 : ℝ)..x, (Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) / (t * Real.log t ^ 2)
      = (Real.log x / 50 + 16 / 5 * Real.log (Real.log x) - 20 * (Real.log x)⁻¹) -
        (Real.log 16 / 50 + 16 / 5 * Real.log (Real.log 16) - 20 * (Real.log 16)⁻¹) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => Real.log y / 50 + 16 / 5 * Real.log (Real.log y) - 20 * (Real.log y)⁻¹)
    · intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have htp : (0:ℝ) < t := by linarith [ht.1]
      have hlt : 0 < Real.log t := w727594 16 t (by norm_num) ht.1
      have h1 := Real.hasDerivAt_log htp.ne'
      have H := ((h1.div_const 50).add ((h1.log hlt.ne').const_mul (16 / 5))).sub
        ((h1.inv hlt.ne').const_mul 20)
      convert H using 1
      field_simp
      ring
    · exact hc.intervalIntegrable_of_Icc hx
  rw [hI, Real.log_div hx0.ne' (by norm_num), Real.log_div hLp.ne' w762896.ne',
    div_eq_mul_inv (20:ℝ)]
  have : 0 ≤ 20 * (Real.log x)⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.2 hLp.le)
  linarith

end w122608
end v648205
