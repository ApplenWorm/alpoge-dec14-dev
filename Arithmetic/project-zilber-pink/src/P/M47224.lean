module

public import P.M04411
public import P.M16688

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology Set w225407

theorem w930555 {u : ℝ} (hu : 0 ≤ u) :
    ∑ k, (![12, -24, 12] : Fin 3 → ℝ) k * rexp (-(![1, 2, 3] : Fin 3 → ℝ) k * u) =
      w162592 0 u := by
  have hy : 0 ≤ 1 - rexp (-u) := by
    have := exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    linarith
  have h1 : rexp (-1 * u) = rexp (-u) := by rw [neg_one_mul]
  have h2 : rexp (-2 * u) = rexp (-u) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h3 : rexp (-3 * u) = rexp (-u) ^ 3 := by
    rw [pow_succ, sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [w162592, zero_sub, max_eq_left hy, h1, h2, h3]
  ring

theorem w260407 (T v : ℝ) : |4 - w507377 T v| ≤ 12 * rexp (T - v) := by
  rcases le_or_gt v T with h | h
  · rw [w441350 h, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have := Real.one_le_exp (by linarith : 0 ≤ T - v)
    linarith
  · have hy0 : 0 < rexp (T - v) := exp_pos _
    have hy1 : rexp (T - v) < 1 := exp_lt_one_iff.mpr (by linarith)
    have hc : w507377 T v = 4 * (1 - rexp (T - v)) ^ 3 := by
      rw [w507377, max_eq_left (by linarith)]
    rw [hc, abs_le]
    set y := rexp (T - v)
    constructor <;> nlinarith [mul_pos hy0 hy0, mul_pos (mul_pos hy0 hy0) hy0]

theorem w559394 {g : ℝ → ℝ} {M : ℝ} (hg : Continuous g)
    (hM : ∀ v, |g v| ≤ M) (T a : ℝ) :
    IntegrableOn (fun v => g v * (4 - w507377 T v)) (Ioi a) := by
  have w646646 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine Integrable.mono' (((exp_neg_integrableOn_Ioi a one_pos).const_mul (M * 12 * rexp T)))
    ((hg.mul (continuous_const.sub (w558264 T))).aestronglyMeasurable) ?_
  filter_upwards with v
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |g v| * |4 - w507377 T v| ≤ M * (12 * rexp (T - v)) :=
        mul_le_mul (hM v) (w260407 T v) (abs_nonneg _) w646646
    _ = M * 12 * rexp T * rexp (-1 * v) := by
        rw [neg_one_mul, sub_eq_add_neg, Real.exp_add]
        ring

theorem w416066 {g : ℝ → ℝ} {M : ℝ} (hg : Continuous g)
    (hM : ∀ v, |g v| ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    ∫ v in Ioi 0, g v * (4 - w507377 T v) =
      4 * (∫ v in (0 : ℝ)..T, g v) + ∫ u in Ioi 0, g (T + u) * (4 - w507377 0 u) := by
  have hint := w559394 hg hM T 0
  have h1 : ∫ v in Ioc 0 T, g v * (4 - w507377 T v) = 4 * ∫ v in (0 : ℝ)..T, g v := by
    rw [intervalIntegral.integral_of_le hT, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun v w573381 => ?_
    rw [w441350 w573381.2]
    ring
  have h2 : ∫ v in Ioi T, g v * (4 - w507377 T v) =
      ∫ u in Ioi 0, g (T + u) * (4 - w507377 0 u) := by
    rw [w384235 (fun u => g (T + u) * (4 - w507377 0 u)) T]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    rw [show T + (v - T) = v by ring, ← w161461 T (v - T), sub_add_cancel]
  have h0 : ∫ v in Ioi 0, g v * (4 - w507377 T v) =
      (∫ v in Ioc 0 T, g v * (4 - w507377 T v)) + ∫ v in Ioi T, g v * (4 - w507377 T v) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := T)) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hT)),
      Ioc_union_Ioi_eq_Ioi hT]
  rw [h0, h1, h2]

end w883580
