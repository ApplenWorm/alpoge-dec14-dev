module

public import P.M56433
public import P.M83020

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology Set

theorem w179335 {u : ℝ} (hu : 0 ≤ u) :
    w162592 0 u = 12 * rexp (-(1 * u)) - 24 * rexp (-(2 * u)) + 12 * rexp (-(3 * u)) := by
  have h1 : 0 ≤ 1 - rexp (-u) := by
    have := Real.exp_le_one_iff.2 (by linarith : -u ≤ 0)
    linarith
  have e1 : rexp (-(1 * u)) = rexp (-u) ^ 1 := by exact_mod_cast w984127 1 u
  have e2 : rexp (-(2 * u)) = rexp (-u) ^ 2 := by exact_mod_cast w984127 2 u
  have w694113 : rexp (-(3 * u)) = rexp (-u) ^ 3 := by exact_mod_cast w984127 3 u
  simp only [w162592, zero_sub, max_eq_left h1, e1, e2, w694113]
  ring

theorem w453012 {u : ℝ} (hu : 0 ≤ u) :
    (∑ k : Fin 3, (![12, -24, 12] : Fin 3 → ℝ) k * rexp (-(![1, 2, 3] : Fin 3 → ℝ) k * u)) =
      w162592 0 u := by
  rw [w179335 hu, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, neg_mul]
  ring

theorem w587679 : ∫ u in Ioi (0 : ℝ), w162592 0 u = 4 := by
  have hE : ∀ σ : ℝ, 0 < σ →
      Integrable (fun u : ℝ => rexp (-(σ * u))) (volume.restrict (Ioi 0)) :=
    fun σ hσ => w827758 hσ
  rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => w179335 (le_of_lt hu),
    integral_add, integral_sub]
  · simp only [integral_const_mul, w831207 (by norm_num : (0 : ℝ) < 1),
      w831207 (by norm_num : (0 : ℝ) < 2),
      w831207 (by norm_num : (0 : ℝ) < 3)]
    norm_num
  all_goals first
    | exact (hE _ (by norm_num)).const_mul _
    | exact ((hE _ (by norm_num)).const_mul _).sub ((hE _ (by norm_num)).const_mul _)

theorem w072564 (T : ℝ) {t A B : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : Continuous f) (hfb : ∀ v, 0 ≤ v → |f v| ≤ A + B * v) :
    IntegrableOn (fun v => w162592 T v * f v) (Ioi t) := by
  have hc := w962604 T
  refine IntegrableOn.mono_set ?_ (Set.Ioi_subset_Ioi ht)
  refine (((w827758 one_pos).const_mul (12 * rexp T * A)).add
    ((w379520 one_pos).const_mul (12 * rexp T * B))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v w573381
  have hv' : (0 : ℝ) < v := w573381
  obtain ⟨d0, d1⟩ := w073138 T v
  have hfv := hfb v hv'.le
  have hAB : 0 ≤ A + B * v := (abs_nonneg _).trans hfv
  have hex : rexp (T - v) = rexp T * rexp (-v) := by rw [sub_eq_add_neg, Real.exp_add]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg d0]
  simp only [Pi.add_apply, one_mul]
  calc w162592 T v * |f v| ≤ (12 * rexp (T - v)) * (A + B * v) :=
        mul_le_mul d1 hfv (abs_nonneg _) (by positivity)
    _ = 12 * rexp T * A * rexp (-v) + 12 * rexp T * B * (v * rexp (-v)) := by rw [hex]; ring

theorem w707848 {v : ℝ} (w573381 : 0 ≤ v) :
    |v + w254366 v| ≤ 0 + 2 * v := by
  have h := w147915 v
  rw [abs_of_nonneg w573381] at h
  calc |v + w254366 v| ≤ |v| + |w254366 v| := abs_add_le _ _
    _ ≤ 0 + 2 * v := by rw [abs_of_nonneg w573381]; linarith

end w883580
