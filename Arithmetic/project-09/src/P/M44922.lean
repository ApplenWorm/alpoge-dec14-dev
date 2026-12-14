import Mathlib
import P.M61363
import P.M13091
import P.M20048
import P.M46207
import P.M93688
import P.M18110
import P.M38518

open MeasureTheory Metric Set MvPolynomial
open scoped ContDiff
open w439130.w772194.w187975.w907629 w439130.w772194.w187975.w051002
  w439130.w772194.w187975.w316125 w439130.w772194.w187975.w113830
  w439130.w772194.w187975.w451136 w439130.w772194.w187975.w317737

namespace w439130.w772194

theorem w142506 : w187975 := by
  intro d w b hw hb hsub
  have hB0 : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hBt : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hconst : ∀ y : EuclideanSpace ℝ (Fin 0), w y = w 0 := fun y => by rw [Subsingleton.elim y 0]
    simp only [hconst]
    rw [setAverage_const hB0 hBt]
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ (by rw [measureReal_def]; exact ENNReal.toReal_pos hB0 hBt)]
  refine w192235 w hw hb fun P hP => ?_
  have hPc := (w612280 P).continuous
  have hint : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) => eval (fun i => y i) P) (ball 0 1) :=
    hPc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set ball_subset_closedBall
  have hsplit : ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 1, eval (fun i => y i) P =
      (∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 1, (eval (fun i => y i) P - w 0)) +
        w 0 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [integral_sub hint (integrableOn_const hBt), setIntegral_const, smul_eq_mul]; ring
  rw [hsplit, mul_comm (volume.real _)]
  refine le_add_of_nonneg_left ?_
  rw [w261774 hd (fun y => eval (fun i => y i) P - w 0)
    (hPc.sub continuous_const)]
  refine setIntegral_nonneg measurableSet_Ioo fun t ht => mul_nonneg (pow_nonneg ht.1.le _) ?_
  obtain ⟨h, hh, w002306⟩ := w947953 hd P ht.1
  have hS : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      t • x.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) t := by
    intro x; simp [norm_smul, abs_of_pos ht.1]
  have hcmp : w 0 ≤ eval (fun i => (0 : EuclideanSpace ℝ (Fin d)) i) h :=
    w499578 hd w _ ht.1
      (hw.mono (closedBall_subset_closedBall ht.2.le))
      (fun y hy => hsub y (ball_subset_ball ht.2.le hy)) (w612280 h)
      (fun y => by rw [w389972, hh, map_zero])
      (fun y hy => by
        rw [w002306 y hy]
        exact hP y (sphere_subset_closedBall.trans (closedBall_subset_closedBall ht.2.le) hy))
      0 (mem_closedBall_self ht.1.le)
  have hcont : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      eval (fun i => (t • x.1) i) h :=
    (w612280 h).continuous.comp (continuous_subtype_val.const_smul t)
  have hI : Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => eval (fun i => (t • x.1) i) h)
      volume.toSphere :=
    (hcont.continuousOn.integrableOn_compact isCompact_univ).integrable_of_forall_notMem_eq_zero
      (fun x hx => absurd (mem_univ x) hx)
  have heq : ∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (fun y => eval (fun i => y i) P - w 0) (t • x.1) ∂volume.toSphere =
      (volume.toSphere : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).real univ *
        (eval 0 h - w 0) := by
    calc _ = ∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (eval (fun i => (t • x.1) i) h - w 0) ∂volume.toSphere :=
          integral_congr_ae (ae_of_all _ fun x => by simp only [w002306 _ (hS x)])
      _ = _ := by
          rw [integral_sub hI (integrable_const _), w672991 hd h hh t,
            integral_const, smul_eq_mul]
          ring
  rw [heq]
  exact mul_nonneg measureReal_nonneg (sub_nonneg.2 (by simpa using hcmp))

end w439130.w772194
