module

public import P.M81603

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace w357961.w371586
open w919496 w560912
variable {L : Type*} [w694147 L]

theorem w399117 (x y : w560912 L) (a b : ℝ) :
    w663959 x y (Ici a ×ˢ Iio b) = ENNReal.ofReal (rel (x.step a) (y.step b)) := by
  have hs : Ici a ×ˢ Iio b = (Ici a ×ˢ univ) \ (Ici a ×ˢ Ici b) := by
    ext; simp +contextual [Prod.le_def]
  rw [← ofReal_measureReal, hs, measureReal_sdiff (prod_mono le_rfl (subset_univ _))
    (measurableSet_Ici.prod measurableSet_Ici), w229428, w076839, rel]

theorem w065896 (x y : w560912 L) (r : ℝ) :
    Measurable fun a => rel (x.step a) (y.step (a - r)) := by
  exact (Antitone.measurable fun a b h => w560912.w472769 (x.anti h)).sub <| Antitone.measurable
    fun a b h => w560912.w472769 (inf_le_inf (x.anti h) (y.anti (by linarith)))

theorem w654182 (x y : w560912 L) (r : ℝ) :
    ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂w663959 x y := by
  set E : Set ((ℝ × ℝ) × ℝ) := {q | q.2 ≤ q.1.1 ∧ q.1.2 < q.2 - r}
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_snd measurable_fst.fst).inter
      (measurableSet_lt measurable_fst.snd (measurable_snd.sub_const r))
  calc _ = ∫⁻ a, w663959 x y ((fun p => (p, a)) ⁻¹' E) := lintegral_congr fun a => by
        rw [← w399117]; rfl
    _ = ∫⁻ p, volume (Prod.mk p ⁻¹' E) ∂w663959 x y := by
        rw [← Measure.prod_apply_symm hE, Measure.prod_apply hE]
    _ = _ := lintegral_congr fun p => by
        have : Prod.mk p ⁻¹' E = Ioc (p.2 + r) p.1 := by
          ext; simp [E, lt_sub_iff_add_lt, and_comm]
        rw [this, Real.volume_Ioc, sub_sub]

theorem w353645 (x y : w560912 L) : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (w663959 x y) :=
  (w317781 x y).sub (w039952 x y)

theorem w378077 (x y : w560912 L) (r : ℝ) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - r) 0) (w663959 x y) :=
  (((w353645 x y).integrable (by norm_num)).sub (integrable_const r)).pos_part

theorem w365884 (x y : w560912 L) (r : ℝ) :
    ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂w663959 x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂w663959 x y := by
  simp [ofReal_integral_eq_lintegral_ofReal (w378077 x y r)
    (ae_of_all _ fun _ => le_max_right _ _)]

theorem w170618 (x y : w560912 L) (r : ℝ) :
    Integrable fun a => rel (x.step a) (y.step (a - r)) :=
  ⟨(w065896 x y r).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => w858848 _ _)).2 (by simp [w654182, ← w365884])⟩

theorem w916921 (x y : w560912 L) (r : ℝ) : 0 ≤ w282760 x y r :=
  integral_nonneg fun _ => w858848 _ _

theorem w212837 (x y : w560912 L) (r : ℝ) :
    ENNReal.ofReal (w282760 x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (w170618 x y r) (ae_of_all _ fun _ => w858848 _ _)

theorem w888895 (x y : w560912 L) (r : ℝ) : w282760 x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂w663959 x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (w916921 x y r)
    (integral_nonneg fun p : ℝ × ℝ => le_max_right (p.1 - p.2 - r) 0),
    w212837, w654182, w365884]

theorem w581343 (x y : w560912 L) : Antitone (w282760 x y) := fun r s h => by
  rw [w888895, w888895]
  exact integral_mono (w378077 x y s) (w378077 x y r)
    fun p => max_le_max (by linarith) le_rfl

theorem w696413 (u : ℝ) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, setLIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : 0 < r) => ENNReal.ofReal_of_nonpos (by linarith))]
    simp
  rw [max_eq_left hu, ← Ioc_union_Ioi_eq_Ioi hu,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    setLIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : u < r) => ENNReal.ofReal_of_nonpos (by linarith)), lintegral_zero, add_zero,
    ← ofReal_integral_eq_lintegral_ofReal
      (by fun_prop : Continuous fun r : ℝ => u - r).integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => sub_nonneg.2 hr.2),
    ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp [integral_id]; ring_nf

theorem w756434 (x y : w560912 L) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2) 0 ^ 2 / 2) (w663959 x y) :=
  (w353645 x y).pos_part.integrable_sq.div_const 2

theorem w748060 (x y : w560912 L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (w282760 x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂w663959 x y) := by
  simp_rw [w212837, w654182]
  rw [lintegral_lintegral_swap (by fun_prop), ofReal_integral_eq_lintegral_ofReal
    (w756434 x y) (ae_of_all _ fun _ => by positivity)]
  simp_rw [w696413]

theorem w119537 (x y : w560912 L) : IntegrableOn (w282760 x y) (Ioi 0) :=
  ⟨(w581343 x y).measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (w916921 x y))).2
      (by simp [w748060])⟩

theorem w799177 (x y : w560912 L) :
    ∫ r in Ioi (0:ℝ), w282760 x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂w663959 x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (w916921 x y))
    (integral_nonneg fun _ => by positivity), ← w748060,
    ofReal_integral_eq_lintegral_ofReal (w119537 x y) (ae_of_all _ (w916921 x y))]

theorem w398145 (x y : w560912 L) :
    w823143 x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), w282760 x y r) + ∫ r in Ioi (0:ℝ), w282760 y x r) := by
  rw [w823143, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r => add_nonneg (w916921 x y r) (w916921 y x r))),
    integral_add (w119537 x y) (w119537 y x)]

theorem w616879 (x y : w560912 L) : w823143 x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂w663959 x y := by
  have hneg : Integrable (fun p : ℝ × ℝ => max (p.2 - p.1) 0 ^ 2 / 2) (w663959 x y) :=
    ((w039952 x y).sub (w317781 x y)).pos_part.integrable_sq.div_const 2
  rw [w398145, w799177 x y, w799177 y x, w240448 x y,
    integral_map measurable_swap.aemeasurable (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (w756434 x y) hneg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  rcases le_total p.1 p.2 with h | h <;> simp [h] <;> ring

end w357961.w371586
