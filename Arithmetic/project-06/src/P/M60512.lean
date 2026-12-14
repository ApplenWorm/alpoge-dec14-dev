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
  have h := measureReal_union (μ := w663959 x y) (s₁ := Ici a ×ˢ Iio b) (s₂ := Ici a ×ˢ Ici b)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, w229428, w076839] at h
  rw [rel, h, add_sub_cancel_right, ofReal_measureReal]

theorem w065896 (x y : w560912 L) (r : ℝ) : Measurable fun a => rel (x.step a) (y.step (a - r)) := by
  have m₁ : Antitone fun a => val (x.step a) := fun a b h => w919496.w472769 (x.anti h)
  have m₂ : Antitone fun a => val (x.step a ⊓ y.step (a - r)) := fun a b h =>
    w919496.w472769 (inf_le_inf (x.anti h) (y.anti (sub_le_sub_right h r)))
  exact m₁.measurable.sub m₂.measurable

theorem w654182 (x y : w560912 L) (r : ℝ) : ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂w663959 x y := by
  have hs : MeasurableSet {q : ℝ × ℝ × ℝ | q.1 ≤ q.2.1 ∧ q.2.2 < q.1 - r} := by measurability
  have swap := (Measure.prod_apply (μ := volume) (ν := w663959 x y) hs).symm.trans (Measure.prod_apply_symm hs)
  simp only [← w399117]
  refine swap.trans (lintegral_congr fun p => ?_)
  rw [show p.1 - p.2 - r = p.1 - (p.2 + r) by ring, ← Real.volume_Ioc]
  congr 1
  ext a
  simp [and_comm, lt_sub_iff_add_lt]

theorem w353645 (x y : w560912 L) : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (w663959 x y) :=
  (w317781 x y).sub (w039952 x y)

theorem w378077 (x y : w560912 L) (r : ℝ) : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - r) 0) (w663959 x y) :=
  (((w353645 x y).integrable one_le_two).sub (integrable_const r)).pos_part

theorem w365884 (x y : w560912 L) (r : ℝ) : ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂w663959 x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂w663959 x y := by
  rw [ofReal_integral_eq_lintegral_ofReal (w378077 x y r) (.of_forall fun p => le_max_right _ _)]
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_left]

theorem w170618 (x y : w560912 L) (r : ℝ) : Integrable fun a => rel (x.step a) (y.step (a - r)) := by
  refine ⟨(w065896 x y r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun a => w858848 _ _), w654182, ← w365884]
  exact ENNReal.ofReal_lt_top

theorem w916921 (x y : w560912 L) (r : ℝ) : 0 ≤ w282760 x y r := integral_nonneg fun _ => w858848 _ _

theorem w212837 (x y : w560912 L) (r : ℝ) :
    ENNReal.ofReal (w282760 x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (w170618 x y r) (.of_forall fun _ => w858848 _ _)

theorem w888895 (x y : w560912 L) (r : ℝ) : w282760 x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂w663959 x y := by
  refine (ENNReal.ofReal_eq_ofReal_iff (w916921 x y r) (integral_nonneg fun p => le_max_right _ _)).1 ?_
  rw [w212837, w654182]
  exact (w365884 x y r).symm

theorem w581343 (x y : w560912 L) : Antitone (w282760 x y) := fun r r' h =>
  integral_mono (w170618 x y r') (w170618 x y r) fun a =>
    w895721 _ (y.anti (sub_le_sub_left h a))

theorem w696413 (u : ℝ) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  have cut : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ∫⁻ r in Ioc (0:ℝ) (max u 0), ENNReal.ofReal (u - r) := by
    rw [← Ioc_union_Ioi_eq_Ioi (le_max_right u 0), lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      setLIntegral_eq_zero measurableSet_Ioi, add_zero]
    exact fun r hr => ENNReal.ofReal_of_nonpos (sub_nonpos.2 ((le_max_left u 0).trans (le_of_lt hr)))
  rcases le_total u 0 with h | h
  · simp [cut, h]
  · rw [cut, max_eq_left h, ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => sub_nonneg.2 hr.2),
      ← intervalIntegral.integral_of_le h]
    congr 1
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp
    ring

theorem w756434 (x y : w560912 L) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2) 0 ^ 2 / 2) (w663959 x y) :=
  (w353645 x y).pos_part.integrable_sq.div_const 2

theorem w748060 (x y : w560912 L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (w282760 x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂w663959 x y) := by
  simp only [w212837, w654182]
  rw [lintegral_lintegral_swap (by fun_prop),
    ofReal_integral_eq_lintegral_ofReal (w756434 x y) (.of_forall fun p => by positivity)]
  simp only [w696413]

theorem w119537 (x y : w560912 L) : IntegrableOn (w282760 x y) (Ioi 0) := by
  refine ⟨(w581343 x y).measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (w916921 x y)), w748060]
  exact ENNReal.ofReal_lt_top

theorem w799177 (x y : w560912 L) :
    ∫ r in Ioi (0:ℝ), w282760 x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂w663959 x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (w916921 x y)) (integral_nonneg fun p => by positivity),
    ← w748060, ofReal_integral_eq_lintegral_ofReal (w119537 x y) (.of_forall (w916921 x y))]

theorem w398145 (x y : w560912 L) :
    w823143 x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), w282760 x y r) + ∫ r in Ioi (0:ℝ), w282760 y x r) := by
  rw [w823143, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r => add_nonneg (w916921 _ _ _) (w916921 _ _ _))),
    integral_add (w119537 x y) (w119537 y x)]

theorem w616879 (x y : w560912 L) : w823143 x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂w663959 x y := by
  have int := w756434 y x
  rw [w240448 x y] at int
  have w318804 : Integrable (fun p : ℝ × ℝ => max (p.2 - p.1) 0 ^ 2 / 2) (w663959 x y) := int.comp_measurable measurable_swap
  rw [w398145, w799177, w799177, w240448 x y, integral_map (by fun_prop) (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (w756434 x y) w318804, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  rcases le_total p.1 p.2 with h | h
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring

end w357961.w371586
