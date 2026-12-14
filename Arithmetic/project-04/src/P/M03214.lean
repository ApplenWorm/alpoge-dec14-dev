module

public import P.M89238
import P.M05623
import P.M52437

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace w357961.w547288
open w903466

private theorem v154376 (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul d

private theorem w736436 (d ϑ : ℝ) : ∫ z, max (-(d * z) - ϑ) 0 ∂gaussianReal 0 1 = w480239 d ϑ := by
  have sym : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  rw [w480239, ← sym, integral_map (by fun_prop) (by fun_prop), sym]
  simp only [mul_neg, neg_neg]

theorem w968456 (d : ℝ) :
    2 * ∫ ϑ in Ioi (0 : ℝ), (w480239 d ϑ + w480239 d ϑ) = d ^ 2 := by
  have anti : Antitone (w480239 d) := fun ϑ w769879 h =>
    integral_mono (w496227.w350915 (v154376 d) _) (w496227.w350915 (v154376 d) _)
      fun z => max_le_max_right 0 (sub_le_sub_left h _)
  have int := w515077 anti (w358454 d) fun _ => le_rfl
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have sq := (w496227.w691042 (by fun_prop) (v154376 d)
    (by simp only [w736436]; exact int.add int)).2
  simp only [w736436, mul_pow, integral_const_mul, second, mul_one] at sq
  exact sq.symm

variable {L : Type*} [w694147 L]

theorem w876408 (y : w560912 L) (ϑ : ℝ) :
    ∫ p, max (p.1 - p.2 - ϑ) 0 ∂w560912.w663959 y 0 = ∫ a, max (a - ϑ) 0 ∂y.v008408 := by
  have e := w560912.w895427 1 0 y y
  rw [w560912.w955736, w560912.w276333, ← w560912.v974325] at e
  rw [e, w560912.v008408, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp

theorem w198750 {y : w560912 L} {d : ℝ} (h : ∀ ϑ, ∫ a, max (a - ϑ) 0 ∂y.v008408 = w480239 d ϑ) :
    y.v008408 = (gaussianReal 0 1).map fun z => d * z := by
  refine w496227.w720294 ((w560912.w292617 y).integrable one_le_two)
    ((integrable_map_measure (by fun_prop) (by fun_prop)).2 (v154376 d)) fun ϑ => ?_
  rw [h, integral_map (by fun_prop) (by fun_prop), w480239]

theorem w510837 (d b : ℝ) : ((gaussianReal 0 1).map fun z => d * z).real (Ici b) = w228818 d b :=
  map_measureReal_apply (by fun_prop) measurableSet_Ici

theorem w917303 {d : ℝ} (hd : d ≠ 0) (b : ℝ) : ((gaussianReal 0 1).map fun z => d * z) {b} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton b)]
  exact Set.Subsingleton.measure_zero (Set.subsingleton_singleton.preimage (mul_right_injective₀ hd)) _

theorem w579368 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {x y : X} {ξ : ℝ≥0}
    (hn : w225675 y = ξ * w225675 x) (hd : dist y x = |(ξ : ℝ) - 1| * w225675 x) : y = ξ • x := by
  have prod := v758105 y x
  have sq := v758105 y (ξ • x)
  rw [hd, mul_pow, sq_abs, hn] at prod
  rw [w659468, w889675, hn] at sq
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination sq - ξ * prod))

end w357961.w547288
