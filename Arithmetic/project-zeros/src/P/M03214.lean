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
  ((memLp_id_gaussianReal 1).integrable (by norm_num)).const_mul d

private theorem w736436 (d ϑ : ℝ) : ∫ z, max (-(d * z) - ϑ) 0 ∂gaussianReal 0 1 = w480239 d ϑ := by
  have h := integral_map (μ := gaussianReal 0 1) (φ := (-·)) (f := fun z => max (d * z - ϑ) 0)
    (by fun_prop) (by fun_prop)
  simp_all [w480239, gaussianReal_map_neg]

theorem w968456 (d : ℝ) :
    2 * ∫ ϑ in Ioi (0 : ℝ), (w480239 d ϑ + w480239 d ϑ) = d ^ 2 := by
  have cut := w496227.w350915 (v154376 d)
  have one : IntegrableOn (w480239 d) (Ioi 0) := w515077
    (fun a b hab => integral_mono (cut b) (cut a) fun z => by dsimp; gcongr)
    (w358454 d) fun _ => le_rfl
  have key := w496227.w691042 (μ := gaussianReal 0 1) (X := (d * ·)) (by fun_prop)
    (v154376 d) (by simp only [w736436]; exact one.add one)
  have w066881 : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_id_gaussianReal] using
      (variance_of_integral_eq_zero (μ := gaussianReal 0 1) aemeasurable_id integral_id_gaussianReal).symm
  simp only [w736436, mul_pow, integral_const_mul, w066881, mul_one] at key
  exact key.2.symm

variable {L : Type*} [w694147 L]

theorem w876408 (y : w560912 L) (ϑ : ℝ) :
    ∫ p, max (p.1 - p.2 - ϑ) 0 ∂w560912.w663959 y 0 = ∫ a, max (a - ϑ) 0 ∂y.v008408 := by
  have e : w560912.w663959 y 0 = y.v008408.map fun a => (a, 0) := w560912.w562734 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), w560912.w767154]
    split_ifs with hb <;> simp [hb, ← w560912.w212221, w694147.val_bot, preimage, Ici_def]
  rw [e, integral_map (by fun_prop) (by fun_prop)]
  simp

theorem w198750 {y : w560912 L} {d : ℝ} (h : ∀ ϑ, ∫ a, max (a - ϑ) 0 ∂y.v008408 = w480239 d ϑ) :
    y.v008408 = (gaussianReal 0 1).map fun z => d * z := by
  have int : Integrable (fun a => a) y.v008408 := w560912.w687610 y y ▸
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 (w560912.w811940 y y)
  refine w496227.w720294 int
    ((integrable_map_measure (by fun_prop) (by fun_prop)).2 (v154376 d)) fun r => ?_
  rw [h, integral_map (by fun_prop) (by fun_prop), w480239]

theorem w510837 (d b : ℝ) : ((gaussianReal 0 1).map fun z => d * z).real (Ici b) = w228818 d b :=
  map_measureReal_apply (by fun_prop) measurableSet_Ici

theorem w917303 {d : ℝ} (hd : d ≠ 0) (b : ℝ) : ((gaussianReal 0 1).map fun z => d * z) {b} = 0 := by
  rw [gaussianReal_map_const_mul]
  exact gaussianReal_absolutelyContinuous _ (by simp [← NNReal.coe_ne_zero, hd]) Real.volume_singleton

theorem w579368 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {x y : X} {ξ : ℝ≥0}
    (hn : w225675 y = ξ * w225675 x) (hd : dist y x = |(ξ : ℝ) - 1| * w225675 x) : y = ξ • x := by
  have h := w659468 ξ y x
  simp only [w530770, w889675, hn, hd, mul_pow, sq_abs] at h
  exact dist_eq_zero.1 (sq_eq_zero_iff.1 (by linear_combination -2 * h))

end w357961.w547288
