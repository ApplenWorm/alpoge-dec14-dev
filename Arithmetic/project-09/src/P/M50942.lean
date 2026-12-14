import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.w648255

open w439130.w772194

variable {N n : ℕ}

private lemma w124187 (c : ℂ) (V : v506607 N) : w142498 (c • V) = ‖c‖ ^ 2 * w142498 V := by
  simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma w534565 (W V : v506607 N) : w142498 (W + V) + w142498 (W - V) = 2 * w142498 W + 2 * w142498 V := by
  simp only [w142498, Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := parallelogram_law_with_norm ℝ (W i) (V i)
  simp only [sq]
  linarith

private lemma w724379 (a b : ℂ) : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := parallelogram_law_with_norm ℝ a b
  simp only [sq]
  linarith

theorem w211992 (y V : v506607 N) (c : ℂ) : w189011 y (c • V) = ‖c‖ ^ 2 * w189011 y V := by
  simp only [w189011, w124187, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma w305453 (y W V : v506607 N) :
    w189011 y (W + V) + w189011 y (W - V) = 2 * w189011 y W + 2 * w189011 y V := by
  have hn := w534565 W V
  have hd := w724379 (star y ⬝ᵥ W) (star y ⬝ᵥ V)
  rw [← dotProduct_add, ← dotProduct_sub] at hd
  simp only [w189011, div_eq_mul_inv]
  linear_combination (w142498 y * (w142498 y ^ 2)⁻¹) * hn - (w142498 y ^ 2)⁻¹ * hd

private lemma w346811 (y : v506607 N) : Continuous fun V : v506607 N => w189011 y V := by
  unfold w189011 w142498
  refine Continuous.div_const (Continuous.sub ?_ ?_) _
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2)
  · exact ((Continuous.dotProduct continuous_const continuous_id).norm).pow 2

private lemma w111541 (f : ℂ → ℝ) (s : ℝ) :
    Real.circleAverage (fun t => f (-t)) 0 s = Real.circleAverage f 0 s := by
  have h : ∀ θ : ℝ, circleMap 0 s (θ + Real.pi) = -circleMap 0 s θ := by
    intro θ
    simp only [circleMap, zero_add]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [Real.circleAverage_eq_integral_add Real.pi (f := f), Real.circleAverage_def]
  simp_rw [h]

theorem w195942 (y W U : v506607 N) (s : ℝ) :
    CircleIntegrable (fun t : ℂ => w189011 y (W + t • U)) 0 s ∧
    Real.circleAverage (fun t : ℂ => w189011 y (W + t • U)) 0 s = w189011 y W + s ^ 2 * w189011 y U := by
  set f : ℂ → ℝ := fun t => w189011 y (W + t • U) with hf
  have hcont : Continuous f := (w346811 y).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hint : ∀ g : ℂ → ℝ, Continuous g → CircleIntegrable g 0 s := fun g hg =>
    hg.continuousOn.circleIntegrable'
  refine ⟨hint f hcont, ?_⟩
  have hsum : Real.circleAverage (fun t => f t + f (-t)) 0 s = 2 * w189011 y W + 2 * s ^ 2 * w189011 y U := by
    refine Real.circleAverage_const_on_circle fun t ht => ?_
    have w082701 : ‖t‖ = |s| := by simpa using ht
    have h1 : f (-t) = w189011 y (W - t • U) := by simp only [hf, neg_smul, ← sub_eq_add_neg]
    rw [h1, hf]
    simp only
    rw [w305453, w211992, w082701, sq_abs]
    ring
  rw [Real.circleAverage_fun_add (hint f hcont) (hint (fun t => f (-t)) (hcont.comp continuous_neg)),
    w111541 f s] at hsum
  linarith

theorem w142022 {y W U : v506607 N} {c e : ℂ → ℝ} {s ε G θ c₀ e₀ K₁ K₂ : ℝ} (hε : 0 ≤ ε)
    (hc : CircleIntegrable c 0 s) (he : CircleIntegrable e 0 s)
    (w169087 : ∀ t ∈ sphere (0 : ℂ) |s|, w189011 y (W + t • U) - c t - ε * e t ≤ G + θ)
    (w116191 : Real.circleAverage c 0 s ≤ c₀ + s ^ 2 * K₁) (w217399 : Real.circleAverage e 0 s ≤ e₀ + s ^ 2 * K₂) :
    w189011 y W + s ^ 2 * w189011 y U - c₀ - s ^ 2 * K₁ - ε * (e₀ + s ^ 2 * K₂) ≤ G + θ := by
  obtain ⟨hf, w130404⟩ := w195942 y W U s
  have w359727 : CircleIntegrable (fun t => ε * e t) 0 s := by
    exact IntervalIntegrable.const_mul he ε
  have hfc : CircleIntegrable (fun t => w189011 y (W + t • U) - c t) 0 s := hf.sub hc
  have hg : CircleIntegrable (fun t => w189011 y (W + t • U) - c t - ε * e t) 0 s := hfc.sub w359727
  have hle := Real.circleAverage_mono_on_of_le_circle hg w169087
  rw [Real.circleAverage_fun_sub hfc w359727, Real.circleAverage_fun_sub hf hc, w130404] at hle
  have w387345 : Real.circleAverage (fun t => ε * e t) 0 s = ε * Real.circleAverage e 0 s := by
    simpa only [smul_eq_mul] using Real.circleAverage_fun_smul (a := ε) (f := e) (c := 0) (R := s)
  rw [w387345] at hle
  have := mul_le_mul_of_nonneg_left w217399 hε
  linarith

end w439130.w772194.w648255
