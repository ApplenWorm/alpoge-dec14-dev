module

public import P.M68708

@[expose] public section

open Filter Topology ProbabilityTheory MeasureTheory
noncomputable section
namespace w357961.v174784.w740556

theorem w483896 (σ β : ℝ) : w761973 σ β 0 =
    Real.exp (σ ^ 2 / 2 + β) + ∫ z, max (1 - Real.exp (σ * z + β)) 0 ∂gaussianReal 0 1 := by
  have hE : Integrable (fun z => Real.exp (σ * z + β)) (gaussianReal 0 1) := by
    simpa [Real.exp_add] using
      (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) σ).mul_const (Real.exp β)
  have hm : ∫ z, Real.exp (σ * z + β) ∂gaussianReal 0 1 = Real.exp (σ ^ 2 / 2 + β) := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) σ
    simp only [mgf] at h
    simp_rw [Real.exp_add, integral_mul_const, h]
    simp
  rw [w761973, ← hm, ← integral_add hE]
  · congr 1; funext z
    rw [Real.exp_monotone.map_max, ← max_add_add_left]
    simp [max_comm]
  exact ((integrable_const 1).sub hE).pos_part

theorem w674534 (σ b : ℝ) :
    Tendsto (fun Ξ : ℕ => w761973 (Ξ * σ) (-(Ξ * b)) 0 - Real.exp (Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b)) atTop
      (𝓝 (1 - w051151 σ b)) := by
  have hS : MeasurableSet {z : ℝ | b ≤ σ * z} := measurableSet_le (by fun_prop) (by fun_prop)
  have hF : ∀ Ξ : ℕ, w761973 (Ξ * σ) (-(Ξ * b)) 0 - Real.exp (Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b) =
      ∫ z, max (1 - Real.exp (Ξ * (σ * z - b))) 0 ∂gaussianReal 0 1 := by
    intro Ξ
    rw [w483896, show ((Ξ : ℝ) * σ) ^ 2 / 2 + -(Ξ * b) = Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b by ring,
      add_sub_cancel_left]
    congr 1; funext z
    rw [show (Ξ : ℝ) * σ * z + -(Ξ * b) = Ξ * (σ * z - b) by ring]
  rw [w051151, ← probReal_compl_eq_one_sub hS, ← integral_indicator_one hS.compl]
  simp_rw [hF]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun Ξ => by fun_prop)
    (integrable_const 1) (fun Ξ => Eventually.of_forall fun z => ?_)
    (Eventually.of_forall fun z => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [Real.exp_pos (Ξ * (σ * z - b))]) zero_le_one
  by_cases h : b ≤ σ * z
  · have h0 : ∀ Ξ : ℕ, max (1 - Real.exp (Ξ * (σ * z - b))) 0 = 0 := fun Ξ => max_eq_right
      (by linarith [Real.one_le_exp (mul_nonneg (Nat.cast_nonneg Ξ) (sub_nonneg.2 h))])
    simpa [h0, h] using tendsto_const_nhds
  · simpa [h] using ((tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.2 (not_le.1 h))))).max
      (tendsto_const_nhds (x := (0 : ℝ)))

theorem w298126 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : w051151 σ b < 1 := by
  have hc : {z : ℝ | b ≤ σ * z}ᶜ = Set.Iio (b / σ) := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le, Set.mem_Iio, lt_div_iff₀ hσ,
      mul_comm z]
  have hpos : 0 < (gaussianReal 0 1).real {z : ℝ | b ≤ σ * z}ᶜ := by
    rw [hc, measureReal_def]
    refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
    simpa using gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  rw [probReal_compl_eq_one_sub (measurableSet_le (by fun_prop) (by fun_prop))] at hpos
  unfold w051151; linarith

end w357961.v174784.w740556
