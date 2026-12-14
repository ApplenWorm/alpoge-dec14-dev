module

public import P.M41576

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w138473
open w903466 v767560
variable {K : Type} [Field K] {M : w322504.{0} K}

instance (x y : M.F) : IsFiniteMeasure (w483066 x y) := by unfold w483066; infer_instance

theorem w045709 (x y : M.F) : MemLp (fun t : ℝ => t) 2 (w483066 x y) :=
  (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 ((w560912.w317781 x y).sub (w560912.w039952 x y))

theorem w473059 (x y : M.F) : ∫ t, t ^ 2 ∂w483066 x y = dist x y ^ 2 := by
  rw [w560912.w375710, w483066, integral_map (by fun_prop) (by fun_prop)]

theorem w179914 (x y : M.F) : (w483066 x y).real Set.univ = M.v296260 := by
  rw [w483066, map_measureReal_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, w560912.w650176]
  rfl

theorem w055887 {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) (A : ℝ) :
    Integrable (fun t : ℝ => (max (|t| - A) 0) ^ 2) μ :=
  ((h.abs.sub (memLp_const A)).sup (memLp_const 0)).integrable_sq

theorem w124407 {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) :
    Tendsto (fun A : ℝ => ∫ t, (max (|t| - A) 0) ^ 2 ∂μ) atTop (𝓝 0) := by
  have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun (A : ℝ) (t : ℝ) => (max (|t| - A) 0) ^ 2) (f := fun _ => 0) (fun t => t ^ 2)
    (.of_forall fun A => by fun_prop) ?_ h.integrable_sq (ae_of_all _ fun t => ?_)
  · simpa using this
  · filter_upwards [eventually_ge_atTop 0] with A hA
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs t]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg t)) 2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |t|] with A hA
    rw [max_eq_right (by linarith), zero_pow two_ne_zero]

theorem w869271 (x y : M.F) (A : ℝ) :
    dist x y ^ 2 ≤ 2 * (∫ t, (max (|t| - A) 0) ^ 2 ∂w483066 x y) + 2 * A ^ 2 * M.v296260 := by
  have int := w055887 (w045709 x y) A
  rw [← w473059, ← w179914 x y, mul_comm (2 * A ^ 2), ← smul_eq_mul (Measure.real _ _),
    ← integral_const, ← integral_const_mul, ← integral_add (int.const_mul 2) (integrable_const _)]
  refine integral_mono (w045709 x y).integrable_sq ((int.const_mul 2).add (integrable_const _)) fun t => ?_
  have h₁ : |t| ≤ max (|t| - A) 0 + A := by linarith [le_max_left (|t| - A) 0]
  have h₂ := pow_le_pow_left₀ (abs_nonneg t) h₁ 2
  rw [sq_abs] at h₂
  dsimp only
  nlinarith [sq_nonneg (max (|t| - A) 0 - A)]

theorem w319931 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] (V x : X) :
    w530770 V (x ⊞₂ V) = w530770 V x + w530770 V V := by
  have h₁ := v758105 V (V ⊞₂ x)
  rw [w809199, w909958] at h₁
  rw [w661912, w206583]
  linarith

theorem w234100 (V x y : M.F) (t : ℝ≥0) : w831518 V x y ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ t

theorem w670562 (V x y : M.F) : w831518 V x y ≤ dist (x ⊞₂ V) (y ⊞₂ V) := by
  simpa only [one_smul] using w234100 V x y 1

theorem w025078 {V u u' : M.F} (h : w530770 V (u ⊞₂ u') = w530770 V u + w530770 V u') : w831518 V u u' = dist u u' := by
  simp only [w831518, w609940 V u u' h, ciInf_const]

theorem w838769 {V u u' : M.F} (h : w530770 V (u ⊞₂ u') = w530770 V u + w530770 V u') :
    w831518 V (u ⊞₂ V) (u' ⊞₂ V) = dist u u' := by
  have shift : ∀ (x : M.F) (t : ℝ≥0), (x ⊞₂ V) ⊞₂ t • V = x ⊞₂ (1 + t) • V := fun x t => by
    rw [← w493080, one_smul]
  simp only [w831518, shift, w609940 V u u' h, ciInf_const]

theorem w940390 (V x : M.F) : w831518 V x V = dist x V := w025078 (w319931 V x)

theorem w779071 (V u : M.F) : w483066 (u ⊞₂ V) V = w483066 u 0 := by
  simpa only [w305512] using w672475 V u 0 (by simp)

theorem w185687 (V x u : M.F) :
    w530770 x u - w530770 V u ≤ (dist x V ^ 2 + w225675 u ^ 2 - w831518 V x (u ⊞₂ V) ^ 2) / 2 := by
  have h₁ := pow_le_pow_left₀ (w794165 V x (u ⊞₂ V)) (w710531 V x (u ⊞₂ V)) 2
  rw [v758105, w909958] at h₁
  have h₂ := w828581 x u V
  rw [v758105, w044525 V u]
  linarith

theorem w075345 {V x y z : M.F} (h : w530770 V (x ⊞₂ y) = w530770 V x + w530770 V y) (e : x ⊞₂ y = z ⊞₂ V) :
    dist z V ^ 2 = 2 * dist x V ^ 2 + 2 * dist y V ^ 2 - dist x y ^ 2 := by
  have h₁ := w609940 V z V (w319931 V z) 1
  have two : V ⊞₂ V = (2 : ℝ≥0) • V := by
    simpa only [one_smul, one_add_one_eq_two] using w224828 1 1 V
  rw [one_smul, ← e, two] at h₁
  rw [← h₁, v758105, w909958, w889675, w659468, w044525 _ V, h, v758105, v758105, v758105,
    w044525 x V, w044525 y V]
  push_cast
  ring

theorem w417092 {V x y z : M.F} (e : x ⊞₂ y = z ⊞₂ V) : w831518 V z x ≤ dist y V := by
  refine (w670562 V z x).trans ?_
  rw [← e]
  simpa only [dist_self, zero_add] using w933315 x y x V

end w357961.w080701.w138473
