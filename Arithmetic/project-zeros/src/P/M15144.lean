module

public import P.M41576

import P.M11502

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w080701.w138473
open w903466 v767560

variable {K : Type} [Field K] {M : w322504.{0} K}

private theorem w831862 (t A : ℝ) : max (|t| - A) 0 ^ 2 ≤ 2 * t ^ 2 + 2 * A ^ 2 := by
  rcases le_total (|t| - A) 0 with h | h <;> simp only [max_eq_right, max_eq_left, h] <;>
    nlinarith [sq_nonneg t, sq_nonneg A, sq_abs t, sq_nonneg (|t| + A)]

private theorem w929029 (t A : ℝ) : t ^ 2 ≤ 2 * max (|t| - A) 0 ^ 2 + 2 * A ^ 2 := by
  have h1 : |t| ≤ max (|t| - A) 0 + |A| := by linarith [le_max_left (|t| - A) 0, le_abs_self A]
  nlinarith [sq_abs t, sq_abs A, sq_nonneg (max (|t| - A) 0 - |A|),
    pow_le_pow_left₀ (abs_nonneg t) h1 2]

private theorem w616704 (a b : M.F) : dist a b ^ 2 = w225675 a ^ 2 + w225675 b ^ 2 - 2 * w530770 a b := by
  unfold w530770; ring

instance (x y : M.F) : IsFiniteMeasure (w483066 x y) := by unfold w483066; infer_instance

theorem w045709 (x y : M.F) : MemLp (fun t : ℝ => t) 2 (w483066 x y) :=
  (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2
    ((w560912.w317781 x y).sub (w560912.w039952 x y))

theorem w473059 (x y : M.F) : ∫ t, t ^ 2 ∂w483066 x y = dist x y ^ 2 := by
  rw [w483066, integral_map (by fun_prop) (by fun_prop), w560912.w375710]

theorem w179914 (x y : M.F) : (w483066 x y).real Set.univ = M.v296260 := by
  rw [w483066, map_measureReal_apply (by fun_prop) .univ, Set.preimage_univ, w560912.w650176]; rfl

theorem w055887 {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ)
    (A : ℝ) : Integrable (fun t : ℝ => (max (|t| - A) 0) ^ 2) μ :=
  ((((memLp_two_iff_integrable_sq (by fun_prop)).1 h).const_mul 2).add
    (integrable_const (2 * A ^ 2))).mono' (by fun_prop) (.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact w831862 t A)

theorem w124407 {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) :
    Tendsto (fun A : ℝ => ∫ t, (max (|t| - A) 0) ^ 2 ∂μ) atTop (𝓝 0) := by
  simpa using tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ))
    (fun t : ℝ => t ^ 2)
    (.of_forall fun A => by fun_prop)
    ((eventually_ge_atTop 0).mono fun A hA => .of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs t]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg t)) 2)
    ((memLp_two_iff_integrable_sq (by fun_prop)).1 h)
    (.of_forall fun t => tendsto_const_nhds.congr' ((eventually_ge_atTop |t|).mono fun A hA => by
      simp [max_eq_right (by linarith : |t| - A ≤ 0)]))

theorem w869271 (x y : M.F) (A : ℝ) :
    dist x y ^ 2 ≤ 2 * (∫ t, (max (|t| - A) 0) ^ 2 ∂w483066 x y) + 2 * A ^ 2 * M.v296260 := by
  have hint := w055887 (w045709 x y) A
  have := integral_mono ((memLp_two_iff_integrable_sq (by fun_prop)).1 (w045709 x y))
    ((hint.const_mul 2).add (integrable_const (2 * A ^ 2))) fun t => w929029 t A
  simp only [Pi.add_apply] at this
  rw [w473059, integral_add (hint.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul, w179914] at this; linarith

theorem w319931 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] (V x : X) :
    w530770 V (x ⊞₂ V) = w530770 V x + w530770 V V := by
  rw [w661912 x V]; unfold w530770; rw [w809199, w909958, dist_self]; unfold w530770; ring

theorem w234100 (V x y : M.F) (t : ℝ≥0) : w831518 V x y ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t

theorem w670562 (V x y : M.F) : w831518 V x y ≤ dist (x ⊞₂ V) (y ⊞₂ V) := by
  simpa using w234100 V x y 1

theorem w025078 {V u u' : M.F} (h : w530770 V (u ⊞₂ u') = w530770 V u + w530770 V u') :
    w831518 V u u' = dist u u' := by
  unfold w831518; simp_rw [w322504.w116094 h]; exact ciInf_const

theorem w838769 {V u u' : M.F} (h : w530770 V (u ⊞₂ u') = w530770 V u + w530770 V u') :
    w831518 V (u ⊞₂ V) (u' ⊞₂ V) = dist u u' := by
  unfold w831518
  simp_rw [show ∀ (t : ℝ≥0) (w : M.F), (w ⊞₂ V) ⊞₂ t • V = w ⊞₂ (1 + t) • V from fun t w => by
    simpa using w493080 w V 1 t, w322504.w116094 h]
  exact ciInf_const

theorem w940390 (V x : M.F) : w831518 V x V = dist x V := w025078 (w319931 V x)

theorem w779071 (V u : M.F) : w483066 (u ⊞₂ V) V = w483066 u 0 := by
  have h0 : w560912.w663959 u (0 : M.F) = (w560912.v008408 u).map (fun a => (a, (0 : ℝ))) :=
    w371586.w109970 measurable_const fun b => by
      by_cases hb : b ≤ 0 <;> simp_all [w560912.w767154]
  unfold w483066
  rw [w661912 u V, w560912.w240448 V (V ⊞₂ u), w560912.w693026, h0, ← w560912.w362420 V u]
  repeat rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; simp

theorem w185687 (V x u : M.F) :
    w530770 x u - w530770 V u ≤ (dist x V ^ 2 + w225675 u ^ 2 - w831518 V x (u ⊞₂ V) ^ 2) / 2 := by
  have := pow_le_pow_left₀ (w794165 V x (u ⊞₂ V)) (w710531 V x (u ⊞₂ V)) 2
  linarith [w616704 x (u ⊞₂ V), w616704 x V, w909958 u V, w903466.w828581 x u V, w044525 V u]

theorem w075345 {V x y z : M.F} (h : w530770 V (x ⊞₂ y) = w530770 V x + w530770 V y)
    (e : x ⊞₂ y = z ⊞₂ V) : dist z V ^ 2 = 2 * dist x V ^ 2 + 2 * dist y V ^ 2 - dist x y ^ 2 := by
  have h1 := w322504.w116094 (w319931 V z) 1
  rw [one_smul, ← e, show V ⊞₂ V = (2 : ℝ≥0) • V by
    simpa [one_add_one_eq_two] using w224828 (1 : ℝ≥0) 1 V] at h1
  rw [← h1, w616704, w616704 x V, w616704 y V, w616704 x y, w909958, ← w206583 ((2 : ℝ≥0) • V), w335579,
    w659468, w206583, w044525 (x ⊞₂ y) V, h, w044525 x V, w044525 y V]
  push_cast; ring

theorem w417092 {V x y z : M.F} (e : x ⊞₂ y = z ⊞₂ V) : w831518 V z x ≤ dist y V :=
  (w670562 V z x).trans (by rw [← e]; simpa using w933315 x y x V)

end w357961.w080701.w138473
