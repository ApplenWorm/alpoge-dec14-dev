module
public import P.M55102
public import P.M54962

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

theorem w249479 : w177880 := by
  intro C hC w903318 w246785 hLP w095606 w903072 w821411
  obtain ⟨U, b', w721042, w315701, w015004, w531711⟩ := hLP
  have w784561 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hmax : max (C : ℝ) 1 = C := max_eq_left w784561
  intro M w hM hw hinv m γ hinj
  obtain ⟨u, b, hu, hwu, hb⟩ := hw
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have hY : 0 < 1 / (4 * (M : ℝ) ^ 2) := by positivity
    have w722820 : 1 / (4 * (M : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    have w853905 : (M : ℝ) * (1 / (4 * (M : ℝ) ^ 2)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      nlinarith
    have h1 : 0 ≤ log ((C : ℝ) / (1 / (4 * (M : ℝ) ^ 2)) ^ 12) :=
      Real.log_nonneg ((one_le_div (pow_pos hY 12)).mpr
        ((pow_le_one₀ hY.le w722820).trans w784561))
    have h2 : 0 ≤ log (1 / (M * (1 / (4 * (M : ℝ) ^ 2)))) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr w853905)
    refine w821411 C hC M 0 (1 / (4 * (M : ℝ) ^ 2)) 0 0 hM
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)) le_rfl fun D _ ↦ ?_
    simp only [zero_mul, Nat.zero_div, Nat.cast_zero, mul_zero, zero_add, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg zero_le_two h1) (mul_nonneg (by positivity) h2))
  have hu0 : AnalyticAt ℂ u 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hb
    exact w609742.w815955 ε _ u (fun q hq ↦ hball (by simpa using hq)) 0
      (Metric.mem_ball_self hε)
  have w160203 : exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) < 1 := by
    have : 0 < 1 / (8 * (M : ℝ) ^ 2) := by positivity
    calc _ < exp 0 := exp_lt_exp.mpr (by nlinarith [pi_pos])
      _ = 1 := exp_zero
  obtain ⟨B, A, hB0, hA, hAB⟩ := w095606 u (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))) hu hu0 w160203
  obtain ⟨Y, w597482, w722820, w881476⟩ := w296723 M hM B hB0
  have w853981 : 0 < Y := lt_of_lt_of_le (by positivity) w597482
  obtain ⟨K₀, hK₀, hK⟩ := w251333 M hM Y w853981 B
    fun τ hτ ↦ (w881476 τ hτ).2
  obtain ⟨w718370, hSA⟩ :=
    (isCompact_closedBall (0 : ℂ) _).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨w676976, hSB⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall (0 : ℂ) (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))))
    B.differentiable.continuous.continuousOn
  refine w821411 C hC M m Y (log 3 + 2 * log m + 2 * log (max w718370 1 ^ m * max w676976 1 ^ m) +
    2 * Y * (m * log K₀)) 2 hM w597482 w722820 fun D hD ↦ ?_
  have key := w609742.w963114 w903318 w246785 w903072 (C : ℝ) U b' w721042 w315701 w015004 w531711 M hM w u b
    hu hwu hb hinv m hm γ hinj B A hB0 hA hAB Y w597482 w722820 K₀ hK₀ hK (max w718370 1) (max w676976 1)
    (le_max_right _ _) (le_max_right _ _)
    (fun q hq ↦ (hSA q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _))
    (fun q hq ↦ (hSB q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _)) D hD
  rw [hmax] at key
  exact key

end w387988
