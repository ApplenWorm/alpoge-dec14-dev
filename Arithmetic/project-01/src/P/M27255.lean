import Mathlib

noncomputable section
open Metric Complex
namespace w675311.w776185.w788566

theorem v224196 {T : Type} [TopologicalSpace T] {K : Set T} (k : IsCompact K) {f : T → ℝ} (c : ContinuousOn f K) (p : ∀ t ∈ K, 0 < f t) :
    ∀ᶠ C : ℝ in Filter.atTop, ∀ t ∈ K, C⁻¹ ≤ f t ∧ f t ≤ C := by
  obtain ⟨a, a0, ha⟩ := k.exists_forall_le' c p
  obtain ⟨b, hb⟩ := k.bddAbove_image c
  filter_upwards [Filter.eventually_ge_atTop a⁻¹, Filter.eventually_ge_atTop b] with C x y t m
  exact ⟨(inv_le_of_inv_le₀ a0 x).trans (ha t m), (hb ⟨t, m, rfl⟩).trans y⟩

theorem v387518 {T V : Type} [TopologicalSpace T] [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (q : V →L⋆[ℂ] V →L[ℂ] ℂ) {K : Set T}
    (k : IsCompact K) {S : T → V →L[ℂ] V} {D : T → ℝ} (cS : ContinuousOn S K) (w930378 : ContinuousOn D K) (w184345 : ∀ y ∈ K, 0 < D y)
    (pS : ∀ y ∈ K, ∀ r ≠ 0, 0 < (q r (S y r)).re) : ∃ C > (0 : ℝ), ∀ y ∈ K,
      (∀ r, ‖r‖ ≤ C * √((q r (S y r)).re / D y) ∧ √((q r (S y r)).re / D y) ≤ C * ‖r‖) ∧ C⁻¹ ≤ D y ∧ D y ≤ C := by
  have := FiniteDimensional.proper ℂ V
  have c : ContinuousOn (fun t : T × V => √((q t.2 (S t.1 t.2)).re / D t.1)) (K ×ˢ sphere 0 1) :=
    ((continuous_re.comp_continuousOn ((q.continuous.comp continuous_snd).continuousOn.clm_apply
      ((cS.comp continuousOn_fst fun _ m => m.1).clm_apply continuousOn_snd))).div (w930378.comp continuousOn_fst fun _ m => m.1) fun _ m => (w184345 _ m.1).ne').sqrt
  obtain ⟨C, ⟨a, b⟩, C0⟩ := (((v224196 (k.prod (isCompact_sphere 0 1)) c fun t m => Real.sqrt_pos.2 (div_pos (pS _ m.1 _ (ne_of_mem_sphere m.2 one_ne_zero)) (w184345 _ m.1))).and
    (v224196 k w930378 w184345)).and (Filter.eventually_gt_atTop 0)).exists
  refine ⟨C, C0, fun y m => ⟨fun r => ?_, b y m⟩⟩
  by_cases z : r = 0
  · simp [z]
  have n := norm_pos_iff.2 z
  obtain ⟨s, s1, e⟩ : ∃ s : V, ‖s‖ = 1 ∧ (‖r‖ : ℂ) • s = r := ⟨(‖r‖ : ℂ)⁻¹ • r, by
    rw [norm_smul, norm_inv, norm_real, norm_norm, inv_mul_cancel₀ n.ne'], smul_inv_smul₀ (ofReal_ne_zero.2 n.ne') r⟩
  obtain ⟨u, v⟩ := a (y, s) ⟨m, mem_sphere_zero_iff_norm.2 s1⟩
  generalize ‖r‖ = t at n e ⊢
  rw [← e, map_smul (S y), map_smul (q _), map_smulₛₗ q, ContinuousLinearMap.smul_apply, conj_ofReal, smul_eq_mul, smul_eq_mul, re_ofReal_mul, re_ofReal_mul,
    ← mul_assoc t, mul_div_assoc, Real.sqrt_mul (mul_self_nonneg t), Real.sqrt_mul_self n.le, mul_left_comm, mul_comm C t]
  exact ⟨le_mul_of_one_le_right n.le ((inv_le_iff_one_le_mul₀' C0).1 u), mul_le_mul_of_nonneg_left v n.le⟩

end w675311.w776185.w788566
