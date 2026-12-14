import P.M24923

noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped ENNReal

namespace w439130.w705092.w303889

private theorem w649858 {G : ℂ → ℝ≥0∞} {β : ℂ} {C p : ℝ} (hp : p < 2)
    (h : ∀ᶠ T in 𝓝[≠] β, G T ≤ ENNReal.ofReal (C * ‖T - β‖ ^ (-p))) :
    ∃ t ∈ 𝓝 β, ∫⁻ T in t, G T < ⊤ := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at h
  obtain ⟨r, hr, h⟩ := h
  refine ⟨ball β r, ball_mem_nhds β hr, ?_⟩
  have hg : IntegrableOn (fun T : ℂ => C * ‖T‖ ^ (-p)) (ball 0 r) := by
    refine integrableOn_ball_of_norm_le_rpow (C := |C|) (α := p) (by simp) (by simpa using hp)
      (Eventually.of_forall fun T => ?_) (Measurable.aestronglyMeasurable (by fun_prop))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have hf : IntegrableOn (fun T : ℂ => C * ‖T - β‖ ^ (-p)) (ball β r) := by
    have := ((measurePreserving_sub_right volume β).integrableOn_comp_preimage
      (measurableEmbedding_subRight β)).2 hg
    rwa [show (fun T : ℂ => T - β) ⁻¹' ball 0 r = ball β r by ext T; simp [dist_eq_norm]] at this
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hf.lintegral_lt_top
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton β)] with T hT hb using h T hb hT

private theorem w365791 {G : ℂ → ℝ≥0∞} {C p : ℝ} (hp : 2 < p)
    (h : ∀ᶠ T in cobounded ℂ, G T ≤ ENNReal.ofReal (C * ‖T‖ ^ (-p))) :
    ∃ R : ℝ, ∫⁻ T in (closedBall (0 : ℂ) R)ᶜ, G T < ⊤ := by
  have h' := h.and ((tendsto_norm_cobounded_atTop (E := ℂ)).eventually_ge_atTop 1)
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 h'
  refine ⟨R, ?_⟩
  have hg : Integrable (fun T : ℂ => |C| * 2 ^ p * (1 + ‖T‖) ^ (-p)) :=
    (integrable_one_add_norm (by simpa using hp)).const_mul _
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hg.integrableOn.lintegral_lt_top
  rw [ae_restrict_iff' isClosed_closedBall.measurableSet.compl]
  refine Eventually.of_forall fun T hT => (hR hT).1.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 1 ≤ ‖T‖ := (hR hT).2
  have h2 : (2 * ‖T‖) ^ (-p) ≤ (1 + ‖T‖) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    inv_mul_le_iff₀ (by positivity)] at h2
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self C) h2 (by positivity) (abs_nonneg C)

theorem w328739 {G : ℂ → ℝ≥0∞}
    (h₀ : ∀ β : ℂ, ∃ C p : ℝ, p < 2 ∧ ∀ᶠ T in 𝓝[≠] β, G T ≤ ENNReal.ofReal (C * ‖T - β‖ ^ (-p)))
    (h₁ : ∃ C p : ℝ, 2 < p ∧ ∀ᶠ T in cobounded ℂ, G T ≤ ENNReal.ofReal (C * ‖T‖ ^ (-p))) : ∫⁻ T, G T < ⊤ := by
  obtain ⟨C, p, hp, h⟩ := h₁
  obtain ⟨R, hR⟩ := w365791 hp h
  have hK : ∫⁻ T in closedBall (0 : ℂ) R, G T < ⊤ := by
    refine (isCompact_closedBall (0 : ℂ) R).induction_on (p := fun s => ∫⁻ T in s, G T < ⊤) (by simp)
      (fun s t hst ht => (lintegral_mono_set hst).trans_lt ht)
      (fun s t hs ht => (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hs, ht⟩)) fun β _ => ?_
    obtain ⟨C, p, hp, h⟩ := h₀ β
    obtain ⟨t, ht, hG⟩ := w649858 hp h
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, hG⟩
  rw [← lintegral_add_compl G isClosed_closedBall.measurableSet (A := closedBall (0 : ℂ) R)]
  exact ENNReal.add_lt_top.2 ⟨hK, hR⟩

end w439130.w705092.w303889
