import P.M42699
set_option autoImplicit false

noncomputable section
open Filter Topology
namespace w341306.w776185
namespace w649985
def W (a : ℂ) (δ ε : ℝ) (s : ℂ) : ℝ := Real.exp (δ * ‖s - a‖ ^ 2 - ε * Real.log ‖s - a‖)
theorem wt (a t : ℂ) (h : t ≠ a) (δ ε : ℝ) : ∃ (g : ℂ → ℂ) (C : ℝ), AnalyticAt ℂ g t ∧ Real.exp (g t).re = W a δ ε t ∧
    ∀ᶠ s in 𝓝 t, Real.exp ((g s).re + δ * ‖s - t‖ ^ 2 - C * ‖s - t‖ ^ 3) ≤ W a δ ε s := by
  have u0 : t - a ≠ 0 := sub_ne_zero.2 h
  let g : ℂ → ℂ := fun s => (δ : ℂ) * (((‖t - a‖ ^ 2 : ℝ) : ℂ) + 2 * (starRingEnd ℂ (t - a) * (s - t))) - (ε : ℂ) * ((Real.log ‖t - a‖ : ℝ) + Complex.log ((s - a) / (t - a)))
  have e : ∀ s, s ≠ a → (g s).re + δ * ‖s - t‖ ^ 2 = δ * ‖s - a‖ ^ 2 - ε * Real.log ‖s - a‖ := fun s hs => by
    have e1 : ‖s - a‖ ^ 2 = ‖t - a‖ ^ 2 + (2 * (starRingEnd ℂ (t - a) * (s - t))).re + ‖s - t‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    simp only [g, Complex.sub_re, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.log_re]
    rw [norm_div, Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 hs)) (norm_ne_zero_iff.2 u0), e1]
    ring
  refine ⟨g, 0, ?_, ?_, (eventually_ne_nhds h).mono fun s hs => ?_⟩
  · have l : AnalyticAt ℂ (fun s => Complex.log ((s - a) / (t - a))) t :=
      AnalyticAt.clog (f := fun s => (s - a) / (t - a)) (by fun_prop (disch := exact u0)) (by rw [div_self u0]; exact Complex.one_mem_slitPlane)
    exact (analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))))).sub
      (analyticAt_const.mul (analyticAt_const.add l))
  · rw [W, ← e t h]; simp
  · rw [W, ← e s hs, zero_mul, sub_zero]
theorem v537254 (Ψ : ℂ → ℝ) (B : ℝ) (hc : Continuous Ψ) (hb : ∀ t, 0 ≤ Ψ t ∧ Ψ t ≤ B)
    (hm : ∀ a t δ ε, t ≠ a → 0 < Ψ t → IsLocalMax (fun s => Ψ s * W a δ ε s) t → δ ≤ 0) (a b : ℂ) : Ψ b ≤ Ψ a := by
  by_contra hlt
  obtain ⟨m, m1, w066881⟩ := exists_between (not_le.1 hlt)
  have m0 : 0 < m := (hb a).1.trans_lt m1
  have w277002 : 0 < Ψ b := m0.trans w066881
  obtain ⟨ρ, w873201, hρ⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (hc.continuousAt.eventually_lt_const m1 : ∀ᶠ s in 𝓝 a, Ψ s < m)
  obtain ⟨β, hβ⟩ : ∃ β, β = ‖b - a‖ := ⟨_, rfl⟩
  have w774159 : ρ < β := by
    by_contra hh
    exact w066881.not_gt (hρ (mem_closedBall_iff_norm.2 (hβ ▸ not_lt.1 hh)))
  have w564077 := w873201.trans w774159
  have l1 := Real.log_lt_log m0 w066881
  have w079641 := Real.log_lt_log w873201 w774159
  have w166225 := Real.log_le_log w277002 (hb b).2
  obtain ⟨ε, ε0, hε⟩ : ∃ ε > (0 : ℝ), ε * (Real.log β - Real.log ρ) < Real.log (Ψ b) - Real.log m := by
    refine ⟨(Real.log (Ψ b) - Real.log m) / 2 / (Real.log β - Real.log ρ), div_pos (by linarith) (by linarith), ?_⟩
    rw [div_mul_cancel₀ _ (by linarith)]; linarith
  obtain ⟨R, w023233, hR⟩ : ∃ R, β ≤ R ∧ ε * Real.log R = ε * Real.log β + (2 + Real.log B - Real.log (Ψ b)) := by
    refine ⟨Real.exp (Real.log β + (2 + Real.log B - Real.log (Ψ b)) / ε), ?_, ?_⟩
    · rw [← Real.log_le_iff_le_exp w564077]
      exact le_add_of_nonneg_right (div_nonneg (by linarith) ε0.le)
    · rw [Real.log_exp]; field_simp
  have w669257 := w564077.trans_le w023233
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > (0 : ℝ), δ * R ^ 2 = 1 := ⟨(R ^ 2)⁻¹, by positivity, inv_mul_cancel₀ (by positivity)⟩
  let A : Set ℂ := Metric.closedBall a R \ Metric.ball a ρ
  have w636913 : ∀ s, s ∈ A ↔ ‖s - a‖ ≤ R ∧ ρ ≤ ‖s - a‖ := fun s => by simp [A, dist_eq_norm]
  have w427540 : b ∈ A := (w636913 b).2 ⟨hβ ▸ w023233, hβ ▸ w774159.le⟩
  have n1 : Continuous fun s : ℂ => ‖s - a‖ := by fun_prop
  obtain ⟨t, w563421, ht⟩ := ((isCompact_closedBall a R).diff Metric.isOpen_ball : IsCompact A).exists_isMaxOn (f := fun s => Ψ s * W a δ ε s) ⟨b, w427540⟩
    (hc.continuousOn.mul (Real.continuous_exp.comp_continuousOn ((continuous_const.mul (n1.pow 2)).continuousOn.sub
      (continuousOn_const.mul (n1.continuousOn.log fun s hs => (w873201.trans_le ((w636913 s).1 hs).2).ne')))))
  have h1 : Ψ b * W a δ ε b ≤ Ψ t * W a δ ε t := ht w427540
  have t0 : 0 < Ψ t := (hb t).1.lt_of_ne fun h => by
    rw [← h, zero_mul] at h1
    exact (mul_pos w277002 (Real.exp_pos _)).not_ge h1
  obtain ⟨t1, t2⟩ := (w636913 t).1 w563421
  rw [← Real.exp_log w277002, ← Real.exp_log t0, W, W, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← hβ] at h1
  rcases t1.eq_or_lt with t1 | t1
  · rw [t1] at h1
    have := Real.log_le_log t0 (hb t).2
    have : 0 ≤ δ * β ^ 2 := by positivity
    linarith
  rcases t2.eq_or_lt with t2 | t2
  · rw [← t2] at h1
    have := Real.log_lt_log t0 (hρ (mem_closedBall_iff_norm.2 t2.ge))
    have : δ * ρ ^ 2 ≤ δ * β ^ 2 := by gcongr
    linarith
  refine (hm a t δ ε (fun h => ?_) t0 (ht.isLocalMax ?_)).not_gt δ0
  · rw [h, sub_self, norm_zero] at t2; linarith
  · filter_upwards [n1.continuousAt.eventually_lt_const t1, n1.continuousAt.eventually_const_lt t2] with s h h'
    exact (w636913 s).2 ⟨h.le, h'.le⟩
end w649985
theorem w818703 : w218866 → Liouville := fun h Ψ B hc hb hs => by
  have := w649985.v537254 Ψ B hc hb fun a t δ ε ta t0 lm => by
    have := h.2.1 _ t _ (h.1 Ψ (w649985.W a δ ε) t 0 δ (hs t t0) (w649985.wt a t ta δ ε)) lm
    rwa [zero_add] at this
  exact fun s t => le_antisymm (this t s) (this s t)
end w341306.w776185
