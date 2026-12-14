module
public import P.M09017

@[expose] public section

namespace w387988

open UpperHalfPlane Function Filter Topology
open scoped MatrixGroups ModularForm Manifold

private lemma w507383 {F : ℍ → ℂ} {h : ℝ} (hh : 0 < h) {c : ℕ → ℂ}
    (hF : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (F τ)) {q : ℂ}
    (hq : ‖q‖ < 1) (w190203 : q ≠ 0) :
    HasSum (fun m ↦ c m * q ^ m) (cuspFunction h F q) := by
  have h1 := Periodic.im_invQParam_pos_of_norm_lt_one hh hq w190203
  let τ : ℍ := ⟨Periodic.invQParam h q, h1⟩
  have h2 : cuspFunction h F q = F τ := by
    simpa [cuspFunction, UpperHalfPlane.ofComplex_apply_of_im_pos h1] using
      Periodic.cuspFunction_eq_of_nonzero h (F ∘ ofComplex) w190203
  have h3 : Periodic.qParam h (τ : ℂ) = q := Periodic.qParam_right_inv hh.ne' w190203
  rw [h2]
  simpa only [h3] using hF τ

private lemma w147026 {F : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    {c : ℕ → ℂ} (hF : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (F τ)) :
    HasFPowerSeriesOnBall (update (cuspFunction h F) 0 (c 0))
      (FormalMultilinearSeries.ofScalars ℂ c) 0 1 := by
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr'
    · simp
    · lift r to NNReal using hr.ne_top
      let : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
      apply FormalMultilinearSeries.le_radius_of_summable
      simpa [norm_mul, mul_comm, mul_left_comm, mul_assoc] using
        (w507383 hh hF (q := r) (by simpa using hr)
          (mod_cast hr')).summable.norm
  · simp
  · intro y hy
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hy
    rcases eq_or_ne y 0 with rfl | hy'
    · simpa +contextual [zero_pow_eq] using hasSum_ite_eq 0 (c 0)
    · simpa [update_of_ne hy', mul_comm] using w507383 hh hF hy hy'

private lemma w889183 {F : ℍ → ℂ} {h : ℝ} (hh : 0 < h) {c : ℕ → ℂ}
    (hF : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (F τ)) :
    Periodic (F ∘ ofComplex) h := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ (hF _).unique ?_
  have : Periodic.qParam h ((h +ᵥ τ : ℍ) : ℂ) = Periodic.qParam h τ := by
    rw [coe_vadd, add_comm, Periodic.qParam, Periodic.qParam, mul_add, add_div,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hh.ne'), Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  simpa only [this] using hF τ

private lemma w969038 {F : ℍ → ℂ} {h : ℝ} (hh : 0 < h) {c : ℕ → ℂ}
    (hF : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (F τ)) : MDiff F := by
  have hU := (w147026 hh hF).differentiableOn
  have hper := w889183 hh hF
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have hq := Periodic.norm_qParam_lt_one hh hz
  have w190203 : Periodic.qParam h z ≠ 0 := Periodic.qParam_ne_zero z
  have hdiff : DifferentiableAt ℂ (cuspFunction h F) (Periodic.qParam h z) := by
    have hmem : Periodic.qParam h z ∈ Metric.eball (0 : ℂ) 1 := by
      rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff]
      exact hq
    have w062544 : DifferentiableAt ℂ (update (cuspFunction h F) 0 (c 0)) (Periodic.qParam h z) :=
      (hU _ hmem).differentiableAt (Metric.isOpen_eball.mem_nhds hmem)
    refine w062544.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds w190203] with w hw using (update_of_ne hw _ _).symm
  refine ((hdiff.comp z (Periodic.differentiable_qParam z)).differentiableWithinAt).congr
    (fun w hw ↦ ?_) ?_
  · have := Periodic.eq_cuspFunction hh.ne' hper w
    simpa [cuspFunction] using this.symm
  · have := Periodic.eq_cuspFunction hh.ne' hper z
    simpa [cuspFunction] using this.symm

private lemma w366970 {F : ℍ → ℂ} {h : ℝ} (hh : 0 < h) {c : ℕ → ℂ}
    (hF : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (F τ)) :
    AnalyticAt ℂ (cuspFunction h F) 0 ∧ qExpansion h F = PowerSeries.mk c := by
  have hF' : ∀ τ : ℍ, HasSum (fun m ↦ c m • Periodic.qParam h τ ^ m) (F τ) := hF
  have hA : AnalyticAt ℂ (cuspFunction h F) 0 :=
    analyticAt_cuspFunction_zero hh (w889183 hh hF) (w969038 hh hF)
      (isBoundedAtImInfty_of_hasSum_qExpansion hh hF')
  refine ⟨hA, PowerSeries.ext fun m ↦ ?_⟩
  have h1 := (hasFPowerSeriesOnBall_cuspFunction hh hA hF').hasFPowerSeriesAt
  have h3 := congr_arg (FormalMultilinearSeries.coeff · m)
    (h1.eq_formalMultilinearSeries hA.hasFPowerSeriesAt)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h3
  rw [PowerSeries.coeff_mk, qExpansion_coeff, h3, div_eq_mul_inv, mul_comm]

theorem w579667 : w040409 := by
  intro N k f c hN hc w267011 hΓ
  have : NeZero N := ⟨by omega⟩
  have hh : (0 : ℝ) < N := by exact_mod_cast hN
  have w463882 : ∀ γ : SL(2, ℤ), f 1 ∣[k] γ = f γ := fun γ ↦ by simpa using w267011 1 γ
  let g : ModularForm (CongruenceSubgroup.Gamma N) k :=
    { toFun := f 1
      slash_action_eq' := by
        intro A hA
        obtain ⟨A, (hA : A ∈ CongruenceSubgroup.Gamma N), rfl⟩ := hA
        have := w463882 A
        rw [ModularForm.SL_slash] at this
        rw [show (Matrix.SpecialLinearGroup.mapGL ℝ A) = (A : GL (Fin 2) ℝ) from rfl, this,
          hΓ A hA]
      holo' := w969038 hh (hc 1)
      bdd_at_cusps' := by
        intro c' hc'
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc'
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc']
        intro γ _
        rw [w463882]
        exact isBoundedAtImInfty_of_hasSum_qExpansion hh (by simpa only [smul_eq_mul] using hc γ) }
  refine ⟨g, rfl, fun γ ↦ ?_⟩
  have : (g : ℍ → ℂ) ∣[k] γ = f γ := w463882 γ
  rw [this]
  exact w366970 hh (hc γ)

end w387988
