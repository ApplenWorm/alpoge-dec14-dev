module
public import P.M26446

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold

namespace w577672

open FormalMultilinearSeries in
theorem w543207 {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) :
    1 ≤ (ofScalars ℂ c).radius := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  lift r to NNReal using hr.ne_top
  have hq : ‖((r : ℝ) : ℂ)‖ < 1 := by simpa using hr
  have w190203 : ((r : ℝ) : ℂ) ≠ 0 := by simpa using hr0
  let τ : ℍ := ⟨Function.Periodic.invQParam 1 (r : ℝ),
    Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq w190203⟩
  have hτ : Function.Periodic.qParam 1 (τ : ℂ) = ((r : ℝ) : ℂ) :=
    Function.Periodic.qParam_right_inv one_ne_zero w190203
  have hs := (hf τ).summable.norm
  rw [hτ] at hs
  apply le_radius_of_summable
  simpa [norm_mul, mul_comm, mul_left_comm, mul_assoc] using hs

open FormalMultilinearSeries in
theorem w102443 {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) :
    HasFPowerSeriesOnBall (ofScalarsSum c) (ofScalars ℂ c) 0 1 :=
  ((ofScalars ℂ c).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le (w543207 hf))).mono zero_lt_one
    (w543207 hf)

open FormalMultilinearSeries in
theorem w733648 {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) (τ : ℍ) :
    ofScalarsSum c (Function.Periodic.qParam 1 τ) = f τ := by
  rw [ofScalars_sum_eq]
  simpa [smul_eq_mul] using (hf τ).tsum_eq

open FormalMultilinearSeries in
theorem w540775 {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) (n : ℕ) :
    iteratedDeriv n (ofScalarsSum c) 0 / n.factorial = c n := by
  have h1 := (w102443 hf).hasFPowerSeriesAt
  have h2 := h1.analyticAt.hasFPowerSeriesAt
  simpa using congr_arg (fun p ↦ FormalMultilinearSeries.coeff p n)
    (h2.eq_formalMultilinearSeries h1)

theorem w493340 {φ ψ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (hψ : AnalyticAt ℂ ψ 0) :
    PowerSeries.mk (fun n ↦ iteratedDeriv n (φ * ψ) 0 / n.factorial) =
      PowerSeries.mk (fun n ↦ iteratedDeriv n φ 0 / n.factorial) *
        PowerSeries.mk (fun n ↦ iteratedDeriv n ψ 0 / n.factorial) := by
  ext n
  simp only [PowerSeries.coeff_mk, iteratedDeriv_mul hφ.contDiffAt hψ.contDiffAt,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]

open FormalMultilinearSeries in
theorem w125687 {b g : ℕ → ℤ} {f e : ℍ → ℂ} (hg0 : g 0 = 1)
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ (b n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ))
    (he : ∀ τ : ℍ, HasSum (fun n ↦ (g n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (e τ)) :
    w292935 fun τ ↦ f τ / e τ := by
  set F := ofScalarsSum (E := ℂ) fun n ↦ (b n : ℂ)
  set G := ofScalarsSum (E := ℂ) fun n ↦ (g n : ℂ)
  have hF := w102443 hf
  have hG := w102443 he
  have hF0 : AnalyticAt ℂ F 0 := hF.analyticAt
  have w736210 : AnalyticAt ℂ G 0 := hG.analyticAt
  have w137131 : G 0 = 1 := by
    have h0 := w540775 he 0
    rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, hg0, Int.cast_one] at h0
    exact h0
  have w748697 : G 0 ≠ 0 := by rw [w137131]; exact one_ne_zero
  have hu0 : AnalyticAt ℂ (F / G) 0 := hF0.div w736210 w748697
  let w654880 : PowerSeries ℤ := PowerSeries.mk b
  let w985113 : PowerSeries ℤ := PowerSeries.mk g
  have w173806 : w985113 * w985113.invOfUnit 1 = 1 := PowerSeries.mul_invOfUnit _ _ (by simp [w985113, hg0])
  let A := PowerSeries.mk fun n ↦ iteratedDeriv n (F / G) 0 / n.factorial
  have hmul : F / G * G =ᶠ[nhds 0] F := by
    filter_upwards [w736210.continuousAt.eventually_ne w748697] with q hq
    simp [div_mul_cancel₀ _ hq]
  have w751011 : PowerSeries.map (Int.castRingHom ℂ) w654880 =
      PowerSeries.mk fun n ↦ iteratedDeriv n (F / G * G) 0 / n.factorial := by
    ext n
    simp only [w654880, PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast]
    rw [hmul.iteratedDeriv_eq n]
    exact (w540775 hf n).symm
  have w309902 : PowerSeries.map (Int.castRingHom ℂ) w985113 =
      PowerSeries.mk fun n ↦ iteratedDeriv n G 0 / n.factorial := by
    ext n
    simp only [w985113, PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast]
    exact (w540775 he n).symm
  have hBA : PowerSeries.map (Int.castRingHom ℂ) w654880 =
      A * PowerSeries.map (Int.castRingHom ℂ) w985113 := by
    rw [w751011, w309902, w493340 hu0 w736210]
  have hA : A = PowerSeries.map (Int.castRingHom ℂ) (w654880 * w985113.invOfUnit 1) := by
    rw [map_mul, hBA, mul_assoc, ← map_mul, w173806, map_one, mul_one]
  refine ⟨F / G, fun n ↦ PowerSeries.coeff n (w654880 * w985113.invOfUnit 1), ?_, fun τ ↦ ?_, ?_⟩
  · have hball : Metric.ball (0 : ℂ) 1 ⊆ Metric.eball 0 1 := by
      rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one]
    exact (show AnalyticOnNhd ℂ F (Metric.ball 0 1) from
      fun z hz ↦ hF.analyticAt_of_mem (hball hz)).meromorphicOn.div
      (show AnalyticOnNhd ℂ G (Metric.ball 0 1) from
        fun z hz ↦ hG.analyticAt_of_mem (hball hz)).meromorphicOn
  · simp [w733648 hf, w733648 he, F, G]
  · filter_upwards [hu0.hasFPowerSeriesAt.eventually_hasSum] with q hq
    have hc : ∀ n, iteratedDeriv n (F / G) 0 / n.factorial =
        ((PowerSeries.coeff n (w654880 * w985113.invOfUnit 1) : ℤ) : ℂ) := fun n ↦ by
      have h := congr_arg (PowerSeries.coeff n) hA
      rw [PowerSeries.coeff_map] at h
      simpa [A] using h
    simpa [ofScalars_apply_eq, hc, mul_comm] using hq

theorem w366838 {f : ℍ → ℂ} (hf : MDiff f) (w713276 : ∃ τ, f τ ≠ 0) :
    {τ | f τ = 0}.Countable := by
  have han : AnalyticOnNhd ℂ (f ∘ ofComplex) {z : ℂ | 0 < z.im} :=
    (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet
  rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (convex_halfSpace_im_gt 0).isPreconnected with h | h
  · obtain ⟨τ, hτ⟩ := w713276
    exact absurd (by simpa using h τ.im_pos) hτ
  · have hc : ({z | (f ∘ ofComplex) z = 0} ∩ {z : ℂ | 0 < z.im}).Countable :=
      (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
        (isDiscrete_of_codiscreteWithin h)
    refine (hc.preimage UpperHalfPlane.coe_injective).mono fun τ hτ ↦ ?_
    exact ⟨by simpa using hτ, τ.im_pos⟩

theorem w969038 {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) : MDiff f := by
  have hF := w102443 hf
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f := fun z ↦ FormalMultilinearSeries.ofScalarsSum c
    (Function.Periodic.qParam 1 z)) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · have hq : ‖Function.Periodic.qParam 1 z‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos hz
    have hq' : Function.Periodic.qParam 1 z ∈ Metric.eball (0 : ℂ) 1 := by
      rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one]
      simpa using hq
    refine ((hF.analyticAt_of_mem hq').differentiableAt.comp z ?_).differentiableWithinAt
    unfold Function.Periodic.qParam
    fun_prop
  · simpa [ofComplex_apply_of_im_pos hz] using
      (w733648 hf ⟨z, hz⟩).symm

theorem w800888 (f e : ℍ → ℂ) (γ : SL(2, ℤ)) (he : e ∣[(4 : ℤ)] γ = e) (τ : ℍ) :
    f (γ • τ) / e (γ • τ) = (f ∣[(4 : ℤ)] γ) τ / e τ := by
  have h := congr_fun he τ
  rw [ModularForm.SL_slash_apply] at h ⊢
  rw [← h, mul_div_mul_right _ _ (zpow_ne_zero _ (denom_ne_zero _ _))]

theorem w442532 (τ : ℍ) :
    HasSum (fun n ↦ ((if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℤ) : ℤ) : ℂ) *
      Function.Periodic.qParam 1 τ ^ n) (ModularForm.E₄ τ) := by
  set Γ := (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by simp [Γ]
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  convert ModularForm.hasSum_qExpansion ModularForm.E₄ one_pos hΓ τ using 3 with n
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) (by decide) n]
  split_ifs
  · simp
  · rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
    push_cast
    norm_num

end w577672

open w577672 in
theorem w853113 : w577672 := by
  rintro ⟨κ, hκ, w354342⟩ hstab M hM
  obtain ⟨b, hb⟩ := w354342 M hM
  set w717726 := w202921 M
  have w486294 : ∀ γ : SL(2, ℤ), ⇑ModularForm.E₄ ∣[(4 : ℤ)] γ = ModularForm.E₄ := fun γ ↦ by
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn ModularForm.E₄ _ ⟨γ, rfl⟩
  have w239453 : ∀ (γ : SL(2, ℤ)) (τ : ℍ), κ * w717726 (γ • τ) / ModularForm.E₄ (γ • τ) =
      κ * (w717726 ∣[(4 : ℤ)] γ) τ / ModularForm.E₄ τ := fun γ τ ↦ by
    rw [w800888 (fun τ ↦ κ * w717726 τ) _ γ (w486294 γ) τ]
    simp [ModularForm.SL_slash_apply, mul_assoc]
  have w526117 : MDiff w717726 := by
    have h := (mdifferentiable_const (c := κ⁻¹)).mul (w969038 hb)
    convert h using 1
    funext τ
    simp [hκ]
  refine ⟨fun τ ↦ κ * w717726 τ / ModularForm.E₄ τ,
    w125687 (by simp) hb w442532, fun γ hγ τ ↦ ?_, fun γ hγ hγ' ↦ ?_⟩
  · have hγs : w717726 ∣[(4 : ℤ)] γ = w717726 := (hstab M hM γ).mpr (Or.inl hγ)
    beta_reduce
    rw [w239453, hγs]
  · have w713276 : w717726 ∣[(4 : ℤ)] γ ≠ w717726 := fun h ↦ ((hstab M hM γ).mp h).elim hγ hγ'
    have h₁ := w366838 (ModularFormClass.holo ModularForm.E₄) (by
      by_contra! h
      exact EisensteinSeries.E_ne_zero (k := 4) (by norm_num) (by decide)
        (ModularForm.ext h))
    have h₂ := w366838 (f := w717726 ∣[(4 : ℤ)] γ - w717726)
      ((show MDiff (w717726 ∣[(4 : ℤ)] γ) by
        rw [ModularForm.SL_slash]; exact w526117.slash _ _).sub w526117) (by
        by_contra! h
        exact w713276 (funext fun τ ↦ sub_eq_zero.mp (h τ)))
    refine (h₁.union h₂).mono fun τ hτ ↦ ?_
    by_cases h0 : ModularForm.E₄ τ = 0
    · exact Or.inl h0
    · refine Or.inr (sub_eq_zero.mpr ?_)
      have hτ' : κ * (w717726 ∣[(4 : ℤ)] γ) τ / ModularForm.E₄ τ = κ * w717726 τ / ModularForm.E₄ τ := by
        simpa only [Set.mem_ofPred_eq, w239453] using hτ
      exact mul_left_cancel₀ hκ ((div_left_inj' h0).mp hτ')

end w387988
