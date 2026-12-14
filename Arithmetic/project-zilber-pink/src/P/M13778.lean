import Mathlib
import P.M83831
import P.M62595

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open UpperHalfPlane hiding I
open Real Complex Filter Topology ModularForm
open scoped MatrixGroups ModularForm Manifold

namespace w211692.Z.w512445

noncomputable section

theorem w991090 (z : ℂ) :
    HasDerivAt (Function.Periodic.qParam 1) (2 * π * I * Function.Periodic.qParam 1 z) z := by
  have h2 : HasDerivAt (fun w : ℂ => cexp (2 * π * I * w / ((1 : ℝ) : ℂ)))
      (cexp (2 * π * I * z / ((1 : ℝ) : ℂ)) * (2 * π * I * 1 / ((1 : ℝ) : ℂ))) z :=
    (((hasDerivAt_id z).const_mul (2 * π * I)).div_const _).cexp
  refine h2.congr_deriv ?_
  simp only [Function.Periodic.qParam, ofReal_one, div_one, mul_one]
  ring

theorem v892618 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]

theorem w550520 {f : ℍ → ℂ} (hper : Function.Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ))
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) (τ : ℍ) :
    Derivative.normalizedDerivOfComplex f τ =
      deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 τ) * Function.Periodic.qParam 1 τ := by
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have heq : (f ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)] (cuspFunction 1 f ∘ Function.Periodic.qParam 1) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    have hw' : ((ofComplex w : ℍ) : ℂ) = w := by rw [ofComplex_apply_of_im_pos hw]
    have h1 := eq_cuspFunction (f := f) (ofComplex w) one_ne_zero hper
    rw [hw'] at h1
    exact h1.symm
  have hd := ((hdiff _ hq).hasDerivAt.comp (τ : ℂ) (w991090 τ)).congr_of_eventuallyEq heq
  rw [Derivative.normalizedDerivOfComplex, hd.deriv]
  rw [show (2 * π * I)⁻¹ * (deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 τ) *
      (2 * π * I * Function.Periodic.qParam 1 τ)) = deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 τ) *
      Function.Periodic.qParam 1 τ * ((2 * π * I)⁻¹ * (2 * π * I)) by ring,
    inv_mul_cancel₀ v892618, mul_one]

theorem w005215 {f : ℍ → ℂ}
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) :
    AnalyticAt ℂ (cuspFunction 1 f) 0 :=
  DifferentiableOn.analyticAt
    (fun q hq => (hdiff q (mem_ball_zero_iff.mp hq)).differentiableWithinAt)
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)

theorem w502197 {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ))
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) :
    Tendsto (Derivative.normalizedDerivOfComplex f) atImInfty (𝓝 0) := by
  have hc : ContinuousAt (deriv (cuspFunction 1 f)) 0 :=
    (w005215 hdiff).deriv.continuousAt
  have hq := qParam_tendsto_atImInfty (h := 1) one_pos
  have h3 := (hc.tendsto.comp hq).mul hq
  rw [mul_zero] at h3
  exact h3.congr (fun τ => (w550520 hper hdiff τ).symm)

theorem w997727 {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ))
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) :
    Tendsto f atImInfty (𝓝 (cuspFunction 1 f 0)) :=
  ((w005215 hdiff).continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
    (fun τ => eq_cuspFunction τ one_ne_zero hper)

theorem w940530 : Function.Periodic (EisensteinSeries.E2 ∘ ofComplex) ((1 : ℝ) : ℂ) := by
  intro w
  rw [ofReal_one]
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + 1).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw1, ofComplex_apply_of_im_pos hw]
    rw [EisensteinSeries.E2_eq_tsum_cexp, EisensteinSeries.E2_eq_tsum_cexp]
    have h : cexp (2 * π * I * ((⟨w + 1, hw1⟩ : ℍ) : ℂ)) = cexp (2 * π * I * ((⟨w, hw⟩ : ℍ) : ℂ)) := by
      change cexp (2 * π * I * (w + 1)) = cexp (2 * π * I * w)
      rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [h]
  · have hw1 : (w + 1).im ≤ 0 := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos hw1,
      ofComplex_apply_of_im_nonpos (not_lt.mp hw)]

theorem w804368 (q : ℂ) (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ (cuspFunction 1 EisensteinSeries.E2) q :=
  differentiableAt_cuspFunction one_pos w940530 E2_mdifferentiable
    EisensteinSeries.isBoundedAtImInfty_E2 hq

theorem w423095 : cuspFunction 1 EisensteinSeries.E2 0 = 1 := by
  have hs : ∀ τ : ℍ, HasSum (fun m : ℕ => (if m = 0 then (1 : ℂ) else
      -24 * (ArithmeticFunction.sigma 1 m : ℂ)) • Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      (EisensteinSeries.E2 τ) := fun τ => by
    simpa only [Function.Periodic.qParam, ofReal_one, div_one] using
      EisensteinSeries.hasSum_qExpansion_E2 τ
  have h := (hasFPowerSeriesOnBall_cuspFunction one_pos (w005215 w804368) hs).coeff_zero
    (fun _ => 0)
  rw [← h]
  simp

theorem w706283 {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    Function.Periodic ((f : ℍ → ℂ) ∘ ofComplex) ((1 : ℝ) : ℂ) :=
  SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL

theorem w884261 {k : ℤ} (f : ModularForm 𝒮ℒ k) (q : ℂ) (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ (cuspFunction 1 f) q :=
  ModularFormClass.differentiableAt_cuspFunction f one_pos one_mem_strictPeriods_SL hq

theorem w819163 {k : ℕ} (hk : 3 ≤ k) (w053627 : Even k) : cuspFunction 1 (E hk) 0 = 1 := by
  rw [UpperHalfPlane.cuspFunction_apply_zero one_pos (w005215 (w884261 _)) (w706283 _),
    ← UpperHalfPlane.qExpansion_coeff_zero one_pos (w005215 (w884261 _)) (w706283 _)]
  exact EisensteinSeries.E_qExpansion_coeff_zero hk w053627

theorem w641829 {k : ℤ} (hk : k < 12) (g : ℍ → ℂ)
    (hinv : ∀ γ : SL(2, ℤ), g ∣[k] γ = g) (hg : MDiff g) (hlim : Tendsto g atImInfty (𝓝 0)) :
    g = 0 := by
  let f : ModularForm 𝒮ℒ k :=
    { toFun := g
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ hinv γ
      holo' := hg
      bdd_at_cusps' := fun {c} hc => by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hinv γ]
        exact hlim.isBigO_one ℝ }
  have hper := w706283 f
  have han := w005215 (w884261 f)
  have h0 : (qExpansion 1 f).coeff 0 = 0 := by
    rw [UpperHalfPlane.qExpansion_coeff_zero one_pos han hper]
    exact IsZeroAtImInfty.valueAtInfty_eq_zero hlim
  have hc : ModularForm.toCuspForm f h0 = 0 :=
    rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk) _
  funext z
  have h1 := congrArg (fun F : CuspForm 𝒮ℒ k => F z) hc
  have h2 : f z = 0 := by simpa using h1
  exact h2

theorem w568827 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring


theorem w029624 (γ : SL(2, ℤ)) (z : ℍ) :
    HasDerivAt (EisensteinSeries.D2 γ ∘ ofComplex)
      (2 * π * I * (γ 1 0 : ℂ) * (-((γ 1 0 : ℂ) * ((denom γ z) ^ 2)⁻¹))) z := by
  have h := hasDerivAt_denom_zpow (γ : GL (Fin 2) ℝ) (-1) z
  simp at h
  have h' := h.const_mul (2 * π * I * (γ 1 0 : ℂ))
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  simp only [Function.comp_apply, EisensteinSeries.D2, ofComplex_apply_of_im_pos hw]
  rw [div_eq_mul_inv]

theorem w753494 {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) : (⇑f : ℍ → ℂ) ∣[k] γ = ⇑f := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ ⟨γ, rfl⟩

theorem w497424 {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) (z : ℍ) :
    f (γ • z) * denom γ z ^ (-k) = f z := by
  have h := congrFun (w753494 f γ) z
  rwa [SL_slash_apply] at h

def v321794 : ℍ → ℂ := fun τ =>
  Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ - (EisensteinSeries.E2 τ ^ 2 - E₄ τ) / 12

def v113116 : ℍ → ℂ := fun τ =>
  Derivative.normalizedDerivOfComplex (⇑E₄) τ - 4 * 12⁻¹ * EisensteinSeries.E2 τ * E₄ τ + E₆ τ / 3

def w731638 : ℍ → ℂ := fun τ =>
  Derivative.normalizedDerivOfComplex (⇑E₆) τ - 6 * 12⁻¹ * EisensteinSeries.E2 τ * E₆ τ + E₄ τ ^ 2 / 2

theorem w824927 {d c e2 w193683 w033666 A B w790561 : ℂ} (hd : d ≠ 0)
    (h1 : B * (d ^ 2)⁻¹ = e2 - 1 / (2 * (π ^ 2 / 6)) * (2 * π * I * c / d))
    (h2 : w193683 - 1 / (2 * (π ^ 2 / 6)) * ((2 * π * I)⁻¹ * (2 * π * I * c * -(c * (d ^ 2)⁻¹))) =
      A * (d ^ 4)⁻¹ - 2 * (2 * π * I)⁻¹ * (c / d) * (e2 - 1 / (2 * (π ^ 2 / 6)) * (2 * π * I * c / d)))
    (h3 : w790561 * (d ^ 4)⁻¹ = w033666) :
    (A - (B ^ 2 - w790561) / 12) * (d ^ 4)⁻¹ = w193683 - (e2 ^ 2 - w033666) / 12 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (A - (B ^ 2 - w790561) / 12) * (d ^ 4)⁻¹ = A * (d ^ 4)⁻¹ - (B * (d ^ 2)⁻¹) ^ 2 / 12
    + w790561 * (d ^ 4)⁻¹ / 12 by ring, h1, sub_eq_iff_eq_add.mp h2.symm, h3]
  field_simp
  ring_nf
  simp only [I_sq, w568827]
  ring

theorem w720951 (γ : SL(2, ℤ)) : v321794 ∣[(4 : ℤ)] γ = v321794 := by
  funext z
  rw [SL_slash_apply]
  have w579870 : denom γ z ≠ 0 := denom_ne_zero _ _
  have h1 := congrFun (EisensteinSeries.E2_slash_action γ) z
  rw [SL_slash_apply] at h1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2] at h1
  have h2 := congrFun (Derivative.normalizedDerivOfComplex_SL_slash (k := 2) E2_mdifferentiable
    (γ := γ)) z
  have hL : Derivative.normalizedDerivOfComplex (EisensteinSeries.E2 ∣[(2 : ℤ)] γ) z =
      Derivative.normalizedDerivOfComplex EisensteinSeries.E2 z - (1 / (2 * riemannZeta 2)) *
        ((2 * π * I)⁻¹ * (2 * π * I * (γ 1 0 : ℂ) * (-((γ 1 0 : ℂ) * ((denom γ z) ^ 2)⁻¹)))) := by
    rw [EisensteinSeries.E2_slash_action γ]
    have hE := (mdifferentiableAt_iff.mp (E2_mdifferentiable z)).hasDerivAt
    have hh := hE.sub ((w029624 γ z).const_mul (1 / (2 * riemannZeta 2)))
    have hd : deriv ((EisensteinSeries.E2 - (1 / (2 * riemannZeta 2)) • EisensteinSeries.D2 γ) ∘
        ofComplex) (z : ℂ) = deriv (EisensteinSeries.E2 ∘ ofComplex) (z : ℂ) - 1 / (2 * riemannZeta 2) *
        (2 * π * I * (γ 1 0 : ℂ) * (-((γ 1 0 : ℂ) * ((denom γ z) ^ 2)⁻¹))) := hh.deriv
    simp only [Derivative.normalizedDerivOfComplex]
    rw [hd]
    ring
  rw [hL, EisensteinSeries.E2_slash_action γ, Pi.sub_apply, SL_slash_apply] at h2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2] at h2
  have h3 := w497424 E₄ γ z
  rw [riemannZeta_two] at h1 h2
  have e2 : denom γ z ^ (-2 : ℤ) = ((denom γ z) ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  have w033666 : denom γ z ^ (-4 : ℤ) = ((denom γ z) ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have w810077 : denom γ z ^ (-(2 + 2) : ℤ) = ((denom γ z) ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  rw [e2] at h1
  rw [w810077] at h2
  rw [w033666] at h3 ⊢
  push_cast at h2
  unfold v321794
  exact w824927 (c := ((γ 1 0 : ℤ) : ℂ)) w579870 (by linear_combination h1) (by linear_combination h2) (by linear_combination h3)

theorem w209251 (γ : SL(2, ℤ)) : v113116 ∣[(6 : ℤ)] γ = v113116 := by
  funext z
  rw [SL_slash_apply]
  have hs := congrFun (Derivative.serreDerivative_slash_invariant (k := ((4 : ℕ) : ℤ))
    (ModularFormClass.holo E₄) (γ := γ) (w753494 E₄ γ)) z
  rw [SL_slash_apply, Derivative.serreDerivative_apply, Derivative.serreDerivative_apply] at hs
  have w911673 := w497424 E₆ γ z
  unfold v113116
  push_cast at hs w911673 ⊢
  norm_num at hs w911673 ⊢
  linear_combination hs + w911673 / 3

theorem w670948 : MDiff v321794 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have a := UpperHalfPlane.mdifferentiable_iff.mp (Derivative.normalizedDerivOfComplex_mdifferentiable E2_mdifferentiable)
  have b := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have c := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  exact a.sub (((b.pow 2).sub c).div_const 12)

theorem w901590 : Tendsto EisensteinSeries.E2 atImInfty (𝓝 1) := by
  have h := w997727 w940530 w804368
  rwa [w423095] at h

theorem w244922 {k : ℕ} (hk : 3 ≤ k) (w053627 : Even k) : Tendsto (⇑(E hk)) atImInfty (𝓝 1) := by
  have h := w997727 (w706283 (E hk)) (w884261 (E hk))
  rwa [w819163 hk w053627] at h

theorem w977222 : Tendsto v321794 atImInfty (𝓝 0) := by
  have h := (w502197 w940530 w804368).sub
    (((w901590.pow 2).sub (w244922 (k := 4) (by norm_num) ⟨2, rfl⟩)).div_const 12)
  rw [show (0 : ℂ) = 0 - (1 ^ 2 - 1) / 12 by norm_num]
  exact h

theorem w150448 (γ : SL(2, ℤ)) : w731638 ∣[(8 : ℤ)] γ = w731638 := by
  funext z
  rw [SL_slash_apply]
  have hs := congrFun (Derivative.serreDerivative_slash_invariant (k := ((6 : ℕ) : ℤ))
    (ModularFormClass.holo E₆) (γ := γ) (w753494 E₆ γ)) z
  rw [SL_slash_apply, Derivative.serreDerivative_apply, Derivative.serreDerivative_apply] at hs
  have h4 := w497424 E₄ γ z
  unfold w731638
  push_cast at hs h4 ⊢
  norm_num at hs h4 ⊢
  have w949337 := congrArg (fun x : ℂ => x ^ 2) h4
  linear_combination hs + w949337 / 2

theorem w133460 : MDiff v113116 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have a := UpperHalfPlane.mdifferentiable_iff.mp
    (Derivative.normalizedDerivOfComplex_mdifferentiable (ModularFormClass.holo E₄))
  have b := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have c := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have e := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)
  exact (a.sub ((b.const_mul (4 * 12⁻¹)).mul c)).add (e.div_const 3)

theorem w686288 : MDiff w731638 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have a := UpperHalfPlane.mdifferentiable_iff.mp
    (Derivative.normalizedDerivOfComplex_mdifferentiable (ModularFormClass.holo E₆))
  have b := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have c := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have e := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)
  exact (a.sub ((b.const_mul (6 * 12⁻¹)).mul e)).add ((c.pow 2).div_const 2)

theorem w749855 : Tendsto (⇑E₄) atImInfty (𝓝 1) := w244922 _ ⟨2, rfl⟩

theorem w326133 : Tendsto (⇑E₆) atImInfty (𝓝 1) := w244922 _ ⟨3, rfl⟩

theorem w857759 : Tendsto v113116 atImInfty (𝓝 0) := by
  have h := ((w502197 (w706283 E₄) (w884261 E₄)).sub
    ((w901590.const_mul (4 * 12⁻¹)).mul w749855)).add (w326133.div_const 3)
  rw [show (0 : ℂ) = 0 - 4 * 12⁻¹ * 1 * 1 + 1 / 3 by norm_num]
  exact h

theorem w894623 : Tendsto w731638 atImInfty (𝓝 0) := by
  have h := ((w502197 (w706283 E₆) (w884261 E₆)).sub
    ((w901590.const_mul (6 * 12⁻¹)).mul w326133)).add ((w749855.pow 2).div_const 2)
  rw [show (0 : ℂ) = 0 - 6 * 12⁻¹ * 1 * 1 + 1 ^ 2 / 2 by norm_num]
  exact h

theorem w405560 : v321794 = 0 := w641829 (k := 4) (by norm_num) v321794 w720951 w670948 w977222

theorem w135196 : v113116 = 0 := w641829 (k := 6) (by norm_num) v113116 w209251 w133460 w857759

theorem w642707 : w731638 = 0 := w641829 (k := 8) (by norm_num) w731638 w150448 w686288 w894623

theorem w424593 : w141886 := by
  intro τ
  have a := congrFun w405560 τ
  have b := congrFun w135196 τ
  have c := congrFun w642707 τ
  simp only [v321794, v113116, w731638, Pi.zero_apply] at a b c
  exact ⟨by linear_combination a, by linear_combination b, by linear_combination c⟩

theorem w723276 (f : w091487 → ℂ) :
    f ∈ w964983 ↔ ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : w091487, f t = F t := Iff.rfl

theorem w860517 {φ : ℍ → ℂ} (hφ : MDiff φ) {z : w091487 → ℂ} (w338755 : z ∈ w964983)
    (hz : ∀ s, 0 < (z s).im) : (fun s => φ ⟨z s, hz s⟩) ∈ w964983 := by
  rw [w723276] at w338755 ⊢
  obtain ⟨F, hF, w191572⟩ := w338755
  refine ⟨fun u => (φ ∘ ofComplex) (F u), ?_, ?_⟩
  · intro u hu
    have w594631 : 0 < (F u).im := by rw [← show z ⟨u, hu⟩ = F u from w191572 ⟨u, hu⟩]; exact hz _
    have hA : AnalyticAt ℂ (φ ∘ ofComplex) (F u) :=
      (UpperHalfPlane.mdifferentiable_iff.mp hφ).analyticOnNhd isOpen_upperHalfPlaneSet (F u) w594631
    exact (hA.restrictScalars (𝕜 := ℝ)).comp (hF u hu)
  · intro t
    simp only [Function.comp_apply]
    rw [← w191572 t, ofComplex_apply_of_im_pos (hz t)]

theorem w240932 {f : w091487 → ℂ} {H : ℝ → ℂ} (hH : ∀ t : w091487, f t = H t) (s : w091487) :
    v409239 f s = deriv H s := by
  unfold v409239
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [isOpen_Ioo.mem_nhds s.2] with t ht
  rw [w051291, dif_pos ht, hH]

theorem w023740 {φ : ℍ → ℂ} (hφ : MDiff φ) {F : ℝ → ℂ} {u : ℝ}
    (hF : AnalyticAt ℝ F u) (w594631 : 0 < (F u).im) :
    HasDerivAt (fun v => (φ ∘ ofComplex) (F v))
      (2 * π * I * Derivative.normalizedDerivOfComplex φ ⟨F u, w594631⟩ * deriv F u) u := by
  have h1 : DifferentiableAt ℂ (φ ∘ ofComplex) (F u) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp (hφ ⟨F u, w594631⟩)
  have h2 := h1.hasDerivAt.comp u hF.differentiableAt.hasDerivAt
  have h3 : deriv (φ ∘ ofComplex) (F u) =
      2 * π * I * Derivative.normalizedDerivOfComplex φ ⟨F u, w594631⟩ := by
    simp only [Derivative.normalizedDerivOfComplex]
    rw [← mul_assoc, mul_inv_cancel₀ v892618, one_mul]
  rw [← h3]
  exact h2

theorem w812410 {φ : ℍ → ℂ} (hφ : MDiff φ) {z : w091487 → ℂ} {F : ℝ → ℂ}
    (hF : AnalyticOnNhd ℝ F (Set.Ioo 0 1)) (w191572 : ∀ t : w091487, z t = F t) (hz : ∀ s, 0 < (z s).im)
    (s : w091487) :
    v409239 (fun s => φ ⟨z s, hz s⟩) s =
      2 * π * I * Derivative.normalizedDerivOfComplex φ ⟨z s, hz s⟩ * deriv F s := by
  have hH : ∀ t : w091487, φ ⟨z t, hz t⟩ = (φ ∘ ofComplex) (F t) := fun t => by
    simp only [Function.comp_apply]
    rw [← w191572 t, ofComplex_apply_of_im_pos (hz t)]
  have hFs : 0 < (F s).im := by rw [← w191572 s]; exact hz s
  rw [w240932 (f := fun s => φ ⟨z s, hz s⟩) (H := fun v => (φ ∘ ofComplex) (F v)) hH s,
    (w023740 hφ (hF s s.2) hFs).deriv]
  have he : (⟨F s, hFs⟩ : ℍ) = ⟨z s, hz s⟩ := UpperHalfPlane.ext (w191572 s).symm
  rw [he]

theorem w992486 (τ : ℍ) : E₄ τ ^ 3 - E₆ τ ^ 2 ≠ 0 := fun h =>
  discriminant_ne_zero τ (by rw [discriminant_eq_E₄_cube_sub_E₆_sq, h, zero_div])

theorem w317266 (τ : ℍ) : w099071.w796585 τ = 1728 * E₄ τ ^ 3 / (E₄ τ ^ 3 - E₆ τ ^ 2) := by
  simp only [w099071.w796585]
  rw [discriminant_eq_E₄_cube_sub_E₆_sq, div_div_eq_mul_div]
  ring

theorem w418348 : DifferentiableOn ℂ w211692.w478872 {w : ℂ | 0 < w.im} := by
  have a := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have b := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)
  refine (((a.pow 3).const_mul 1728).div ((a.pow 3).sub (b.pow 2)) ?_).congr ?_
  · intro w _
    exact w992486 (ofComplex w)
  · intro w hw
    change w211692.w478872 w = 1728 * E₄ (ofComplex w) ^ 3 / (E₄ (ofComplex w) ^ 3 - E₆ (ofComplex w) ^ 2)
    rw [w211692.w478872, dif_pos (show 0 < w.im from hw), w317266, ofComplex_apply_of_im_pos hw]

theorem w956165 (c : ℂ) : ∃ τ : ℍ, w099071.w796585 τ ≠ c := by
  by_contra h
  push Not at h
  have h1 : Tendsto (fun τ : ℍ => E₄ τ ^ 3) atImInfty (𝓝 1) := by simpa using w749855.pow 3
  have h2 : Tendsto (fun τ : ℍ => E₄ τ ^ 3) atImInfty (𝓝 (c * (1 ^ 3 - 1 ^ 2) / 1728)) := by
    refine ((((w749855.pow 3).sub (w326133.pow 2)).const_mul c).div_const 1728).congr
      (fun τ => ?_)
    have h3 := h τ
    rw [w317266] at h3
    rw [← h3]
    field_simp [w992486 τ]
  have h4 := tendsto_nhds_unique h1 h2
  norm_num at h4

theorem w248236 (w579066 : ℂ) (hw0 : 0 < w579066.im) (c : ℂ) : ∀ᶠ w in 𝓝[≠] w579066, w211692.w478872 w ≠ c := by
  by_contra h
  rw [Filter.not_eventually] at h
  simp only [ne_eq, not_not] at h
  have w214820 := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (w418348.analyticOnNhd isOpen_upperHalfPlaneSet) analyticOnNhd_const
    (convex_halfSpace_im_gt 0).isPreconnected hw0 h
  obtain ⟨τ, hτ⟩ := w956165 c
  apply hτ
  have h5 := w214820 (show 0 < (τ : ℂ).im from τ.im_pos)
  simp only [w211692.w478872, dif_pos (show 0 < (τ : ℂ).im from τ.im_pos)] at h5
  exact h5

theorem w376927 (z : w091487 → ℂ) (w338755 : z ∈ w964983) (hz : ∀ s, 0 < (z s).im) :
    (∃ s s' : w091487, z s ≠ z s') → ∃ s s' : w091487, w211692.w478872 (z s) ≠ w211692.w478872 (z s') := by
  rw [w723276] at w338755
  obtain ⟨F, hF, w191572⟩ := w338755
  rintro ⟨s1, s2, w713276⟩
  by_contra hcon
  push Not at hcon
  apply w713276
  have w594631 : 0 < (F s1).im := by rw [← w191572 s1]; exact hz s1
  have w450980 : ∃ᶠ u in 𝓝[≠] (s1 : ℝ), F u = F s1 := by
    by_contra w581550
    rw [Filter.not_frequently] at w581550
    have w513829 := w248236 (F s1) w594631 (w211692.w478872 (z s1))
    have hT : Tendsto F (𝓝[≠] (s1 : ℝ)) (𝓝[≠] (F s1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hF s1 s1.2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) w581550
    have h1 := hT.eventually w513829
    have h2 : ∀ᶠ u in 𝓝[≠] (s1 : ℝ), u ∈ Set.Ioo (0 : ℝ) 1 :=
      eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.mem_nhds s1.2)
    obtain ⟨u, hu1, hu2⟩ := (h1.and h2).exists
    have h3 := hcon ⟨u, hu2⟩ s1
    rw [w191572 ⟨u, hu2⟩] at h3
    exact hu1 h3
  have hconst := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hF analyticOnNhd_const
    isPreconnected_Ioo s1.2 w450980
  rw [w191572 s1, w191572 s2]
  exact (hconst s2.2).symm

end

end w211692.Z.w512445

namespace w211692.Z

open UpperHalfPlane hiding I
open Real Complex ModularForm w512445

theorem w389735 : w211692.Z.w141886 := w424593

theorem w387935 : w211692.Z.w886707 := by
  intro z w338755 hz
  have w737432 := w338755
  rw [w723276] at w737432
  obtain ⟨F, hF, w191572⟩ := w737432
  refine ⟨?_, w860517 E2_mdifferentiable w338755 hz, w860517 (ModularFormClass.holo E₄) w338755 hz,
    w860517 (ModularFormClass.holo E₆) w338755 hz, ?_, w376927 z w338755 hz⟩
  · rw [w723276]
    refine ⟨fun u => 2 * π * I / 12 * F u, fun u hu => analyticAt_const.mul (hF u hu), fun t => ?_⟩
    simp only [w191572 t]
    ring
  · intro s
    dsimp only
    have hP := w812410 E2_mdifferentiable hF w191572 hz s
    have hQ := w812410 (ModularFormClass.holo E₄) hF w191572 hz s
    have hR := w812410 (ModularFormClass.holo E₆) hF w191572 hz s
    have ht : v409239 (fun s => 2 * π * I * z s / 12) s = 2 * π * I / 12 * deriv F s := by
      rw [w240932 (f := fun s => 2 * π * I * z s / 12) (H := fun u => 2 * π * I / 12 * F u) (fun t => by simp only [w191572 t]; ring) s]
      exact ((hF s s.2).differentiableAt.hasDerivAt.const_mul _).deriv
    obtain ⟨r1, r2, w080042⟩ := w389735 ⟨z s, hz s⟩
    rw [hP, hQ, hR, ht, r1, r2, w080042]
    refine ⟨by ring, by ring, by ring, fun h => w992486 ⟨z s, hz s⟩ (sub_eq_zero.mpr h), ?_⟩
    simp only [w211692.w178212, w211692.w478872, dif_pos (hz s), w317266]

end w211692.Z
