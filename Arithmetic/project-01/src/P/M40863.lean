import Mathlib
import P.M98368
import P.M52144

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.J.w789446

open UpperHalfPlane ModularForm Filter Topology Metric
open scoped MatrixGroups

noncomputable section

theorem w421481 : DifferentiableOn ℂ (fun z => E₄ (ofComplex z)) v017302 :=
  UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)

theorem w109696 : DifferentiableOn ℂ (fun z => discriminant (ofComplex z)) v017302 :=
  UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo CuspForm.discriminant)

theorem w865792 : DifferentiableOn ℂ w478872 v017302 :=
  (w421481.pow 3).div w109696 (fun _ _ => discriminant_ne_zero _)

theorem w076011 (γ : SL(2, ℤ)) (τ : ℍ) : w796585 (γ • τ) = w796585 τ ∧
    discriminant (γ • τ) =
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ 12 * discriminant τ := by
  have hd : denom (γ : GL (Fin 2) ℝ) τ = (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) := by simp [denom]
  have hE : E₄ (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ (4 : ℤ) * E₄ τ :=
    SlashInvariantForm.slash_action_eqn'' E₄ (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ
  have hD : discriminant (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ (12 : ℤ) * discriminant τ :=
    SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ
  have w713276 : denom (γ : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero _ _
  have hΔ : discriminant τ ≠ 0 := discriminant_ne_zero τ
  simp only [zpow_ofNat] at hE hD
  refine ⟨?_, ?_⟩
  · unfold w796585
    rw [hE, hD]
    field_simp
  · rw [hD, hd]

theorem v611518 (w253539 : ℝ) (hy0 : 0 < w253539) : ∃ C : ℝ, ∀ τ : ℍ, w253539 ≤ τ.im →
    ‖discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im) := by
  set F := UpperHalfPlane.cuspFunction 1 (⇑CuspForm.discriminant) with w517647
  have w995398 : DifferentiableOn ℂ F (ball 0 1) := fun q hq =>
    (ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL (mem_ball_zero_iff.mp hq)).differentiableWithinAt
  have hF0 : F 0 = 0 :=
    CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  set r := Real.exp (-2 * Real.pi * w253539) with hr
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -2 * Real.pi * w253539 < 0 by nlinarith [Real.pi_pos])
    rwa [Real.exp_zero] at h
  have hg : ContinuousOn (dslope F 0) (closedBall 0 r) :=
    (continuousOn_dslope (closedBall_mem_nhds (0 : ℂ) (Real.exp_pos _))).mpr
      ⟨w995398.continuousOn.mono (closedBall_subset_ball hr1),
        ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
          one_mem_strictPeriods_SL (by simp)⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hg
  refine ⟨M, fun τ hτ => ?_⟩
  set q := Function.Periodic.qParam 1 (τ : ℂ) with w072005
  have hq : ‖q‖ = Real.exp (-2 * Real.pi * τ.im) := by
    rw [w072005, Function.Periodic.norm_qParam]
    simp
  have hqr : q ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, hq, hr, Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  have heq : discriminant τ = F q :=
    (SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
      one_ne_zero).symm
  have w721173 : F q = q * dslope F 0 q := by
    have := sub_smul_dslope F 0 q
    simp only [sub_zero, hF0, smul_eq_mul] at this
    exact this.symm
  rw [heq, w721173, norm_mul, hq, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _ hqr) (Real.exp_pos _).le

def G (q : ℂ) : ℂ :=
  UpperHalfPlane.cuspFunction 1 (⇑CuspForm.discriminant) q /
    UpperHalfPlane.cuspFunction 1 (⇑E₄) q ^ 3

theorem w133974 (q : ℂ) (hq : q ≠ 0) : w099071.P.w926984 q = G q := by
  simp only [w099071.P.w926984, G, UpperHalfPlane.cuspFunction,
    Function.Periodic.cuspFunction_eq_of_nonzero _ _ hq, Function.comp_apply]
  rfl

theorem w944961 : UpperHalfPlane.cuspFunction 1 (⇑E₄) 0 = 1 := by
  rw [UpperHalfPlane.cuspFunction_apply_zero one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL)
    (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)]
  exact w733392.w556726.w379089.w957642.limUnder_eq

theorem w168052 : AnalyticAt ℂ G 0 :=
  (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL).div
    ((ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL).pow 3)
    (by rw [w944961]; norm_num)

theorem w400965 : G 0 = 0 := by
  simp only [G, w944961, CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL, zero_div]

theorem w686456 : w099071.P.w926984 0 = 0 := by
  have h1 : w099071.P.w926984 0 = limUnder (𝓝[≠] (0 : ℂ)) w099071.P.w926984 :=
    Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne _ _
  rw [h1]
  apply Tendsto.limUnder_eq
  have hG : Tendsto G (𝓝[≠] 0) (𝓝 0) := by
    have := w168052.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    rwa [w400965] at this
  exact hG.congr' (eventually_nhdsWithin_of_forall fun q hq => (w133974 q hq).symm)

theorem w713502 : w099071.P.w926984 = G := by
  funext q
  by_cases hq : q = 0
  · rw [hq, w686456, w400965]
  · exact w133974 q hq

theorem w761381 : AnalyticAt ℂ w099071.P.w926984 0 := by
  rw [w713502]
  exact w168052

end

end w099071.J.w789446

namespace w099071.J.w789446

open UpperHalfPlane ModularForm Filter Topology Metric

noncomputable section

theorem w129948 : ∃ A : ℝ, ∀ τ : ℍ, A ≤ τ.im → (1 / 2 : ℝ) ≤ ‖E₄ τ‖ := by
  have h := w733392.w556726.w379089.w957642.eventually
    (ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp h
  refine ⟨A, fun τ hτ => ?_⟩
  have h1 : dist (E₄ τ) 1 < 1 / 2 := hA τ hτ
  rw [Complex.dist_eq, ← norm_sub_rev] at h1
  have h2 := norm_sub_norm_le (1 : ℂ) (E₄ τ)
  rw [norm_one] at h2
  linarith

theorem v440542 : ∃ w279962 C : ℝ, ∀ z : ℂ, w279962 ≤ z.im →
    w478872 z * w099071.P.w926984 (w221971 z) = 1 ∧ 2 * Real.pi * z.im - C ≤ Real.log ‖w478872 z‖ := by
  obtain ⟨A, hA⟩ := w129948
  obtain ⟨C1, w821773⟩ := v611518 1 one_pos
  refine ⟨max A 1, Real.log (8 * C1), fun z hz => ?_⟩
  have w922698 : 1 ≤ z.im := le_trans (le_max_right _ _) hz
  have hzpos : 0 < z.im := by linarith
  set τ : ℍ := ⟨z, hzpos⟩ with hτ
  have w827820 : τ.im = z.im := rfl
  have w346052 : w478872 z = w796585 τ := by
    unfold w478872
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hzpos]
  have hE : (1 / 2 : ℝ) ≤ ‖E₄ τ‖ := hA τ (le_trans (le_max_left _ _) hz)
  have w701250 : E₄ τ ≠ 0 := fun h => by
    rw [h, norm_zero] at hE
    norm_num at hE
  have hΔ : discriminant τ ≠ 0 := discriminant_ne_zero τ
  have hq : w221971 z = Function.Periodic.qParam 1 (τ : ℂ) := w099071.w048903 z
  have hh : w099071.P.w926984 (w221971 z) = discriminant τ / E₄ τ ^ 3 := by
    rw [hq, w133974 _ (Function.Periodic.qParam_ne_zero _), G,
      SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
        one_ne_zero,
      SlashInvariantFormClass.eq_cuspFunction E₄ τ one_mem_strictPeriods_SL one_ne_zero]
    rfl
  refine ⟨?_, ?_⟩
  · rw [w346052, hh]
    unfold w796585
    field_simp
  · rw [w346052]
    have hD := w821773 τ (by rw [w827820]; exact w922698)
    rw [w827820] at hD
    have w348293 : 0 < ‖discriminant τ‖ := norm_pos_iff.mpr hΔ
    have w354342 := Real.exp_pos (-2 * Real.pi * z.im)
    have w458711 : 0 < C1 := by
      by_contra hc
      have hc' := not_lt.mp hc
      nlinarith
    have w303042 : (1 / 8 : ℝ) ≤ ‖E₄ τ‖ ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hE 3
      norm_num at this ⊢
      linarith
    have hnj : ‖w796585 τ‖ = ‖E₄ τ‖ ^ 3 / ‖discriminant τ‖ := by
      unfold w796585
      rw [norm_div, norm_pow]
    have w022898 := Real.exp_pos (2 * Real.pi * z.im)
    have w036682 : Real.exp (2 * Real.pi * z.im) / (8 * C1) ≤ ‖w796585 τ‖ := by
      rw [hnj, div_le_div_iff₀ (by positivity) w348293]
      have hm : Real.exp (2 * Real.pi * z.im) * Real.exp (-2 * Real.pi * z.im) = 1 := by
        rw [← Real.exp_add, show 2 * Real.pi * z.im + -2 * Real.pi * z.im = 0 by ring,
          Real.exp_zero]
      calc Real.exp (2 * Real.pi * z.im) * ‖discriminant τ‖
          ≤ Real.exp (2 * Real.pi * z.im) * (C1 * Real.exp (-2 * Real.pi * z.im)) :=
            mul_le_mul_of_nonneg_left hD w022898.le
        _ = C1 := by rw [mul_left_comm, hm, mul_one]
        _ ≤ ‖E₄ τ‖ ^ 3 * (8 * C1) := by nlinarith
    have w463900 := Real.log_le_log (by positivity) w036682
    rw [Real.log_div w022898.ne' (by positivity), Real.log_exp] at w463900
    linarith

theorem w367541 : w099071.P.w153466 := by
  intro c
  obtain ⟨τ, hτ⟩ := w733392.w556726.w577515 c
  refine ⟨τ, ?_⟩
  unfold w796585
  rw [hτ, mul_div_assoc, div_self (discriminant_ne_zero τ), mul_one]

end

end w099071.J.w789446

namespace w099071.J

theorem w191729 : w099071.P.w585370 :=
  ⟨⟨w789446.w865792, w789446.w109696⟩, w789446.w076011, w789446.v611518,
    w789446.w761381, w789446.w686456, w789446.v440542⟩

theorem w124687 : w099071.P.w153466 := w789446.w367541

end w099071.J
