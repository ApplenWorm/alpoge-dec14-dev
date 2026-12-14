import P.M40020
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

open MeasureTheory Set Filter Topology

namespace w439130.w705092.Order

private theorem w567276 {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {π : Z → X} {Ω : Set X} (hπ : IsCoveringMapOn π Ω) {x : ℝ → X} {l : ℝ} (hl : 0 < l)
    (hx : ContinuousOn x (Icc 0 l)) (w535796 : ∀ θ ∈ Icc 0 l, x θ ∈ Ω) (z₀ : Z) (hz₀ : π z₀ = x 0) :
    ∃ γ : ℝ → Z, Continuous γ ∧ ∀ θ ∈ Icc 0 l, π (γ θ) = x θ := by
  have hmem : ∀ t : unitInterval, l * (t : ℝ) ∈ Icc 0 l := fun t =>
    ⟨mul_nonneg hl.le t.2.1, mul_le_of_le_one_right hl.le t.2.2⟩
  let γ₁ : C(unitInterval, Ω) :=
    ⟨fun t => ⟨x (l * t), w535796 _ (hmem t)⟩,
      ((hx.comp_continuous (continuous_const.mul continuous_subtype_val) hmem).subtype_mk _)⟩
  have hz : π z₀ ∈ Ω := hz₀ ▸ w535796 0 ⟨le_rfl, hl.le⟩
  obtain ⟨Γ, hΓ, -⟩ := hπ.isCoveringMap_restrictPreimage.exists_path_lifts γ₁ ⟨z₀, hz⟩
    (Subtype.ext (by simp [γ₁, hz₀]))
  refine ⟨fun θ => (Γ (projIcc 0 1 zero_le_one (θ / l))).1, continuous_subtype_val.comp
    (Γ.continuous.comp (continuous_projIcc.comp (continuous_id.div_const l))), ?_⟩
  intro θ hθ
  have h2 : θ / l ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hθ.1 hl.le, (div_le_one hl).2 hθ.2⟩
  have h1 := congrArg Subtype.val (congrFun hΓ (projIcc 0 1 zero_le_one (θ / l)))
  simp only [Function.comp_apply, Set.restrictPreimage, γ₁, ContinuousMap.coe_mk,
    projIcc_of_mem _ h2, MapsTo.val_restrict_apply] at h1
  show π (Γ (projIcc 0 1 zero_le_one (θ / l))).1 = x θ
  rw [projIcc_of_mem _ h2, h1, mul_div_cancel₀ θ hl.ne']

theorem w065111 : w245041 := by
  intro _ w681908 htrace X Z G T _ _ _ _ _ C π c w μ a u x η l m hC hπ hconn hl hx hη hxC hxl hm
  obtain ⟨ha, hμ, -⟩ := htrace X Z G T C π c w μ a u hC hπ hconn
  obtain ⟨-, -, -, w205301, w177628⟩ := w681908 X Z G C π hC hπ
  have h0 : (0 : ℝ) ∈ Icc 0 l := ⟨le_rfl, hl.le⟩
  have hlm : l ∈ Icc 0 l := ⟨hl.le, le_rfl⟩
  obtain ⟨z₀, hz₀⟩ := hπ.surj (x 0) (hxC 0 h0).1
  obtain ⟨γ, hγ, hγx⟩ :=
    w567276 hπ.covering hl hx (fun θ hθ => (hxC θ hθ).1) z₀ hz₀
  have w528902 : π (γ 0) ∈ C.Ω := (hγx 0 h0).symm ▸ (hxC 0 h0).1
  obtain ⟨g, hg, -⟩ := hπ.trans (γ 0) (γ l) w528902 (by rw [hγx l hlm, hγx 0 h0, hxl])
  obtain ⟨b, hb⟩ := hm γ hγ.continuousOn hγx g hg.symm
  set h : ℝ → ℝ := fun θ => u (γ θ) b with hh
  have w890221 : h l - h 0 = -m := by
    have w101753 : π (g • γ 0) ∈ C.Ω := (hπ.inv g (γ 0)).symm ▸ w528902
    have e1 := hconn.shift (g • γ 0) b (g • b) m w101753 hb
    have e2 := hconn.inv g (γ 0) b w528902
    simp only [hh, ← hg]
    linarith
  have hloc : ∀ w930615 ∈ Icc 0 l, ∃ φ : ℂ → ℝ, (∀ᶠ θ in 𝓝[Icc 0 l] w930615, h θ = φ (η θ)) ∧
      DifferentiableAt ℝ φ (η w930615) ∧ ‖a (x w930615) + fderiv ℝ φ (η w930615)‖ ^ 2 ≤ μ (x w930615) := by
    intro w930615 hθ₀
    have hz : π (γ w930615) ∈ C.Ω := (hγx w930615 hθ₀).symm ▸ (hxC w930615 hθ₀).1
    have hp : ∀ θ ∈ Icc 0 l, C.p (π (γ θ)) 0 = η θ := fun θ hθ => by
      rw [hγx θ hθ]; exact (hxC θ hθ).2
    obtain ⟨O, τ, hτ, hO, w445545⟩ := w205301 (γ w930615) hz
    rw [hp w930615 hθ₀] at hO w445545
    have w000881 := ((w177628 O τ hτ).2.1 (η w930615) hO).1
    rw [w445545] at w000881
    have ht : Tendsto γ (𝓝[Icc 0 l] w930615) (𝓝[π ⁻¹' C.Ω] (γ w930615)) :=
      tendsto_nhdsWithin_iff.2 ⟨hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun θ hθ => show π (γ θ) ∈ C.Ω from
          (hγx θ hθ).symm ▸ (hxC θ hθ).1⟩
    obtain ⟨-, -, hu1, hbound⟩ := hconn.leaf O τ hτ
    refine ⟨fun t => u (τ t) b, ?_, ((hu1 b).differentiableOn one_ne_zero (η w930615) hO).differentiableAt
      (hτ.1.mem_nhds hO), ?_⟩
    · filter_upwards [ht.eventually w000881, self_mem_nhdsWithin] with θ e hθ
      rw [hp θ hθ] at e
      simp only [hh, e]
    · have := (hbound (η w930615) hO).2.2 b
      rwa [w445545, hγx w930615 hθ₀] at this
  have w387727 : Differentiable ℝ η := hη.differentiable one_ne_zero
  have w018422 : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have w581741 : uIcc 0 l = Icc 0 l := uIcc_of_le hl.le
  have hcont : ContinuousOn h (Icc 0 l) := fun w930615 hθ₀ => by
    obtain ⟨φ, w000881, hφ, -⟩ := hloc w930615 hθ₀
    exact (hφ.continuousAt.comp w387727.continuous.continuousAt).continuousWithinAt.congr_of_eventuallyEq
      w000881 (w000881.self_of_nhdsWithin hθ₀)
  have hderiv : ∀ w930615 ∈ Ioo 0 l, HasDerivAt h (deriv h w930615) w930615 ∧
      |a (x w930615) (deriv η w930615) + deriv h w930615| ≤ √(μ (x w930615)) * ‖deriv η w930615‖ := by
    intro w930615 hθ₀
    obtain ⟨φ, w000881, hφ, hb⟩ := hloc w930615 (Ioo_subset_Icc_self hθ₀)
    have w597734 : h =ᶠ[𝓝 w930615] φ ∘ η := by
      rwa [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hθ₀.1 hθ₀.2)] at w000881
    have hd : HasDerivAt h (fderiv ℝ φ (η w930615) (deriv η w930615)) w930615 :=
      (hφ.hasFDerivAt.comp_hasDerivAt w930615 (w387727 w930615).hasDerivAt).congr_of_eventuallyEq w597734
    rw [hd.deriv]
    refine ⟨hd, ?_⟩
    have hn : ‖a (x w930615) + fderiv ℝ φ (η w930615)‖ ≤ √(μ (x w930615)) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hb
    calc |a (x w930615) (deriv η w930615) + fderiv ℝ φ (η w930615) (deriv η w930615)|
        = ‖(a (x w930615) + fderiv ℝ φ (η w930615)) (deriv η w930615)‖ := by
          rw [Real.norm_eq_abs, add_apply]
      _ ≤ ‖a (x w930615) + fderiv ℝ φ (η w930615)‖ * ‖deriv η w930615‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ √(μ (x w930615)) * ‖deriv η w930615‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
  have hmaps : MapsTo x (Icc 0 l) C.Ω := fun θ hθ => (hxC θ hθ).1
  have w539986 : ContinuousOn (fun θ => a (x θ) (deriv η θ)) (Icc 0 l) :=
    (ha.comp hx hmaps).clm_apply w018422.continuousOn
  have hBc : ContinuousOn (fun θ => √(μ (x θ)) * ‖deriv η θ‖) (Icc 0 l) :=
    (hμ.comp hx hmaps).sqrt.mul (continuous_norm.comp w018422).continuousOn
  have hA : IntervalIntegrable (fun θ => a (x θ) (deriv η θ)) volume 0 l :=
    (w581741 ▸ w539986).intervalIntegrable
  have hB : IntervalIntegrable (fun θ => √(μ (x θ)) * ‖deriv η θ‖) volume 0 l :=
    (w581741 ▸ hBc).intervalIntegrable
  obtain ⟨w961900, w091560⟩ := isCompact_Icc.exists_bound_of_continuousOn w539986
  obtain ⟨w701186, w860498⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
  have hD : IntervalIntegrable (deriv h) volume 0 l := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).2
      (IntegrableOn.of_bound measure_Ioo_lt_top (stronglyMeasurable_deriv h).aestronglyMeasurable
        (w701186 + w961900) (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ => ?_))
    have e1 := (hderiv θ hθ).2
    have e2 := w091560 θ (Ioo_subset_Icc_self hθ)
    have w694113 := w860498 θ (Ioo_subset_Icc_self hθ)
    rw [Real.norm_eq_abs] at e2 w694113 ⊢
    have w033666 := le_abs_self (√(μ (x θ)) * ‖deriv η θ‖)
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have w669352 : ∫ θ in (0 : ℝ)..l, deriv h θ = h l - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.le hcont
      (fun θ hθ => (hderiv θ hθ).1) hD
  have hsum : (∫ θ in (0 : ℝ)..l, a (x θ) (deriv η θ)) - m =
      ∫ θ in (0 : ℝ)..l, (a (x θ) (deriv η θ) + deriv h θ) := by
    rw [intervalIntegral.integral_add hA hD, w669352, w890221, sub_eq_add_neg]
  rw [hsum]
  refine (intervalIntegral.abs_integral_le_integral_abs hl.le).trans ?_
  exact intervalIntegral.integral_mono_on_of_le_Ioo hl.le (hA.add hD).abs hB
    fun θ hθ => (hderiv θ hθ).2

end w439130.w705092.Order
