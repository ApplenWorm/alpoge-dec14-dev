import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w997988

open Complex Set Filter Topology

noncomputable def w972899 (g s : ℂ → ℂ) (z : ℂ) : ℂ :=
  if s z = 0 then deriv g z / deriv s z else g z / s z

theorem w759559 {g s : ℂ → ℂ} {z : ℂ} (h : s z ≠ 0) : w972899 g s z = g z / s z := by
  simp [w972899, h]

theorem w516515 {g s : ℂ → ℂ} {z : ℂ} (h : s z = 0) :
    w972899 g s z = deriv g z / deriv s z := by
  simp [w972899, h]

theorem w567395 {g s : ℂ → ℂ} {z : ℂ} (hg : s z = 0 → g z = 0) : s z * w972899 g s z = g z := by
  by_cases h : s z = 0
  · simp [h, hg h]
  · rw [w759559 h]; field_simp

theorem w525471 {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U) {z : ℂ} (hz : z ∈ U)
    (w579418 : s z = 0 → g z = 0 ∧ deriv s z ≠ 0) : DifferentiableAt ℂ (w972899 g s) z := by
  have w510741 : U ∈ 𝓝 z := hU.mem_nhds hz
  by_cases h0 : s z = 0
  · obtain ⟨w101753, hds⟩ := w579418 h0
    have dg : DifferentiableOn ℂ (dslope g z) U := (Complex.differentiableOn_dslope w510741).2 hg
    have w398810 : DifferentiableOn ℂ (dslope s z) U := (Complex.differentiableOn_dslope w510741).2 hs
    have w150373 : dslope s z z ≠ 0 := by rw [dslope_same]; exact hds
    have hcont : ContinuousAt (dslope s z) z := (w398810.differentiableAt w510741).continuousAt
    have w000881 : ∀ᶠ w in 𝓝 z, dslope s z w ≠ 0 := hcont.eventually_ne w150373
    have heq : w972899 g s =ᶠ[𝓝 z] fun w => dslope g z w / dslope s z w := by
      filter_upwards [w000881] with w hw
      by_cases hwz : w = z
      · subst hwz; rw [w516515 h0, dslope_same, dslope_same]
      · have w542335 : w - z ≠ 0 := sub_ne_zero.2 hwz
        have w221939 : s w ≠ 0 := by
          intro w221939; apply hw
          rw [dslope_of_ne _ hwz, slope_def_module, w221939, h0]; simp
        rw [w759559 w221939, dslope_of_ne _ hwz, dslope_of_ne _ hwz, slope_def_module,
          slope_def_module, w101753, h0]
        simp only [sub_zero, smul_eq_mul]
        field_simp
    exact ((dg.differentiableAt w510741).div (w398810.differentiableAt w510741) w150373).congr_of_eventuallyEq heq
  · have hcont : ContinuousAt s z := (hs.differentiableAt w510741).continuousAt
    have w000881 : ∀ᶠ w in 𝓝 z, s w ≠ 0 := hcont.eventually_ne h0
    have heq : w972899 g s =ᶠ[𝓝 z] fun w => g w / s w := by
      filter_upwards [w000881] with w hw; rw [w759559 hw]
    exact ((hg.differentiableAt w510741).div (hs.differentiableAt w510741) h0).congr_of_eventuallyEq heq

theorem w360035 {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U)
    (w579418 : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0) : DifferentiableOn ℂ (w972899 g s) U :=
  fun z hz => (w525471 hU hg hs hz (w579418 z hz)).differentiableWithinAt

theorem w585152 {g s : ℂ → ℂ} {U F : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U)
    (w295084 : ContinuousOn g F) (w890153 : Continuous s)
    (w579418 : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0)
    (hout : ∀ z ∈ F, z ∉ U → s z ≠ 0) : ContinuousOn (w972899 g s) F := by
  intro z hz
  by_cases w453528 : z ∈ U
  · exact (w525471 hU hg hs w453528 (w579418 z w453528)).continuousAt.continuousWithinAt
  · have h0 := hout z hz w453528
    have w000881 : ∀ᶠ w in 𝓝 z, s w ≠ 0 := w890153.continuousAt.eventually_ne h0
    have heq : w972899 g s =ᶠ[𝓝[F] z] fun w => g w / s w := by
      filter_upwards [nhdsWithin_le_nhds w000881] with w hw; rw [w759559 hw]
    exact ((w295084 z hz).div w890153.continuousAt.continuousWithinAt h0).congr_of_eventuallyEq heq
      (w759559 h0)

theorem w063640 {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : Differentiable ℂ s)
    (w295084 : ContinuousOn g (closure U))
    (w579418 : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0)
    (hout : ∀ z ∈ closure U, z ∉ U → s z ≠ 0) : DiffContOnCl ℂ (w972899 g s) U :=
  ⟨w360035 hU hg hs.differentiableOn w579418,
    w585152 hU hg hs.differentiableOn w295084 hs.continuous w579418 hout⟩

end w733392.w556726.w997988
