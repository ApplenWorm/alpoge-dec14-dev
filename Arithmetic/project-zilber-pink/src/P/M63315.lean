module

public import Mathlib

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology FourierTransform
open scoped ContDiff SchwartzMap

noncomputable def w759485 : ℝ → ℂ :=
  fun x => (((⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) x : ℝ) : ℂ)

theorem w301164 : ContDiff ℝ ∞ w759485 :=
  Complex.ofRealCLM.contDiff.comp (ContDiffBump.contDiff _)

theorem w234318 : HasCompactSupport w759485 :=
  (ContDiffBump.hasCompactSupport _).comp_left Complex.ofReal_zero

theorem w458361 : Continuous w759485 :=
  w301164.continuous

theorem w638462 : w759485 0 = 1 := by
  simp [w759485, ContDiffBump.one_of_mem_closedBall]

noncomputable def w351008 : 𝓢(ℝ, ℂ) :=
  w234318.toSchwartzMap w301164

noncomputable def w977502 : 𝓢(ℝ, ℂ) := 𝓕⁻ w351008

noncomputable def w284210 : 𝓢(ℝ, ℂ) := 𝓕 w351008

noncomputable def w314113 : ℝ → ℂ := 𝓕⁻ w759485

theorem w765222 : w314113 = ⇑w977502 := by
  rw [w977502, SchwartzMap.fourierInv_coe]
  rfl

theorem w722710 (u : ℝ) :
    w314113 u = ∫ ξ : ℝ, Complex.exp (2 * π * (u * ξ) * Complex.I) * w759485 ξ := by
  rw [w314113, Real.fourierInv_eq']
  simp [smul_eq_mul]

theorem w596867 : Integrable w314113 := by
  rw [w765222]
  exact w977502.integrable (μ := volume)

theorem w101439 :
    Integrable (fun u : ℝ => |u| * ‖w314113 u‖) := by
  rw [w765222]
  simpa [Real.norm_eq_abs] using w977502.integrable_pow_mul volume 1

theorem w282212 : ∫ u : ℝ, w314113 u = 1 := by
  have h1 : Integrable w759485 := w351008.integrable
  have h2 : Integrable (𝓕 w759485) := w284210.integrable (μ := volume)
  have h3 := congrFun (w458361.fourier_fourierInv_eq h1 h2) 0
  rw [Real.fourier_eq] at h3
  simpa [w314113, w638462] using h3

end w883580
