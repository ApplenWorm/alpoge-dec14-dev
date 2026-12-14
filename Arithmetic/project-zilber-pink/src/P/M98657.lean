import Mathlib
import P.M33870
import P.M62015
import P.M01456

namespace v648205
namespace Core
namespace w626129

open Complex Filter Topology Metric

theorem w750613 (P : ℂ → ℂ) (hP : Differentiable ℂ P)
    (hsym : v783835 P) (t : ℝ) (ht : P ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0) :
    (logDeriv P ((1 / 2 : ℂ) + (t : ℂ) * I)).re = 0 := by
  set g : ℝ → ℂ := fun σ => P ((σ : ℂ) + (t : ℂ) * I) with w697879
  have hg : ∀ σ : ℝ, HasDerivAt g (deriv P ((σ : ℂ) + (t : ℂ) * I)) σ := by
    intro σ
    have h1 : HasDerivAt (fun z : ℂ => P (z + (t : ℂ) * I)) (deriv P ((σ : ℂ) + (t : ℂ) * I))
        (σ : ℂ) := (hP _).hasDerivAt.comp_add_const (σ : ℂ) ((t : ℂ) * I)
    exact h1.comp_ofReal
  set φ : ℝ → ℝ := fun σ => ‖g σ‖ ^ 2 with w700043
  have hφ : ∀ σ : ℝ, HasDerivAt φ (2 * inner ℝ (g σ) (deriv P ((σ : ℂ) + (t : ℂ) * I))) σ :=
    fun σ => (hg σ).norm_sq
  have w645590 : (fun σ : ℝ => φ (1 - σ)) = φ := by
    funext σ
    simp only [w700043, w697879]
    have e : ((1 - σ : ℝ) : ℂ) + (t : ℂ) * I = 1 - (starRingEnd ℂ) ((σ : ℂ) + (t : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [e, hsym]
  have hA := (hφ (1 - 1 / 2)).comp_const_sub (1 : ℝ) (1 / 2)
  rw [w645590] at hA
  have hB := hφ (1 / 2)
  have huniq := hA.unique hB
  have e2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [e2] at huniq
  have w579418 : inner ℝ (g (1 / 2)) (deriv P (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) = 0 := by
    linarith
  have hs : (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = (1 / 2 : ℂ) + (t : ℂ) * I := by
    push_cast; ring
  simp only [w697879, hs] at w579418
  rw [Complex.inner] at w579418
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at w579418
  rw [logDeriv_apply, Complex.div_re, ← add_div]
  have hnum : (deriv P ((1 / 2 : ℂ) + (t : ℂ) * I)).re * (P ((1 / 2 : ℂ) + (t : ℂ) * I)).re +
      (deriv P ((1 / 2 : ℂ) + (t : ℂ) * I)).im * (P ((1 / 2 : ℂ) + (t : ℂ) * I)).im = 0 := by
    linarith
  rw [hnum, zero_div]

end w626129
end Core
end v648205
