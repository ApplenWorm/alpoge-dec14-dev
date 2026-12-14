import Mathlib
import P.M33870
import P.M62015
import P.M01456
import P.M58045
import P.M13335
import P.M21735
import P.M17939
import P.M66970
import P.M81026

namespace v648205

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace v481545

private lemma w014188 {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Gammaℝ s := by
  have h := (differentiable_Gammaℝ_inv s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
  have he : (fun t : ℂ ↦ (Gammaℝ t)⁻¹)⁻¹ = Gammaℝ := by
    funext t
    simp
  rwa [he] at h

private lemma w817668 {s : ℂ} (hs : 0 < s.re) :
    deriv Gammaℂ s / Gammaℂ s = logDeriv Gammaℝ s + logDeriv Gammaℝ (s + 1) := by
  have hs1 : 0 < (s + 1).re := by simp; linarith
  have w990265 : Gammaℂ = Gammaℝ * (Gammaℝ ∘ fun t : ℂ ↦ t + 1) := by
    funext t
    simp [Gammaℝ_mul_Gammaℝ_add_one]
  have hg : DifferentiableAt ℂ (fun t : ℂ ↦ t + 1) s := by fun_prop
  rw [← logDeriv_apply, w990265, logDeriv_mul s (Gammaℝ_ne_zero_of_re_pos hs)
    (by simpa using Gammaℝ_ne_zero_of_re_pos hs1) (w014188 hs)
    ((w014188 hs1).comp s hg)]
  have hc := logDeriv_comp (f := Gammaℝ) (g := fun t : ℂ ↦ t + 1)
    (w014188 hs1) hg
  rw [hc]
  simp

theorem w595365 (hL : w740790) (hFE : w230043) (hO : w784830) (K : Type) [Field K]
    [NumberField K] :
    Core.w923874 (w700534 hFE K) (fun n ↦ (w253713 K n : ℂ)) 1
      (nrRealPlaces K + nrComplexPlaces K) (nrComplexPlaces K) |(discr K : ℝ)| := by
  refine ⟨w467062 hFE K, w807354 hFE hO K, fun s h ↦ w397567 hL hFE K h,
    ?_, ?_, ?_⟩
  · have hd : discr K ≠ 0 := discr_ne_zero K
    have h1 : (1 : ℤ) ≤ |discr K| := Int.one_le_abs hd
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|discr K| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h2
  · intro n
    have hrank := card_add_two_mul_card_eq_rank K
    rw [Complex.norm_real, Real.norm_of_nonneg (w448728 n)]
    refine (w485372 n).trans (le_of_eq ?_)
    rw [← hrank]
    push_cast
    ring
  · intro s hs
    have hs0 : 0 < s.re := by linarith
    rw [logDeriv_apply, w234299 hFE K hs, w817668 hs0, ← logDeriv_apply]
    unfold Core.w736482
    push_cast
    ring

theorem w790054 (hFE : w230043) (K : Type) [Field K] [NumberField K] :
    Core.v783835 (w700534 hFE K) := by
  intro s
  rw [w481830 hFE K, w287370 hFE K, Complex.norm_conj]

end v481545

end v648205
