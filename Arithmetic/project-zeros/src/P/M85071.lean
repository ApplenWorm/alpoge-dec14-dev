module

public import P.M39422
public import P.M01200
public import P.M71877
public import P.M78253
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace w920300.w124839

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem w617986 {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} {R : ℕ}
    (hu0 : 1 ≤ u0) (w647932 : 0 < Δ) (w289730 : Δ ≤ 1) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (τ : G) :
    Measurable (fun u => w211789 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) ∧
      (∀ u, |w211789 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| ≤ 4) ∧
      ∫ u in (0 : ℝ)..T, |w211789 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| ≤
        8 * (1 + |γ|) * Δ * (1 + w089582 u0 T) ∧
      BoundedVariationOn (fun u => w211789 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc 0 T) ∧
      (eVariationOn (fun u => w211789 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc 0 T)).toReal ≤ 20 * (1 + |γ|) * (1 + w089582 u0 T) := by
  have hT : 0 ≤ T := le_trans (by positivity) hRT
  have w752010 : 0 < u0 := by linarith
  have hM : 0 ≤ w089582 u0 T :=
    mul_nonneg w752010.le (Real.log_nonneg (by have := div_nonneg hT w752010.le; linarith))
  have hV := w541110.w189442 (γ := γ) hψ hu0 w647932 w289730 hRT hTR τ
  refine ⟨(w094157.w392565 γ ψ u0 T Δ R τ).sub
      (w094157.w625860 γ ψ u0 T τ), fun u => ?_,
    w332527.w563688 (γ := γ) hψ hu0 w647932 w289730 hRT hTR τ,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hV⟩
  obtain ⟨h1, h2⟩ := w094157.w080294 (γ := γ) hψ w752010 T w647932 R τ u
  obtain ⟨h3, -, h4⟩ := w094157.v652722 (γ := γ) hψ w752010 T τ u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem w533627 {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T : ℝ} (hu0 : 0 < u0)
    (hT : 0 ≤ T) (τ : G) :
    Measurable (target γ ψ u0 T τ) ∧
      (∀ u, 0 ≤ target γ ψ u0 T τ u ∧ target γ ψ u0 T τ u ≤ 2 * (u0 / (u0 + max u 0))) ∧
      (∀ u, u ∉ Set.Icc 0 T → target γ ψ u0 T τ u = 0) ∧
      ∫ u in (0 : ℝ)..T, target γ ψ u0 T τ u ≤ 2 * w089582 u0 T := by
  refine ⟨w094157.w625860 γ ψ u0 T τ, fun u => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨h1, h2, -⟩ := w094157.v652722 (γ := γ) hψ hu0 T τ u
    exact ⟨h1, h2⟩
  · unfold target
    exact if_neg hu
  · have hcont : ContinuousOn (fun u : ℝ => 2 * (u0 / (u0 + u))) (Set.uIcc 0 T) := by
      intro u hu
      rw [Set.uIcc_of_le hT] at hu
      have : u0 + u ≠ 0 := by linarith [hu.1]
      fun_prop (disch := assumption)
    have hmono : (∫ u in (0 : ℝ)..T, target γ ψ u0 T τ u) ≤
        ∫ u in (0 : ℝ)..T, 2 * (u0 / (u0 + u)) :=
      intervalIntegral.integral_mono_on hT
        (w094157.w476938 (γ := γ) hψ hu0 T τ 0 T) hcont.intervalIntegrable
        fun u hu => by
          have := (w094157.v652722 (γ := γ) hψ hu0 T τ u).2.1
          rwa [max_eq_left hu.1] at this
    have w560534 : ∫ u in (0 : ℝ)..T, 2 * (u0 / (u0 + u)) = 2 * w089582 u0 T := by
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) u0, add_zero,
        integral_inv_of_pos hu0 (by linarith)]
      unfold w089582
      congr 2
      field_simp
    linarith

end w920300.w124839
