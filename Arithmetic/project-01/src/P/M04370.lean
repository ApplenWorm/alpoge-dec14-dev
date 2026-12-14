import Mathlib

namespace w675311.w776185.w774718
open Filter Topology Complex MeasureTheory
open scoped ContDiff InnerProductSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {φ : (Fin n → ℂ) → ℂ} {f : (Fin n → ℂ) → V} {y : Fin n → ℂ} {t : V}

theorem v811181 (h : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) φ y) (e : f =ᶠ[𝓝 y] fun z => φ z • t) : ContDiffAt ℝ ∞ f y :=
  ((h.restrict_scalars ℝ).smul contDiffAt_const).congr_of_eventuallyEq e

theorem v460242 (h : DifferentiableAt ℂ φ y) (e : f =ᶠ[𝓝 y] fun z => φ z • t) (w : Fin n → ℂ) : fderiv ℝ f y w = fderiv ℂ φ y w • t := by
  rw [e.fderiv_eq, ((h.hasFDerivAt.smul_const t).restrictScalars ℝ).fderiv]
  rfl

theorem v054026 (h : DifferentiableAt ℂ φ y) (e : f =ᶠ[𝓝 y] fun z => φ z • t) (j : Fin n) :
    fderiv ℝ f y (Pi.single j 1) + I • fderiv ℝ f y (Pi.single j I) = 0 := by
  have s : (Pi.single j I : Fin n → ℂ) = I • (Pi.single j 1 : Fin n → ℂ) := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [v460242 h e, v460242 h e, s, map_smul, smul_smul, smul_eq_mul, ← mul_assoc, I_mul_I, neg_one_mul, neg_smul, add_neg_cancel]

theorem w687699 (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] : ∃ ρ : (V →L[ℂ] V) →ₐ[ℂ] Module.End ℂ V, ∀ X v, ρ X v = X v :=
  ⟨AlgHom.mk' ContinuousLinearMap.toLinearMapRingHom fun _ _ => rfl, fun _ _ => rfl⟩

theorem v728589 (q : V →L⋆[ℂ] V →L[ℂ] ℂ) (h : q t t = 1) (c : ℂ) (r : ℝ) : q (c • t) (c • t) / r = (‖c‖ ^ 2 / r : ℝ) := by
  rw [map_smul, map_smulₛₗ, ContinuousLinearMap.smul_apply, h, smul_eq_mul, smul_eq_mul, mul_one, mul_conj']
  push_cast
  rfl

theorem w225675 {S M : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [MeasurableSpace M] {μ : Measure M} {s : S} {F : M → ℝ}
    (h : ⟪s, s⟫_ℂ = ∫ x, (F x : ℂ) ∂μ) : ‖s‖ ^ 2 = ∫ x, F x ∂μ := by
  rw [inner_self_eq_norm_sq_to_K, integral_complex_ofReal] at h
  exact ofReal_injective ((ofReal_pow _ _).trans h)

theorem w569107 (e : ((Fin n → ℂ) →L[ℝ] ℂ) →L[ℂ] V →L[ℂ] V) (ξ : Fin n → (Fin n → ℂ) →L[ℝ] ℂ) (a : Fin n → V →L[ℂ] V)
    (J : (Fin n → ℂ) →L[ℝ] Fin n → ℂ) {W : (Fin n → ℂ) → Fin n → ℂ} (h : ContDiffAt ℝ ∞ W y) :
    ContDiffAt ℝ ∞ (fun z => ∑ j, e (ξ j ∘L ((1 / 2 : ℝ) • (fderiv ℝ W z + J ∘L fderiv ℝ W z ∘L J))) * a j) y := by
  have d : ContDiffAt ℝ ∞ (fderiv ℝ W) y := h.fderiv_right (le_of_eq rfl)
  exact ContDiffAt.sum fun j _ => ((e.restrictScalars ℝ).contDiff.contDiffAt.comp y (contDiffAt_const.clm_comp
    ((d.add (contDiffAt_const.clm_comp (d.clm_comp contDiffAt_const))).const_smul _))).mul contDiffAt_const

theorem w716378 (i : (Fin n → ℂ) →L[ℝ] V →L[ℂ] V) {W : (Fin n → ℂ) → Fin n → ℂ} (h : ContDiffAt ℝ ∞ W y) :
    ContDiffAt ℝ ∞ (fun z => (1 / 2 : ℂ) • (i (W z) - I • i (I • W z))) y :=
  ((i.contDiff.contDiffAt.comp y h).sub ((i.contDiff.contDiffAt.comp y (h.const_smul I)).const_smul I)).const_smul _

end w675311.w776185.w774718
