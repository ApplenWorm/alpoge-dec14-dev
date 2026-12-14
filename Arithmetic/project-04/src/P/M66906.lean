import P.M11240

noncomputable section

open MeasureTheory Complex ComplexConjugate
open scoped ContDiff

namespace w439130.w772194.w775668

open w439130.w772194

variable {n : ℕ}

theorem w563131 {φ : v506607 n → ℝ} {A G : v506607 n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hA : ContDiff ℝ ∞ A) (w539986 : HasCompactSupport A) (hG : ContDiff ℝ ∞ G) (u : v506607 n) :
    ∫ y, (v809484 A y u - v809484 (fun z => (φ z : ℂ)) y u * A y) * conj (G y) * (Real.exp (-φ y) : ℂ) =
      -∫ y, A y * conj (w117638 G y u) * (Real.exp (-φ y) : ℂ) := by
  set W : v506607 n → ℂ := fun y => ((Real.exp (-φ y) : ℝ) : ℂ) with hW
  set F : v506607 n → ℂ := fun y => A y * W y with hF
  set g : v506607 n → ℂ := fun y => conjCLE (G y) with hg
  have w366310 : ∀ y, HasFDerivAt φ (fderiv ℝ φ y) y := fun y =>
    (hφ.differentiable (by simp) y).hasFDerivAt
  have w380926 : ∀ y, HasFDerivAt W (ofRealCLM.comp (Real.exp (-φ y) • -(fderiv ℝ φ y))) y := fun y =>
    ofRealCLM.hasFDerivAt.comp y ((w366310 y).neg.exp)
  have w318764 : ∀ y, HasFDerivAt A (fderiv ℝ A y) y := fun y =>
    (hA.differentiable (by simp) y).hasFDerivAt
  have w023467 : ∀ y, HasFDerivAt F (A y • ofRealCLM.comp (Real.exp (-φ y) • -(fderiv ℝ φ y)) +
      W y • fderiv ℝ A y) y := fun y => (w318764 y).mul (w380926 y)
  have hgh : ∀ y, HasFDerivAt g ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ G y)) y := fun y =>
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp y ((hG.differentiable (by simp) y).hasFDerivAt)
  have hφc : ∀ y v, fderiv ℝ (fun z => (φ z : ℂ)) y v = (fderiv ℝ φ y v : ℂ) := fun y v => by
    have h : HasFDerivAt (fun z => (φ z : ℂ)) (ofRealCLM.comp (fderiv ℝ φ y)) y :=
      ofRealCLM.hasFDerivAt.comp y (w366310 y)
    rw [h.fderiv]; rfl
  have w418463 : ∀ y v, fderiv ℝ F y v = fderiv ℝ A y v * W y - A y * (fderiv ℝ φ y v : ℂ) * W y := by
    intro y v; rw [(w023467 y).fderiv]; simp [hW]; ring
  have w375690 : ∀ y v, fderiv ℝ g y v = conj (fderiv ℝ G y v) := by
    intro y v; rw [(hgh y).fderiv]; simp
  have w040182 : ContDiff ℝ ∞ W := ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ.neg)
  have w995398 : ContDiff ℝ ∞ F := hA.mul w040182
  have hgd : ContDiff ℝ ∞ g := (conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hG
  have hFc : HasCompactSupport F := w539986.mul_right
  have w049241 : Continuous (fderiv ℝ F) := w995398.continuous_fderiv (by simp)
  have w213539 : Continuous (fderiv ℝ g) := hgd.continuous_fderiv (by simp)
  have w501844 : ∀ v, ∫ y, F y * fderiv ℝ g y v = -∫ y, fderiv ℝ F y v * g y := fun v =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((w049241.clm_apply continuous_const).mul hgd.continuous).integrable_of_hasCompactSupport
        ((hFc.fderiv_apply (𝕜 := ℝ) v).mul_right))
      ((w995398.continuous.mul (w213539.clm_apply continuous_const)).integrable_of_hasCompactSupport
        hFc.mul_right)
      ((w995398.continuous.mul hgd.continuous).integrable_of_hasCompactSupport hFc.mul_right)
      (fun x _ => (w023467 x).differentiableAt) (fun x _ => (hgh x).differentiableAt)
  have e1 : ∀ y, (v809484 A y u - v809484 (fun z => (φ z : ℂ)) y u * A y) * conj (G y) * ((Real.exp (-φ y) : ℝ) : ℂ) =
      (fderiv ℝ F y u * g y - I * (fderiv ℝ F y (I • u) * g y)) / 2 := by
    intro y; simp only [v809484, hφc, w418463, hg, hW, conjCLE_apply]; ring
  have e2 : ∀ y, A y * conj (w117638 G y u) * ((Real.exp (-φ y) : ℝ) : ℂ) =
      (F y * fderiv ℝ g y u - I * (F y * fderiv ℝ g y (I • u))) / 2 := by
    intro y; simp only [w117638, w375690, hF, hW, map_div₀, map_add, map_mul, conj_I, map_ofNat]; ring
  have w674330 : ∀ v, Integrable (fun y => fderiv ℝ F y v * g y) :=  fun v =>
    ((w049241.clm_apply continuous_const).mul hgd.continuous).integrable_of_hasCompactSupport
        ((hFc.fderiv_apply (𝕜 := ℝ) v).mul_right)
  have w399631 : ∀ v, Integrable (fun y => F y * fderiv ℝ g y v) := fun v =>
    (w995398.continuous.mul (w213539.clm_apply continuous_const)).integrable_of_hasCompactSupport
        hFc.mul_right
  simp_rw [e1, e2]
  rw [integral_div, integral_div, integral_sub (w674330 u) ((w674330 _).const_mul I),
    integral_sub (w399631 u) ((w399631 _).const_mul I), integral_const_mul, integral_const_mul, w501844, w501844]
  ring

end w439130.w772194.w775668
