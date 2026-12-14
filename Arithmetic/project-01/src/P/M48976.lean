import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.w717526

open w439130.w772194

variable {N n : ℕ}

private lemma w869286 {f g h : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z)
    (hh : ContDiffAt ℝ 2 h z) (a b : ℝ) (v : ℂ) :
    w292380 (fun t => a * f t - b * g t + h t) z v = a * w292380 f z v - b * w292380 g z v + w292380 h z v := by
  have hd : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ h t := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp), hh.eventually (by simp)] with t h1 h2 h3
    exact ⟨h1.differentiableAt (by norm_num), h2.differentiableAt (by norm_num),
      h3.differentiableAt (by norm_num)⟩
  have heq : fderiv ℝ (fun t => a * f t - b * g t + h t) =ᶠ[𝓝 z]
      fun t => a • fderiv ℝ f t - b • fderiv ℝ g t + fderiv ℝ h t := by
    filter_upwards [hd] with t ⟨h1, h2, h3⟩
    exact (((h1.hasFDerivAt.const_mul a).sub (h2.hasFDerivAt.const_mul b)).add h3.hasFDerivAt).fderiv
  have hF : ∀ {k : ℂ → ℝ}, ContDiffAt ℝ 2 k z → DifferentiableAt ℝ (fderiv ℝ k) z := fun hk =>
    (hk.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold w292380
  have h2 : fderiv ℝ (fun t => a • fderiv ℝ f t - b • fderiv ℝ g t + fderiv ℝ h t) z =
      a • fderiv ℝ (fderiv ℝ f) z - b • fderiv ℝ (fderiv ℝ g) z + fderiv ℝ (fderiv ℝ h) z :=
    ((((hF hf).hasFDerivAt.const_smul a).sub ((hF hg).hasFDerivAt.const_smul b)).add (hF hh).hasFDerivAt).fderiv
  rw [heq.fderiv_eq, h2]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

private lemma w824455 {k : ℕ} {B : ℂ → Fin k → v506607 N} {z : ℂ} (hB : ContDiffAt ℝ 2 B z) :
    ContDiffAt ℝ 2 (fun t => v376252 (B t)) z := by
  have hc : ∀ a i, ContDiffAt ℝ 2 (fun t => B t a i) z := fun a i =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hB a) i
  have hs : ∀ a i, ContDiffAt ℝ 2 (fun t => star (B t a i)) z := fun a i =>
    (Complex.conjCLE.contDiff.contDiffAt).comp z (hc a i)
  have hm : ∀ a b, ContDiffAt ℝ 2 (fun t => star (B t a) ⬝ᵥ B t b) z := fun a b => by
    simp only [dotProduct, Pi.star_apply]
    exact ContDiffAt.sum fun i _ => (hs a i).mul (hc b i)
  unfold v376252
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
  refine (Complex.reCLM.contDiff.contDiffAt).comp z (ContDiffAt.sum fun σ _ => ?_)
  exact contDiffAt_const.mul (contDiffAt_prod fun i _ => hm _ _)

private lemma w584023 {y : v506607 N} (hy : y ≠ 0) : 0 < w142498 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private lemma w171340 {y : v506607 N} (hy : y ≠ 0) : ContDiffAt ℝ 2 (fun w => Real.log (w142498 w)) y := by
  have h : ContDiffAt ℝ 2 (fun w : v506607 N => w142498 w) y := by
    unfold w142498
    exact ContDiffAt.sum fun i _ => (contDiffAt_pi.1 contDiffAt_id i).norm_sq (𝕜 := ℂ)
  exact h.log (w584023 hy).ne'

theorem w656482 (hL : w566298) (w501723 : w915377) (C : w109341 N n) (δ : ℝ) {φ : v506607 N → ℝ}
    (hφ : v935088 φ) (X : ℂ → v506607 N) (B : ℂ → Fin (n + 1) → v506607 N) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hB : AnalyticAt ℂ B z) (hF : ∀ᶠ t in 𝓝 z, C.w012146 (X t) (B t)) :
    ContDiffAt ℝ 2 (fun t => w102475 δ φ (X t) (B t)) z ∧
      w292380 (fun t => w102475 δ φ (X t) (B t)) z 1 = C.v489398 δ φ (X z) (deriv X z) := by
  have hF0 := hF.self_of_nhds
  have w861617 : X z ≠ 0 := hF0.1.1
  have hXR : ContDiffAt ℝ 2 X z := (hX.contDiffAt (n := 2)).restrict_scalars ℝ
  have w885552 : ContDiffAt ℝ 2 B z := (hB.contDiffAt (n := 2)).restrict_scalars ℝ
  have w156420 : 0 < v376252 (B z) := ((w501723 N (n + 1)).1 (B z)).2.1.2 hF0.2.2
  have h1 : ContDiffAt ℝ 2 (fun t => Real.log (v376252 (B t))) z := (w824455 w885552).log w156420.ne'
  have w463900 : ContDiffAt ℝ 2 (fun w => Real.log (w142498 w)) (X z) := w171340 w861617
  have h2 : ContDiffAt ℝ 2 (fun t => Real.log (w142498 (X t))) z := w463900.comp z hXR
  have hφ2 : ContDiffAt ℝ 2 φ (X z) :=
    (hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds w861617)).of_le (by simp)
  have h3 : ContDiffAt ℝ 2 (fun t => φ (X t)) z := hφ2.comp z hXR
  have w849384 : (fun t => w102475 δ φ (X t) (B t)) = fun t =>
      (1 + δ) * Real.log (v376252 (B t)) - ((n : ℝ) + 1 - δ) * Real.log (w142498 (X t)) + φ (X t) := rfl
  refine ⟨?_, ?_⟩
  · rw [w849384]
    exact ((contDiffAt_const.mul h1).sub (contDiffAt_const.mul h2)).add h3
  · rw [w849384, w869286 h1 h2 h3]
    have e1 := C.w228863.2.2 X B z hX hB hF
    have e2 : w292380 (fun t => Real.log (w142498 (X t))) z 1 = w189011 (X z) (deriv X z) := by
      rw [show (fun t => Real.log (w142498 (X t))) = (fun w => Real.log (w142498 w)) ∘ X from rfl,
        hL.2.1 ℂ (v506607 N) _ X z 1 w463900 hX]
      exact (((w501723 N 0).2 (X z) w861617).2 _).1
    have w694113 : w292380 (fun t => φ (X t)) z 1 = w292380 φ (X z) (deriv X z) := by
      rw [show (fun t => φ (X t)) = φ ∘ X from rfl, hL.2.1 ℂ (v506607 N) _ X z 1 hφ2 hX]
      rfl
    rw [e1, e2, w694113]
    rfl

end w439130.w772194.w717526
