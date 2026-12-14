import P.M11240

noncomputable section

open Complex
open scoped ContDiff

namespace w439130.w772194.w618467

open w439130.w772194

variable {n : ℕ}

private lemma w443108 {B : v506607 n → ℂ} (hB : ContDiff ℝ ∞ B) (w : v506607 n) :
    Differentiable ℝ (fun z => fderiv ℝ B z w) :=
  ((hB.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).clm_apply (differentiable_const w)

private lemma w070354 {B : v506607 n → ℂ} (hB : ContDiff ℝ ∞ B) (y w a : v506607 n) :
    fderiv ℝ (fun z => fderiv ℝ B z w) y a = fderiv ℝ (fderiv ℝ B) y a w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ B) y :=
    ((hB.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

private lemma w415818 {f g : v506607 n → ℂ} {y : v506607 n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (c : ℂ) (a : v506607 n) :
    fderiv ℝ (fun z => (f z + c * g z) / 2) y a = (fderiv ℝ f y a + c * fderiv ℝ g y a) / 2 := by
  have h : HasFDerivAt (fun z => (f z + c * g z) * 2⁻¹) _ y :=
    ((hf.hasFDerivAt.add (hg.hasFDerivAt.const_mul c)).mul_const ((2 : ℂ)⁻¹))
  simp only [div_eq_mul_inv]
  rw [h.fderiv]
  simp
  ring

private lemma w143528 {f g : v506607 n → ℂ} {y : v506607 n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (c : ℂ) (a : v506607 n) :
    fderiv ℝ (fun z => (f z - c * g z) / 2) y a = (fderiv ℝ f y a - c * fderiv ℝ g y a) / 2 := by
  have h : HasFDerivAt (fun z => (f z - c * g z) * 2⁻¹) _ y :=
    ((hf.hasFDerivAt.sub (hg.hasFDerivAt.const_mul c)).mul_const ((2 : ℂ)⁻¹))
  simp only [div_eq_mul_inv]
  rw [h.fderiv]
  simp
  ring

private lemma w971618 {B : v506607 n → ℂ} (hB : ContDiff ℝ ∞ B) (u : v506607 n) :
    Differentiable ℝ (fun z => v809484 B z u) := by
  have h1 := w443108 hB u
  have h2 := w443108 hB (I • u)
  unfold v809484
  fun_prop

private lemma w648947 {B : v506607 n → ℂ} (hB : ContDiff ℝ ∞ B) (v : v506607 n) :
    Differentiable ℝ (fun z => w117638 B z v) := by
  have h1 := w443108 hB v
  have h2 := w443108 hB (I • v)
  unfold w117638
  fun_prop

theorem w518562 {B : v506607 n → ℂ} (hB : ContDiff ℝ ∞ B) (y u v : v506607 n) :
    w117638 (fun z => v809484 B z u) y v = v809484 (fun z => w117638 B z v) y u := by
  have hs := (hB.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
  have h1 := w443108 hB u y
  have h2 := w443108 hB (I • u) y
  have h3 := w443108 hB v y
  have h4 := w443108 hB (I • v) y
  simp only [w117638, v809484]
  rw [w143528 h1 h2, w143528 h1 h2, w415818 h3 h4, w415818 h3 h4]
  simp only [w070354 hB]
  rw [hs v u, hs v (I • u), hs (I • v) u, hs (I • v) (I • u)]
  ring

theorem w891844 {P B : v506607 n → ℂ} (hP : ContDiff ℝ ∞ P) (hB : ContDiff ℝ ∞ B)
    (y u v : v506607 n) :
    w117638 (fun z => v809484 B z u - v809484 P z u * B z) y v =
      v809484 (fun z => w117638 B z v) y u - v809484 P y u * w117638 B y v - w117638 (fun z => v809484 P z u) y v * B y := by
  have w955620 := w971618 hB u y
  have w577635 := w971618 hP u y
  have w259668 := (hB.differentiable (by simp)) y
  rw [← w518562 hB]
  unfold w117638
  have h : HasFDerivAt (fun z => v809484 B z u - v809484 P z u * B z) _ y :=
    w955620.hasFDerivAt.sub (w577635.hasFDerivAt.mul w259668.hasFDerivAt)
  rw [h.fderiv]
  simp
  ring

theorem w868643 {φ : v506607 n → ℝ} {B : v506607 n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hB : ContDiff ℝ ∞ B)
    (y u v : v506607 n) :
    w117638 (fun z => v809484 B z u - v809484 (fun x => (φ x : ℂ)) z u * B z) y v =
      v809484 (fun z => w117638 B z v) y u - v809484 (fun x => (φ x : ℂ)) y u * w117638 B y v -
        w117638 (fun z => v809484 (fun x => (φ x : ℂ)) z u) y v * B y :=
  w891844 (ofRealCLM.contDiff.comp hφ) hB y u v

end w439130.w772194.w618467
