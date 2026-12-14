import P.M11240

noncomputable section

open Complex ComplexConjugate
open scoped ContDiff

namespace w439130.w772194.w880512

open w439130.w772194

variable {n : ℕ}

private lemma w561314 (c : ℂ) (w : v506607 n) : c • w = c.re • w + c.im • (I • w) := by
  conv_lhs => rw [← re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

private lemma w941209 (c : ℂ) (w : v506607 n) : I • (c • w) = (-c.im) • w + c.re • (I • w) := by
  rw [smul_smul, w561314 (I * c) w]
  simp

private lemma w460021 (ℓ : v506607 n →L[ℝ] ℂ) (c : ℂ) (w : v506607 n) :
    (ℓ (c • w) - I * ℓ (I • (c • w))) / 2 = c * ((ℓ w - I * ℓ (I • w)) / 2) := by
  rw [w941209, w561314 c w]
  simp only [map_add, map_smul, Complex.real_smul, ofReal_neg]
  conv_rhs => rw [← re_add_im c]
  ring_nf
  rw [I_sq]
  ring

private lemma w327050 (ℓ : v506607 n →L[ℝ] ℂ) (c : ℂ) (w : v506607 n) :
    (ℓ (c • w) + I * ℓ (I • (c • w))) / 2 = conj c * ((ℓ w + I * ℓ (I • w)) / 2) := by
  rw [w941209, w561314 c w]
  simp only [map_add, map_smul, Complex.real_smul, ofReal_neg]
  conv_rhs => rw [← re_add_im c]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  ring_nf
  rw [I_sq]
  ring

private lemma w448123 (ℓ : v506607 n →L[ℝ] ℂ) (c : Fin n → ℂ) (e : Fin n → v506607 n) :
    (ℓ (∑ k, c k • e k) - I * ℓ (I • ∑ k, c k • e k)) / 2 =
      ∑ k, c k * ((ℓ (e k) - I * ℓ (I • e k)) / 2) := by
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => w460021 ℓ (c k) (e k)

private lemma w482609 (ℓ : v506607 n →L[ℝ] ℂ) (c : Fin n → ℂ) (e : Fin n → v506607 n) :
    (ℓ (∑ k, c k • e k) + I * ℓ (I • ∑ k, c k • e k)) / 2 =
      ∑ k, conj (c k) * ((ℓ (e k) + I * ℓ (I • e k)) / 2) := by
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => w327050 ℓ (c k) (e k)

private lemma w511873 (f : v506607 n → ℂ) (y : v506607 n) (c : Fin n → ℂ) (e : Fin n → v506607 n) :
    w117638 f y (∑ k, c k • e k) = ∑ k, conj (c k) * w117638 f y (e k) :=
  w482609 (fderiv ℝ f y) c e

private lemma w341673 {φ : v506607 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (w y b : v506607 n) :
    fderiv ℝ (fun z => v809484 (fun x => (φ x : ℂ)) z w) y b =
      ((fderiv ℝ (fderiv ℝ φ) y b w : ℂ) - I * (fderiv ℝ (fderiv ℝ φ) y b (I • w) : ℂ)) / 2 := by
  have h1 : ∀ z, fderiv ℝ (fun x => (φ x : ℂ)) z = ofRealCLM.comp (fderiv ℝ φ z) := fun z =>
    (ofRealCLM.hasFDerivAt.comp z ((hφ.differentiable (by simp)) z).hasFDerivAt).fderiv
  have w990265 : (fun z => v809484 (fun x => (φ x : ℂ)) z w) =
      fun z => (2 : ℂ)⁻¹ * ((fderiv ℝ φ z w : ℂ) - I * (fderiv ℝ φ z (I • w) : ℂ)) := by
    funext z; simp [v809484, h1]; ring
  have hD : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) y) y :=
    ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y).hasFDerivAt
  have hw : ∀ v, HasFDerivAt (fun z => ((fderiv ℝ φ z v : ℝ) : ℂ))
      (ofRealCLM.comp ((fderiv ℝ φ y).comp 0 + (fderiv ℝ (fderiv ℝ φ) y).flip v)) y := fun v =>
    ofRealCLM.hasFDerivAt.comp y (hD.clm_apply (hasFDerivAt_const v y))
  have hh : HasFDerivAt (fun z => (2 : ℂ)⁻¹ * ((fderiv ℝ φ z w : ℂ) - I * (fderiv ℝ φ z (I • w) : ℂ))) _ y :=
    ((hw w).sub ((hw (I • w)).const_mul I)).const_mul (2 : ℂ)⁻¹
  rw [w990265, hh.fderiv]
  simp
  ring

private lemma w142040 {φ : v506607 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (w y b : v506607 n) :
    w117638 (fun z => v809484 (fun x => (φ x : ℂ)) z w) y b =
      (((fderiv ℝ (fderiv ℝ φ) y b w : ℂ) - I * (fderiv ℝ (fderiv ℝ φ) y b (I • w) : ℂ)) / 2 +
        I * (((fderiv ℝ (fderiv ℝ φ) y (I • b) w : ℂ) -
          I * (fderiv ℝ (fderiv ℝ φ) y (I • b) (I • w) : ℂ)) / 2)) / 2 := by
  simp only [w117638]
  rw [w341673 hφ, w341673 hφ]

private lemma w972778 {φ : v506607 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : v506607 n) :
    (w292380 φ y a : ℂ) = w117638 (fun z => v809484 (fun x => (φ x : ℂ)) z a) y a := by
  rw [w142040 hφ]
  have hs := (hφ.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
  rw [hs (I • a) a]
  simp only [w292380]
  push_cast
  ring_nf
  rw [I_sq]
  ring

private lemma w111366 {φ : v506607 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y b : v506607 n) (c : Fin n → ℂ)
    (e : Fin n → v506607 n) :
    w117638 (fun z => v809484 (fun x => (φ x : ℂ)) z (∑ k, c k • e k)) y b =
      ∑ k, c k * w117638 (fun z => v809484 (fun x => (φ x : ℂ)) z (e k)) y b := by
  simp only [w142040 hφ]
  have h1 := w448123 (ofRealCLM.comp (fderiv ℝ (fderiv ℝ φ) y b)) c e
  have h2 := w448123 (ofRealCLM.comp (fderiv ℝ (fderiv ℝ φ) y (I • b))) c e
  simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply] at h1 h2
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem w988182 {φ : v506607 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : v506607 n) :
    (w292380 φ y a : ℂ) = ∑ j, ∑ k, conj (a j) * a k *
      w117638 (fun z => v809484 (fun x => (φ x : ℂ)) z (w984732 k)) y (w984732 j) := by
  have ha : a = ∑ j, a j • w984732 j := by
    ext i
    simp [w984732, Pi.single_apply]
  rw [w972778 hφ]
  conv_lhs => rw [ha]
  rw [w511873]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w111366 hφ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end w439130.w772194.w880512
