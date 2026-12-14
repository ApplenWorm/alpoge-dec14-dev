module
public import P.M10924

@[expose] public section

namespace w387988

open PowerSeries Complex Filter Topology

open UpperHalfPlane hiding I
open scoped Manifold

private noncomputable def w244015 (z : ℂ) : ℂ := EisensteinSeries.E2 (ofComplex z)

private noncomputable def w241709 (z : ℂ) : ℂ := ModularForm.E₄ (ofComplex z)

private noncomputable def w824758 (z : ℂ) : ℂ := ModularForm.E₆ (ofComplex z)

private lemma w047981 {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) {z : ℂ}
    (hz : 0 < z.im) :
    HasDerivAt (F ∘ ofComplex)
      (2 * Real.pi * I * Derivative.normalizedDerivOfComplex F (ofComplex z)) z := by
  have hd : DifferentiableAt ℂ (F ∘ ofComplex) z :=
    ((UpperHalfPlane.mdifferentiable_iff.mp hF) z hz).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)
  convert hd.hasDerivAt using 1
  have h2 : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  simp only [Derivative.normalizedDerivOfComplex, ofComplex_apply_of_im_pos hz]
  field_simp

private lemma w985500 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt w244015 (2 * Real.pi * I * ((w244015 z ^ 2 - w241709 z) / 12)) z := by
  have h := w047981 E2_mdifferentiable hz
  rw [Derivative.normalizedDerivOfComplex_E₂] at h
  have h' : HasDerivAt w244015 _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, smul_eq_mul, w244015, w241709]
  ring

private lemma w857082 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt w241709 (2 * Real.pi * I * ((w244015 z * w241709 z - w824758 z) / 3)) z := by
  have h := w047981 (F := ModularForm.E₄) ModularForm.E₄.holo' hz
  rw [Derivative.normalizedDerivOfComplex_E₄] at h
  have h' : HasDerivAt w241709 _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul, w244015, w241709, w824758]
  ring

private lemma w872614 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt w824758 (2 * Real.pi * I * ((w244015 z * w824758 z - w241709 z ^ 2) / 2)) z := by
  have h := w047981 (F := ModularForm.E₆) ModularForm.E₆.holo' hz
  rw [Derivative.normalizedDerivOfComplex_E₆] at h
  have h' : HasDerivAt w824758 _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, smul_eq_mul, w244015, w241709,
    w824758]
  ring

private lemma w267130 {z : ℂ} : w241709 z ^ 3 - w824758 z ^ 2 ≠ 0 := by
  have h := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (ofComplex z)
  have h0 := ModularForm.discriminant_ne_zero (ofComplex z)
  intro h1
  apply h0
  rw [h]
  simp only [w241709, w824758] at h1
  rw [h1, zero_div]



private noncomputable def w292775 (z : ℂ) : ℂ :=
  -1728 * (2 * Real.pi * I) * w241709 z ^ 2 * w824758 z / (w241709 z ^ 3 - w824758 z ^ 2)

private noncomputable def w914556 (z : ℂ) : ℂ :=
  -288 * (2 * Real.pi * I) ^ 2 * w241709 z *
      (w244015 z * w241709 z * w824758 z - 3 * w241709 z ^ 3 - 4 * w824758 z ^ 2) /
    (w241709 z ^ 3 - w824758 z ^ 2)

private noncomputable def w982152 (z : ℂ) : ℂ :=
  -24 * (2 * Real.pi * I) ^ 3 *
      (3 * w244015 z ^ 2 * w241709 z ^ 2 * w824758 z - 18 * w244015 z * w241709 z ^ 4 -
        24 * w244015 z * w241709 z * w824758 z ^ 2 + 95 * w241709 z ^ 3 * w824758 z +
        16 * w824758 z ^ 3) /
    (w241709 z ^ 3 - w824758 z ^ 2)

private lemma w472141 :
    w645424 = fun z ↦ 1728 * w241709 z ^ 3 / (w241709 z ^ 3 - w824758 z ^ 2) := rfl

private lemma w000862 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt w645424 (w292775 z) z := by
  have h4 := w857082 hz
  have w911673 := w872614 hz
  have hF := w267130 (z := z)
  rw [w472141]
  refine (((h4.pow 3).const_mul 1728).div ((h4.pow 3).sub (w911673.pow 2)) hF).congr_deriv ?_
  simp only [w292775, Pi.pow_apply, Pi.sub_apply]
  field_simp
  ring

private lemma w787683 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt w292775 (w914556 z) z := by
  have h4 := w857082 hz
  have w911673 := w872614 hz
  have hF := w267130 (z := z)
  have e : w292775 = fun x ↦
      (-1728 * (2 * Real.pi * I)) * w241709 x ^ 2 * w824758 x / (w241709 x ^ 3 - w824758 x ^ 2) := by
    funext x; simp only [w292775]
  rw [e]
  refine ((((h4.pow 2).const_mul (-1728 * (2 * Real.pi * I))).mul w911673).div
    ((h4.pow 3).sub (w911673.pow 2)) hF).congr_deriv ?_
  simp only [w914556, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

private lemma w191946 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt w914556 (w982152 z) z := by
  have h2 := w985500 hz
  have h4 := w857082 hz
  have w911673 := w872614 hz
  have hF := w267130 (z := z)
  have e : w914556 = fun x ↦
      (-288 * (2 * Real.pi * I) ^ 2) * w241709 x *
        (w244015 x * w241709 x * w824758 x - 3 * w241709 x ^ 3 - 4 * w824758 x ^ 2) /
      (w241709 x ^ 3 - w824758 x ^ 2) := by
    funext x; simp only [w914556]
  rw [e]
  refine (((h4.const_mul (-288 * (2 * Real.pi * I) ^ 2)).mul
    ((((h2.mul h4).mul w911673).sub ((h4.pow 3).const_mul 3)).sub ((w911673.pow 2).const_mul 4))).div
    ((h4.pow 3).sub (w911673.pow 2)) hF).congr_deriv ?_
  simp only [w982152, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

private lemma w966683 {z : ℂ} (hz : 0 < z.im) :
    deriv w645424 =ᶠ[𝓝 z] w292775 :=
  Filter.eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun _ hw ↦
    (w000862 hw).deriv

private lemma w428710 {z : ℂ} (hz : 0 < z.im) :
    deriv (deriv w645424) =ᶠ[𝓝 z] w914556 :=
  Filter.eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun _ hw ↦ by
    rw [(w966683 hw).deriv_eq]
    exact (w787683 hw).deriv

theorem w652984 {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ w645424 z := by
  have hd : DifferentiableOn ℂ w645424 upperHalfPlaneSet := fun w hw ↦
    (w000862 hw).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)

theorem w704347 {z : ℂ} (hz : 0 < z.im) :
    (2 * deriv w645424 z * deriv (deriv (deriv w645424)) z -
        3 * deriv (deriv w645424) z ^ 2) *
        (w645424 z ^ 2 * (w645424 z - 1728) ^ 2) +
      deriv w645424 z ^ 4 *
        (w645424 z ^ 2 - 1968 * w645424 z + 2654208) = 0 := by
  rw [(w428710 hz).deriv_eq,
    (w428710 hz).eq_of_nhds,
    (w966683 hz).eq_of_nhds, (w191946 hz).deriv]
  have hF := w267130 (z := z)
  simp only [w472141, w292775, w914556, w982152]
  generalize w244015 z = X at hF ⊢
  generalize w241709 z = Y at hF ⊢
  generalize w824758 z = W at hF ⊢
  field_simp
  ring

end w387988
