module
public import P.M27299

@[expose] public section

namespace w387988

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma w399080 (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.E₄ (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo ModularForm.E₄)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma w393102 (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.E₆ (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo ModularForm.E₆)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma w975047 (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.discriminant (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (CuspFormClass.holo CuspForm.discriminant)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma w835119 {g : ℂ → ℂ} {x c : ℂ} (hg : AnalyticAt ℂ g x)
    (hd : HasDerivAt g c x) (hc : c ≠ 0) : analyticOrderAt (fun z => g z - g x) x = 1 :=
  hg.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (hd.deriv ▸ hc)

theorem w327330 : w828645 := by
  intro τ₀
  have hΔ : ModularForm.discriminant τ₀ ≠ 0 := ModularForm.discriminant_ne_zero τ₀
  have w983910 := (w975047 τ₀).inv (ModularForm.discriminant_ne_zero _)
  have hinv :
      analyticOrderAt (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ (τ₀ : ℂ) = 0 :=
    w983910.analyticOrderAt_eq_zero.2 (by simp [ModularForm.discriminant_ne_zero])
  split_ifs with h0 h1
  · have w370334 : ModularForm.E₄ τ₀ = 0 := by
      simpa [w949631, hΔ] using h0
    have w952345 : ModularForm.E₆ τ₀ ≠ 0 := by
      intro w911673
      apply hΔ
      rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, w370334, w911673]
      ring
    have w990265 : (fun z : ℂ => w949631 (ofComplex z) - w949631 τ₀) =
        (fun z : ℂ => ModularForm.E₄ (ofComplex z)) ^ 3 *
          (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ := by
      funext z
      rw [h0]
      simp only [sub_zero, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, w949631, div_eq_mul_inv]
    have h4 : analyticOrderAt (fun z : ℂ => ModularForm.E₄ (ofComplex z)) (τ₀ : ℂ) = 1 := by
      have := w835119 (w399080 τ₀) (w993231 w370334)
        (by simp [w952345, Real.pi_ne_zero, Complex.I_ne_zero])
      simpa [ofComplex_apply, w370334] using this
    rw [w990265, analyticOrderAt_mul ((w399080 τ₀).pow 3) w983910,
      analyticOrderAt_pow (w399080 τ₀), h4, hinv]
    norm_num
  · have w370334 : ModularForm.E₄ τ₀ ≠ 0 := fun h => h0 (by simp [w949631, h])
    have w952345 : ModularForm.E₆ τ₀ = 0 := by
      have h := w535463 τ₀
      rw [h1, sub_self, eq_comm, div_eq_zero_iff] at h
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (h.resolve_right hΔ)
    have w990265 : (fun z : ℂ => w949631 (ofComplex z) - w949631 τ₀) =
        (fun z : ℂ => ModularForm.E₆ (ofComplex z)) ^ 2 *
          (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ := by
      funext z
      rw [h1, w535463]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, div_eq_mul_inv]
    have w911673 : analyticOrderAt (fun z : ℂ => ModularForm.E₆ (ofComplex z)) (τ₀ : ℂ) = 1 := by
      have := w835119 (w393102 τ₀) (w400905 w952345)
        (by simp [w370334, Real.pi_ne_zero, Complex.I_ne_zero])
      simpa [ofComplex_apply, w952345] using this
    rw [w990265, analyticOrderAt_mul ((w393102 τ₀).pow 2) w983910,
      analyticOrderAt_pow (w393102 τ₀), w911673, hinv]
    norm_num
  · have w370334 : ModularForm.E₄ τ₀ ≠ 0 := fun h => h0 (by simp [w949631, h])
    have w952345 : ModularForm.E₆ τ₀ ≠ 0 := by
      intro h
      apply h1
      have h' := w535463 τ₀
      rw [h] at h'
      simpa [sub_eq_zero] using h'
    have hj : AnalyticAt ℂ (fun z : ℂ => w949631 (ofComplex z)) τ₀ :=
      ((w399080 τ₀).pow 3).div (w975047 τ₀)
        (ModularForm.discriminant_ne_zero _)
    have := w835119 hj (w103145 τ₀)
      (by simp [w370334, w952345, hΔ, Real.pi_ne_zero, Complex.I_ne_zero])
    simpa [ofComplex_apply] using this

end w387988
