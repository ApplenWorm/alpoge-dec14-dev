module

public import P.M74935
public import P.M82155

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace w243448

theorem w317876 {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ w579006 m)
    (τ : ℍ) : ∃ c e : ℤ, (c, e) ≠ 0 ∧
      w884590 (w476284 x τ) * ‖(c : ℂ) * (x.1 * τ + x.2.1) + e * x.2.2‖ ^ 2 = m * τ.im := by
  obtain ⟨γ, hγ⟩ := w431351 (w476284 x τ)
  obtain ⟨w437290, hm, -⟩ := w231995.mp hx
  have w579870 : x.2.2 ≠ 0 := by
    rintro h
    exact hm (by rw [← w437290, h, mul_zero])
  have hd : (x.2.2 : ℂ) ≠ 0 := by exact_mod_cast w579870
  have hτ' := w038588 hx τ
  set w : ℂ := ((γ 1 0 : ℤ) : ℂ) * (x.1 * τ + x.2.1) + ((γ 1 1 : ℤ) : ℂ) * x.2.2 with hw
  have hden : denom γ (w476284 x τ) = w / x.2.2 := by
    rw [ModularGroup.denom_apply, hτ', hw]
    field_simp
  have w588651 : (w476284 x τ).im = x.1 * τ.im / x.2.2 := by
    rw [← UpperHalfPlane.coe_im, hτ']
    simp [Complex.div_natCast_im]
  refine ⟨γ 1 0, γ 1 1, ?_, ?_⟩
  · intro h
    have w557112 := γ.det_coe
    rw [Matrix.det_fin_two] at w557112
    simp only [Prod.mk_eq_zero] at h
    rw [h.1, h.2] at w557112
    simp at w557112
  · have hw0 : w ≠ 0 := by
      intro h0
      apply UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) (w476284 x τ)
      rw [show denom (γ : GL (Fin 2) ℝ) (w476284 x τ) = denom γ (w476284 x τ) from rfl,
        hden, h0, zero_div]
    rw [← hγ, ModularGroup.im_smul_eq_div_normSq, hden, w588651, Complex.normSq_div,
      Complex.normSq_natCast, ← Complex.sq_norm, ← w437290]
    have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    have hd' : (x.2.2 : ℝ) ≠ 0 := by exact_mod_cast w579870
    push_cast
    field_simp
    rfl

end w243448
