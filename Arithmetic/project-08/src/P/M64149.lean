module
public import P.M10924

@[expose] public section

namespace w387988

open PowerSeries Complex Filter Topology
open scoped MatrixGroups

private lemma w976577 {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ))
    (w : UpperHalfPlane) : f (γ • w) = UpperHalfPlane.denom γ w ^ k * f w :=
  SlashInvariantForm.slash_action_eqn'' f (γ := Matrix.SpecialLinearGroup.mapGL ℝ γ)
    (MonoidHom.mem_range.2 ⟨γ, rfl⟩) w

theorem w276555 {a b c d : ℤ} (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    w645424 (w295793 a b c d z) = w645424 z := by
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by simp [Matrix.det_fin_two_of, h]⟩
  let w : UpperHalfPlane := ⟨z, hz⟩
  have hγ : ((γ • w : UpperHalfPlane) : ℂ) = w295793 a b c d z := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [γ, w, w295793]
  have h1 : UpperHalfPlane.ofComplex (w295793 a b c d z) = γ • w := by
    rw [← hγ]
    exact UpperHalfPlane.ofComplex_apply _
  have h2 : UpperHalfPlane.ofComplex z = w := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  have hD : UpperHalfPlane.denom γ w ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  simp only [w645424, h1, h2, w976577]
  set D := UpperHalfPlane.denom γ w
  set x := ModularForm.E₄ w
  set y := ModularForm.E₆ w
  have e1 : (D ^ (4 : ℤ) * x) ^ 3 - (D ^ (6 : ℤ) * y) ^ 2 = D ^ 12 * (x ^ 3 - y ^ 2) := by
    simp only [zpow_ofNat]; ring
  have e2 : 1728 * (D ^ (4 : ℤ) * x) ^ 3 = D ^ 12 * (1728 * x ^ 3) := by
    simp only [zpow_ofNat]; ring
  rw [e1, e2, mul_div_mul_left _ _ (pow_ne_zero _ hD)]

private noncomputable def w261961 (z : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - ModularForm.eta_q n z) ^ 24

private lemma w767478 {z : ℂ} (hz : 0 < z.im) :
    w645424 z * cexp (2 * Real.pi * I * z) =
      ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 / w261961 z := by
  have h2 : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  simp only [w645424, h2]
  set w : UpperHalfPlane := ⟨z, hz⟩
  have hΔ := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq w
  have hq := ModularForm.discriminant_eq_q_prod w
  have w713276 := ModularForm.discriminant_ne_zero w
  have w985840 : Function.Periodic.qParam 1 (w : ℂ) = cexp (2 * Real.pi * I * z) := by
    simp [Function.Periodic.qParam, w]
  rw [w985840] at hq
  have w190203 : cexp (2 * Real.pi * I * z) ≠ 0 := Complex.exp_ne_zero _
  have hP0 : w261961 z ≠ 0 := by
    intro h0
    apply w713276
    rw [hq]
    simp only [w261961, w] at h0 ⊢
    rw [h0, mul_zero]
  have key : ModularForm.E₄ w ^ 3 - ModularForm.E₆ w ^ 2 =
      1728 * (cexp (2 * Real.pi * I * z) * w261961 z) := by
    rw [w261961, ← hq, hΔ]
    ring
  rw [key]
  field_simp

theorem w933191 :
    Tendsto (fun z ↦ w645424 z * cexp (2 * Real.pi * I * z)) (comap im atTop)
      (𝓝 1) := by
  have hP := ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow
  have hE := EisensteinSeries.tendsto_E_atImInfty (k := 4)
  have hF : Tendsto (fun w : UpperHalfPlane ↦
      ModularForm.E₄ w ^ 3 / w261961 w) UpperHalfPlane.atImInfty (𝓝 1) := by
    have h3 := (hE.pow 3).div hP one_ne_zero
    rw [one_pow, div_one] at h3
    exact h3
  have hpos : ∀ᶠ z : ℂ in comap im atTop, 0 < z.im :=
    tendsto_comap.eventually (eventually_gt_atTop 0)
  have w428092 : Tendsto UpperHalfPlane.ofComplex (comap im atTop) UpperHalfPlane.atImInfty := by
    rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
    refine tendsto_comap.congr' ?_
    filter_upwards [hpos] with z hz
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  refine (hF.comp w428092).congr' ?_
  filter_upwards [hpos] with z hz
  rw [Function.comp_apply, w767478 hz,
    UpperHalfPlane.ofComplex_apply_of_im_pos hz]

end w387988
