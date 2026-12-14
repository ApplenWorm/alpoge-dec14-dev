module
public import P.M22568

public section

namespace w387988

open MeasureTheory Metric

private lemma w699135 (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    ∃ x y z : ℂ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∀ t : ℂ, w526547 W t = 4 * (t - x) * (t - y) * (t - z) := by
  have ha : W.twoTorsionPolynomial.a ≠ 0 := by
    simp [WeierstrassCurve.twoTorsionPolynomial]
  obtain ⟨x, y, z, h3⟩ := (Cubic.splits_iff_roots_eq_three (φ := RingHom.id ℂ) ha).1
    (IsAlgClosed.splits _)
  have hb := Cubic.b_eq_three_roots ha h3
  have hc := Cubic.c_eq_three_roots ha h3
  have hd := Cubic.d_eq_three_roots ha h3
  have hdisc := Cubic.discr_eq_prod_three_roots ha h3
  rw [WeierstrassCurve.twoTorsionPolynomial_discr] at hdisc
  simp only [RingHom.id_apply, WeierstrassCurve.twoTorsionPolynomial] at hb hc hd hdisc
  refine ⟨x, y, z, ?_, ?_, ?_, fun t => ?_⟩
  iterate 3
    · rintro rfl
      exact hΔ (by simpa using hdisc)
  unfold w526547
  linear_combination t ^ 2 * hb + t * hc + hd

private lemma w824713 {x y z : ℂ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (t : ℂ) :
    ‖(t - x) * (t - y) * (t - z)‖⁻¹ ≤
      ‖(x - y) * (x - z)‖⁻¹ * ‖t - x‖⁻¹ + ‖(y - x) * (y - z)‖⁻¹ * ‖t - y‖⁻¹ +
        ‖(z - x) * (z - y)‖⁻¹ * ‖t - z‖⁻¹ := by
  by_cases ht : t = x ∨ t = y ∨ t = z
  · have h0 : ‖(t - x) * (t - y) * (t - z)‖⁻¹ = 0 := by
      rcases ht with rfl | rfl | rfl <;> simp
    rw [h0]
    positivity
  · push Not at ht
    have h1 : t - x ≠ 0 := sub_ne_zero.2 ht.1
    have h2 : t - y ≠ 0 := sub_ne_zero.2 ht.2.1
    have h3 : t - z ≠ 0 := sub_ne_zero.2 ht.2.2
    have h4 : x - y ≠ 0 := sub_ne_zero.2 hxy
    have h5 : x - z ≠ 0 := sub_ne_zero.2 hxz
    have w911673 : y - z ≠ 0 := sub_ne_zero.2 hyz
    have h7 : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
    have w376869 : z - x ≠ 0 := sub_ne_zero.2 hxz.symm
    have w004267 : z - y ≠ 0 := sub_ne_zero.2 hyz.symm
    have key : ((t - x) * (t - y) * (t - z))⁻¹ =
        ((x - y) * (x - z))⁻¹ * (t - x)⁻¹ + ((y - x) * (y - z))⁻¹ * (t - y)⁻¹ +
          ((z - x) * (z - y))⁻¹ * (t - z)⁻¹ := by
      field_simp
      ring
    rw [← norm_inv, key]
    refine (norm_add₃_le).trans (le_of_eq ?_)
    simp only [norm_mul, norm_inv]

private lemma w164670 {x y z t : ℂ} (ht : 1 + 2 * (‖x‖ + ‖y‖ + ‖z‖) < ‖t‖) :
    ‖4 * (t - x) * (t - y) * (t - z)‖⁻¹ ≤ 16 * (1 + ‖t‖) ^ (-(3 : ℝ)) := by
  have hx0 := norm_nonneg x
  have hy0 := norm_nonneg y
  have w333658 := norm_nonneg z
  have hx : (1 + ‖t‖) / 4 ≤ ‖t - x‖ := by
    have := norm_sub_norm_le t x
    linarith
  have hy : (1 + ‖t‖) / 4 ≤ ‖t - y‖ := by
    have := norm_sub_norm_le t y
    linarith
  have hz : (1 + ‖t‖) / 4 ≤ ‖t - z‖ := by
    have := norm_sub_norm_le t z
    linarith
  have hpos : 0 < (1 + ‖t‖) / 4 := by positivity
  have h3 : ((1 + ‖t‖) / 4) ^ 3 ≤ ‖t - x‖ * ‖t - y‖ * ‖t - z‖ := by
    calc ((1 + ‖t‖) / 4) ^ 3 = (1 + ‖t‖) / 4 * ((1 + ‖t‖) / 4) * ((1 + ‖t‖) / 4) := by ring
      _ ≤ ‖t - x‖ * ‖t - y‖ * ‖t - z‖ := by gcongr
  have w399598 : (1 + ‖t‖) ^ (-(3 : ℝ)) = ((1 + ‖t‖) ^ 3)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  have hnorm : ‖4 * (t - x) * (t - y) * (t - z)‖ = 4 * (‖t - x‖ * ‖t - y‖ * ‖t - z‖) := by
    simp only [norm_mul, Complex.norm_ofNat]
    ring
  rw [w399598, hnorm, ← inv_inv (16 : ℝ), ← mul_inv]
  apply inv_anti₀ (by positivity)
  nlinarith

private lemma w493361 (ρ : ℝ) :
    Integrable ((closedBall (0 : ℂ) ρ).indicator fun t : ℂ => ‖t‖⁻¹) := by
  have hloc : LocallyIntegrable (fun t : ℂ => ‖t‖⁻¹) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp) ?_ ?_
    · refine Filter.Eventually.of_forall fun t => ?_
      simp [Real.rpow_neg_one]
    · exact (continuous_norm.measurable.inv).aestronglyMeasurable
  exact (hloc.integrableOn_isCompact (isCompact_closedBall 0 ρ)).integrable_indicator
    measurableSet_closedBall

theorem w005071 : w034334 := by
  intro W hΔ
  obtain ⟨x, y, z, hxy, hxz, hyz, hW⟩ := w699135 W hΔ
  set M := ‖x‖ + ‖y‖ + ‖z‖ with hM
  set h := (closedBall (0 : ℂ) (1 + 3 * M)).indicator fun t : ℂ => ‖t‖⁻¹ with hh
  have hint : Integrable h := w493361 _
  have hnn : ∀ t, 0 ≤ h t := fun t =>
    Set.indicator_nonneg (fun _ _ => inv_nonneg.2 (norm_nonneg _)) t
  have w965006 : Integrable fun t : ℂ => (16 : ℝ) * (1 + ‖t‖) ^ (-(3 : ℝ)) :=
    (integrable_one_add_norm (by simp [Complex.finrank_real_complex]; norm_num)).const_mul 16
  refine Integrable.mono' (g := fun t => (‖(x - y) * (x - z)‖⁻¹ * h (t - x) +
      ‖(y - x) * (y - z)‖⁻¹ * h (t - y) + ‖(z - x) * (z - y)‖⁻¹ * h (t - z)) +
      16 * (1 + ‖t‖) ^ (-(3 : ℝ))) ?_ ?_ ?_
  · exact ((((hint.comp_sub_right x).const_mul _).add ((hint.comp_sub_right y).const_mul _)).add
      ((hint.comp_sub_right z).const_mul _)).add w965006
  · have hc : Continuous fun t : ℂ => w526547 W t := by
      unfold w526547
      fun_prop
    exact (hc.norm.measurable.inv).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    simp only [norm_inv, norm_norm, hW]
    have hx0 := norm_nonneg x
    have hy0 := norm_nonneg y
    have w333658 := norm_nonneg z
    have w575973 : 0 ≤ (16 : ℝ) * (1 + ‖t‖) ^ (-(3 : ℝ)) := by positivity
    by_cases ht : ‖t‖ ≤ 1 + 2 * M
    · have w660186 : ∀ e : ℂ, ‖e‖ ≤ M → h (t - e) = ‖t - e‖⁻¹ := by
        intro e he
        rw [hh, Set.indicator_of_mem]
        rw [mem_closedBall, dist_zero_right]
        have := norm_sub_le t e
        linarith
      rw [w660186 x (by linarith), w660186 y (by linarith), w660186 z (by linarith)]
      have h4 : ‖4 * (t - x) * (t - y) * (t - z)‖⁻¹ ≤ ‖(t - x) * (t - y) * (t - z)‖⁻¹ := by
        rw [mul_assoc, mul_assoc, norm_mul, Complex.norm_ofNat, mul_inv, ← mul_assoc]
        have := inv_nonneg.2 (norm_nonneg ((t - x) * (t - y) * (t - z)))
        nlinarith
      linarith [w824713 hxy hxz hyz t]
    · push Not at ht
      have := w164670 (x := x) (y := y) (z := z) ht
      have := hnn (t - x)
      have := hnn (t - y)
      have := hnn (t - z)
      have : 0 ≤ ‖(x - y) * (x - z)‖⁻¹ * h (t - x) := by positivity
      have : 0 ≤ ‖(y - x) * (y - z)‖⁻¹ * h (t - y) := by positivity
      have : 0 ≤ ‖(z - x) * (z - y)‖⁻¹ * h (t - z) := by positivity
      linarith

end w387988
