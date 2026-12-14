import P.M40020

noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal Real

namespace w439130.w705092.Order

private lemma w561457 {S : Finset ℂ} {m : ℂ → ℝ}
    (h : ContinuousOn m (↑S)ᶜ) : Measurable m :=
  measurable_of_restrict_of_restrict_compl S.finite_toSet.measurableSet
    (measurable_of_countable _) h.domRestrict.measurable

private lemma w481795 (s ρ c : ℝ) (hc : 0 < c) :
    s * ρ ≤ c * ρ ^ 2 * s ^ 2 + 1 / (4 * c) := by
  have h0 : 0 ≤ (2 * c * ρ * s - 1) ^ 2 / (4 * c) := by positivity
  have e : (2 * c * ρ * s - 1) ^ 2 / (4 * c) = c * ρ ^ 2 * s ^ 2 + 1 / (4 * c) - s * ρ := by
    field_simp
    ring
  linarith

private lemma w578875 {J : Set ℝ} (w812727 : MeasurableSet J) (w632629 : J ⊆ Ioi 0)
    (w513829 : ¬ IntegrableOn (fun x : ℝ => x⁻¹) J) : ∫⁻ ρ in J, ENNReal.ofReal ρ⁻¹ = ∞ := by
  by_contra h
  apply w513829
  refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (ae_restrict_of_forall_mem w812727 fun x hx => (inv_pos.2 (w632629 hx)).le)]
  exact lt_top_iff_ne_top.2 h

private lemma w582431 {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ ρ in Ioo 0 δ, ENNReal.ofReal ρ⁻¹ = ∞ := by
  refine w578875 measurableSet_Ioo Ioo_subset_Ioi_self fun hi => ?_
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).2 hi
  rw [intervalIntegrable_inv_iff] at h
  rcases h with h | h
  · exact hδ.ne h
  · exact h left_mem_uIcc

private lemma w376725 {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ ρ in Ioi R, ENNReal.ofReal ρ⁻¹ = ∞ :=
  w578875 measurableSet_Ioi (Ioi_subset_Ioi hR) not_integrableOn_Ioi_inv

private lemma w829473 (m : ℂ → ℝ) (hm : Measurable m)
    (hfin : ∫⁻ t, ENNReal.ofReal (m t) ≠ ∞) (b : ℂ) {J : Set ℝ} (w812727 : MeasurableSet J)
    (w632629 : J ⊆ Ioi 0) (w513829 : ∫⁻ ρ in J, ENNReal.ofReal ρ⁻¹ = ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ ∈ J, ∫ θ in (-π)..π, √(m (circleMap b ρ θ)) * ρ ≤ ε := by
  by_contra! h
  set c : ℝ := π / ε with hc
  have hc0 : 0 < c := div_pos Real.pi_pos hε
  set I : ℝ → ℝ≥0∞ := fun ρ => ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (m (circleMap b ρ θ)) with hI
  have step : ∀ ρ ∈ J, ENNReal.ofReal (ε / (2 * c)) * ENNReal.ofReal ρ⁻¹ ≤
      ENNReal.ofReal ρ * I ρ := by
    intro ρ hρ
    have w401770 : 0 < ρ := w632629 hρ
    have h1 : ENNReal.ofReal (∫ θ in (-π)..π, √(m (circleMap b ρ θ)) * ρ) ≤
        ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (√(m (circleMap b ρ θ)) * ρ) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
      by_cases hi : IntegrableOn (fun θ => √(m (circleMap b ρ θ)) * ρ) (Ioo (-π) π)
      · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun θ => by positivity)]
      · rw [integral_undef hi]
        simp
    have h2 : ∀ θ, ENNReal.ofReal (√(m (circleMap b ρ θ)) * ρ) ≤
        ENNReal.ofReal (c * ρ ^ 2) * ENNReal.ofReal (m (circleMap b ρ θ)) +
          ENNReal.ofReal (1 / (4 * c)) := by
      intro θ
      rcases le_or_gt (m (circleMap b ρ θ)) 0 with hy | hy
      · rw [Real.sqrt_eq_zero'.2 hy]
        simp
      · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have := w481795 (√(m (circleMap b ρ θ))) ρ c hc0
        rwa [Real.sq_sqrt hy.le] at this
    have h3 : ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (√(m (circleMap b ρ θ)) * ρ) ≤
        ENNReal.ofReal (c * ρ ^ 2) * I ρ + ENNReal.ofReal (ε / 2) := by
      calc _ ≤ ∫⁻ θ in Ioo (-π) π, (ENNReal.ofReal (c * ρ ^ 2) *
              ENNReal.ofReal (m (circleMap b ρ θ)) + ENNReal.ofReal (1 / (4 * c))) :=
            lintegral_mono h2
        _ = _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [hc]
          field_simp
          ring
    have h4 : ENNReal.ofReal ε ≤ ENNReal.ofReal (c * ρ ^ 2) * I ρ + ENNReal.ofReal (ε / 2) :=
      (ENNReal.ofReal_le_ofReal (h ρ hρ).le).trans (h1.trans h3)
    have hsplit : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf
    rw [hsplit] at h4
    have h5 : ENNReal.ofReal (ε / 2) ≤ ENNReal.ofReal (c * ρ ^ 2) * I ρ :=
      ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h4
    calc ENNReal.ofReal (ε / (2 * c)) * ENNReal.ofReal ρ⁻¹
        = ENNReal.ofReal ((c * ρ)⁻¹) * ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
      _ ≤ ENNReal.ofReal ((c * ρ)⁻¹) * (ENNReal.ofReal (c * ρ ^ 2) * I ρ) := by gcongr
      _ = ENNReal.ofReal ρ * I ρ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp
  have hG : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 * ENNReal.ofReal (m (circleMap b p.1 p.2)) := by
    have : Continuous fun p : ℝ × ℝ => circleMap b p.1 p.2 := by
      unfold circleMap
      fun_prop
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (ENNReal.measurable_ofReal.comp (hm.comp this.measurable))
  have w690911 : ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * I ρ = ∫⁻ t, ENNReal.ofReal (m t) := by
    calc _ = ∫⁻ ρ in Ioi 0, ∫⁻ θ in Ioo (-π) π,
            ENNReal.ofReal ρ * ENNReal.ofReal (m (circleMap b ρ θ)) := by
          congr 1
          funext ρ
          rw [hI, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ∫⁻ p in Ioi 0 ×ˢ Ioo (-π) π,
            ENNReal.ofReal p.1 * ENNReal.ofReal (m (circleMap b p.1 p.2)) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hG.aemeasurable]
      _ = ∫⁻ p in polarCoord.target,
            ENNReal.ofReal p.1 • ENNReal.ofReal (m (b + Complex.polarCoord.symm p)) := by
          rw [polarCoord_target]
          congr 1
          funext p
          simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      _ = ∫⁻ z, ENNReal.ofReal (m (b + z)) :=
          Complex.lintegral_comp_polarCoord_symm fun z => ENNReal.ofReal (m (b + z))
      _ = ∫⁻ t, ENNReal.ofReal (m t) := lintegral_add_left_eq_self (fun t => ENNReal.ofReal (m t)) b
  have htop : (∞ : ℝ≥0∞) ≤ ∫⁻ t, ENNReal.ofReal (m t) :=
    calc (∞ : ℝ≥0∞) = ENNReal.ofReal (ε / (2 * c)) * ∫⁻ ρ in J, ENNReal.ofReal ρ⁻¹ := by
          rw [w513829, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
      _ = ∫⁻ ρ in J, ENNReal.ofReal (ε / (2 * c)) * ENNReal.ofReal ρ⁻¹ :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ ρ in J, ENNReal.ofReal ρ * I ρ := setLIntegral_mono' w812727 step
      _ ≤ ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * I ρ := lintegral_mono_set w632629
      _ = _ := w690911
  exact hfin (top_le_iff.1 htop)

private lemma w976404 (m : ℂ → ℝ) (b : ℂ) {r : ℝ} (hr : 0 < r) :
    w149455 (fun t v => √(m t) * ‖v‖) (some b) r = ∫ θ in (-π)..π, √(m (circleMap b r θ)) * r := by
  have hp : Function.Periodic (fun θ => √(m (circleMap b r θ)) * r) (2 * π) := fun θ => by
    simp only [periodic_circleMap b r θ]
  have w139471 : v549216 (some b) r = circleMap b r := rfl
  have e : w149455 (fun t v => √(m t) * ‖v‖) (some b) r =
      ∫ θ in (0 : ℝ)..0 + 2 * π, √(m (circleMap b r θ)) * r := by
    simp only [w149455, w139471, zero_add, deriv_circleMap, norm_mul, norm_circleMap_zero,
      Complex.norm_I, mul_one, abs_of_pos hr]
  rw [e, hp.intervalIntegral_add_eq 0 (-π)]
  congr 1
  ring

private lemma w039432 (m : ℂ → ℝ) {r : ℝ} (hr : 0 < r) :
    w149455 (fun t v => √(m t) * ‖v‖) none r = ∫ θ in (-π)..π, √(m (circleMap 0 r⁻¹ θ)) * r⁻¹ := by
  have w139471 : v549216 none r = fun θ => circleMap 0 r⁻¹ (-θ) := by
    funext θ
    simp [v549216, circleMap, Complex.exp_neg, mul_comm]
  have hd : ∀ θ, deriv (v549216 none r) θ = (-1 : ℝ) • (circleMap 0 r⁻¹ (-θ) * I) := fun θ => by
    rw [w139471]
    exact ((hasDerivAt_circleMap 0 r⁻¹ (-θ)).scomp θ (hasDerivAt_neg θ)).deriv
  have hp : Function.Periodic (fun θ => √(m (circleMap 0 r⁻¹ θ)) * r⁻¹) (2 * π) := fun θ => by
    simp only [periodic_circleMap 0 r⁻¹ θ]
  have e : w149455 (fun t v => √(m t) * ‖v‖) none r =
      ∫ θ in (0 : ℝ)..2 * π, (fun θ => √(m (circleMap 0 r⁻¹ θ)) * r⁻¹) (-θ) := by
    simp only [w149455]
    simp only [hd]
    simp only [w139471, norm_smul, norm_neg, norm_one, one_mul, norm_mul,
      norm_circleMap_zero, Complex.norm_I, mul_one, abs_inv, abs_of_pos hr]
  rw [e]
  refine (intervalIntegral.integral_comp_neg fun θ => √(m (circleMap 0 r⁻¹ θ)) * r⁻¹).trans ?_
  rw [neg_zero]
  have := hp.intervalIntegral_add_eq (-(2 * π)) (-π)
  rw [show -(2 * π) + 2 * π = 0 by ring, show -π + 2 * π = π by ring] at this
  exact this

theorem w755769 : w069439 := by
  intro S m β ε hcont hnn hint hε
  have hm : Measurable m := w561457 hcont
  have hS0 : volume (S : Set ℂ) = 0 := S.finite_toSet.measure_zero _
  have hfin : ∫⁻ t, ENNReal.ofReal (m t) ≠ ∞ := by
    rw [← lintegral_add_compl _ S.finite_toSet.measurableSet, setLIntegral_measure_zero _ _ hS0,
      zero_add]
    exact hint.lintegral_lt_top.ne
  rw [frequently_iff]
  intro U hU
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
  have w522544 : (0 : ℝ) < δ := hδ
  cases β with
  | some b =>
    obtain ⟨ρ, w298106, hρ⟩ := w829473 m hm hfin b measurableSet_Ioo
      Ioo_subset_Ioi_self (w582431 w522544) hε
    exact ⟨ρ, hsub w298106, by rw [w976404 m b w298106.1]; exact hρ⟩
  | none =>
    obtain ⟨ρ, w298106, hρ⟩ := w829473 m hm hfin 0 measurableSet_Ioi
      (Ioi_subset_Ioi (inv_pos.2 w522544).le) (w376725 (inv_pos.2 w522544).le) hε
    have w401770 : 0 < ρ := lt_trans (inv_pos.2 w522544) w298106
    refine ⟨ρ⁻¹, hsub ⟨inv_pos.2 w401770, ?_⟩, ?_⟩
    · exact (inv_lt_comm₀ w401770 w522544).2 w298106
    · rw [w039432 m (inv_pos.2 w401770), inv_inv]
      exact hρ

end w439130.w705092.Order
