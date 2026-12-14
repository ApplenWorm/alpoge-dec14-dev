import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal

namespace w439130.w772194.w438592.w972669.w039905

open w439130.w772194

variable {n : ℕ}

private def w318977 (n : ℕ) (ζ : ℂ) : v506607 n →ₗ[ℝ] v506607 n :=
  ((ζ • LinearMap.id : v506607 n →ₗ[ℂ] v506607 n)).restrictScalars ℝ

private lemma w256267 (ζ : ℂ) (x : v506607 n) : w318977 n ζ x = ζ • x := rfl

private lemma w978051 (ζ : ℂ) : LinearMap.det (w318977 n ζ) = Complex.normSq ζ ^ n := by
  rw [w318977, LinearMap.det_restrictScalars, LinearMap.det_smul, LinearMap.det_id, mul_one, map_pow,
    Algebra.norm_complex_eq]
  simp

private lemma w979085 {F : v506607 n → ℝ≥0∞} (hF : Measurable F) {ζ : ℂ}
    (h1 : 1 / 2 < ‖ζ‖) (h2 : ‖ζ‖ < 1) :
    ∫⁻ y in ball (0 : v506607 n) 1, F y ≤ ∫⁻ x in ball (0 : v506607 n) 2, F (ζ • x) := by
  have hζ : ζ ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; norm_num at h1
  have hpos : 0 < Complex.normSq ζ := Complex.normSq_pos.mpr hζ
  have w557112 : LinearMap.det (w318977 n ζ) ≠ 0 := by
    rw [w978051]; positivity
  have w428092 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (v506607 n)) w557112
  have hmeas : Measurable (w318977 n ζ) :=
    (LinearMap.continuous_of_finiteDimensional (w318977 n ζ)).measurable
  have key : ∫⁻ x, (ball (0 : v506607 n) 1).indicator F (w318977 n ζ x) =
      ENNReal.ofReal |(LinearMap.det (w318977 n ζ))⁻¹| * ∫⁻ y in ball (0 : v506607 n) 1, F y := by
    rw [← lintegral_map (hF.indicator measurableSet_ball) hmeas, w428092, lintegral_smul_measure,
      lintegral_indicator measurableSet_ball, smul_eq_mul]
  rw [w978051] at key
  set d : ℝ := Complex.normSq ζ ^ n with hd
  have w579870 : 0 < d := by positivity
  have w110546 : d ≤ 1 := by
    rw [hd]
    apply pow_le_one₀ hpos.le
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg ζ]
  have w513829 : ∫⁻ x, (ball (0 : v506607 n) 1).indicator F (w318977 n ζ x) ≤
      ∫⁻ x in ball (0 : v506607 n) 2, F (ζ • x) := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x => ?_
    by_cases hx : ζ • x ∈ ball (0 : v506607 n) 1
    · have hx2 : x ∈ ball (0 : v506607 n) 2 := by
        rw [mem_ball_zero_iff] at hx ⊢
        rw [norm_smul] at hx
        nlinarith [norm_nonneg x]
      rw [w256267, indicator_of_mem hx, indicator_of_mem hx2]
    · rw [w256267, indicator_of_notMem hx]
      exact bot_le
  have habs : |d⁻¹| = d⁻¹ := abs_of_pos (inv_pos.mpr w579870)
  rw [habs] at key
  calc ∫⁻ y in ball (0 : v506607 n) 1, F y
      = ENNReal.ofReal d * (ENNReal.ofReal d⁻¹ * ∫⁻ y in ball (0 : v506607 n) 1, F y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul w579870.le, mul_inv_cancel₀ w579870.ne', ENNReal.ofReal_one,
          one_mul]
    _ ≤ 1 * ∫⁻ x in ball (0 : v506607 n) 2, F (ζ • x) := by
        rw [← key]
        gcongr
        exact ENNReal.ofReal_le_one.mpr w110546
    _ = _ := one_mul _

theorem w053847 (n : ℕ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (F : v506607 n → ℝ≥0∞) (B : ℝ≥0∞),
    Measurable F → (∀ x ∈ ball (0 : v506607 n) 2, ∫⁻ ζ in ball (0 : ℂ) 1, F (ζ • x) ≤ B) →
      ∫⁻ y in ball (0 : v506607 n) 1, F y ≤ K * B := by
  set A : Set ℂ := ball (0 : ℂ) 1 ∩ (closedBall (0 : ℂ) (1 / 2))ᶜ with hA
  have w755786 : IsOpen A := isOpen_ball.inter isClosed_closedBall.isOpen_compl
  have w106705 : MeasurableSet A := w755786.measurableSet
  have w372289 : A ⊆ ball (0 : ℂ) 1 := inter_subset_left
  have w671926 : volume A ≠ 0 := by
    refine w755786.measure_ne_zero volume ⟨(3 / 4 : ℂ), ?_, ?_⟩
    · rw [mem_ball_zero_iff]; norm_num
    · rw [mem_compl_iff, mem_closedBall_zero_iff]; norm_num
  have w061939 : volume A ≠ ⊤ :=
    ((measure_mono w372289).trans_lt measure_ball_lt_top).ne
  refine ⟨volume (ball (0 : v506607 n) 2) / volume A, (ENNReal.div_lt_top measure_ball_lt_top.ne w671926).ne,
    fun F B hF hB => ?_⟩
  have hmeas : Measurable (Function.uncurry fun (ζ : ℂ) (x : v506607 n) => F (ζ • x)) :=
    hF.comp (continuous_fst.smul continuous_snd).measurable
  have h1 : (∫⁻ y in ball (0 : v506607 n) 1, F y) * volume A ≤ volume (ball (0 : v506607 n) 2) * B := by
    calc (∫⁻ y in ball (0 : v506607 n) 1, F y) * volume A
        = ∫⁻ _ in A, ∫⁻ y in ball (0 : v506607 n) 1, F y := (setLIntegral_const A _).symm
      _ ≤ ∫⁻ ζ in A, ∫⁻ x in ball (0 : v506607 n) 2, F (ζ • x) := by
          refine setLIntegral_mono' w106705 fun ζ hζ => w979085 hF ?_ ?_
          · have := hζ.2
            rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at this
            exact this
          · exact mem_ball_zero_iff.mp hζ.1
      _ = ∫⁻ x in ball (0 : v506607 n) 2, ∫⁻ ζ in A, F (ζ • x) :=
          lintegral_lintegral_swap hmeas.aemeasurable
      _ ≤ ∫⁻ _ in ball (0 : v506607 n) 2, B :=
          setLIntegral_mono' measurableSet_ball fun x hx => (lintegral_mono_set w372289).trans (hB x hx)
      _ = volume (ball (0 : v506607 n) 2) * B := by rw [setLIntegral_const, mul_comm]
  rw [← ENNReal.le_div_iff_mul_le (Or.inl w671926) (Or.inl w061939)] at h1
  rwa [ENNReal.mul_div_right_comm] at h1

end w439130.w772194.w438592.w972669.w039905
