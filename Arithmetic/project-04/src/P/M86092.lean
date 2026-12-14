import P.M50856

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace w439130.w705092.v746865

private lemma w689147 (a : ℕ) {ε : ℝ} (hε : 0 < ε) (c : ℂ) (R : ℝ) :
    IntegrableOn (fun z : ℂ => ((‖z‖ ^ a) ^ 2) ^ ε / (if 0 < a then ‖z‖ ^ 2 else 1)) (ball c R) := by
  have hmeas : AEStronglyMeasurable
      (fun z : ℂ => ((‖z‖ ^ a) ^ 2) ^ ε / (if 0 < a then ‖z‖ ^ 2 else 1)) volume := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.div
    · exact ((continuous_norm.pow a).pow 2).measurable.pow_const ε
    · split_ifs
      · exact (continuous_norm.pow 2).measurable
      · exact measurable_const
  have hsub : ball c R ⊆ ball (0 : ℂ) (‖c‖ + R) := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    calc ‖z - 0‖ = ‖(z - c) + c‖ := by simp
      _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
      _ < ‖c‖ + R := by linarith
  refine IntegrableOn.mono_set ?_ hsub
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    simp only [pow_zero, one_pow, Real.one_rpow, lt_irrefl, ite_false, div_one]
    exact integrableOn_const (measure_ball_lt_top).ne
  · have hd : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
    have hα : (2 - 2 * a * ε : ℝ) < Module.finrank ℝ ℂ := by
      rw [hd]
      have : (0 : ℝ) < a := Nat.cast_pos.mpr ha
      push_cast
      nlinarith
    refine integrableOn_ball_of_norm_le_rpow (by rw [hd]; norm_num) hα (C := 1) ?_ hmeas
    refine Filter.Eventually.of_forall fun z => ?_
    simp only [ha, ite_true, one_mul]
    rcases eq_or_ne z 0 with rfl | hz
    · simp only [norm_zero, ne_eq, ha.ne', not_false_eq_true, zero_pow, OfNat.ofNat_ne_zero,
        div_zero, norm_zero]
      exact Real.rpow_nonneg le_rfl _
    · have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hnn : 0 ≤ ((‖z‖ ^ a) ^ 2) ^ ε / ‖z‖ ^ 2 := by positivity
      rw [Real.norm_of_nonneg hnn, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hz'.le,
        ← Real.rpow_two, ← Real.rpow_sub hz']
      apply le_of_eq
      congr 1
      push_cast
      ring

private lemma w505326 {n : ℕ} (a : Fin n → ℕ) (ε : ℝ) (ζ : w772194.v506607 n) :
    (‖∏ i, ζ i ^ a i‖ ^ 2) ^ ε / ‖v516291 a ζ‖ ^ 2 =
      ∏ i, ((‖ζ i‖ ^ a i) ^ 2) ^ ε / (if 0 < a i then ‖ζ i‖ ^ 2 else 1) := by
  rw [Finset.prod_div_distrib]
  congr 1
  · rw [norm_prod, ← Finset.prod_pow, ← Real.finsetProd_rpow _ _ (fun i _ => by positivity)]
    simp only [norm_pow]
  · rw [v516291, Finset.prod_filter, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp

theorem w970278 : w001859 := by
  intro n a c R ε hε
  have hsub : ball c R ⊆ Set.univ.pi fun i => ball (c i) R := by
    intro ζ hζ i _
    exact lt_of_le_of_lt (dist_le_pi_dist ζ c i) hζ
  have hint : Integrable
      (fun ζ : w772194.v506607 n => ∏ i, ((‖ζ i‖ ^ a i) ^ 2) ^ ε / (if 0 < a i then ‖ζ i‖ ^ 2 else 1))
      (volume.restrict (Set.univ.pi fun i => ball (c i) R)) := by
    rw [volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod fun i => w689147 (a i) hε (c i) R
  calc ∫⁻ ζ in ball c R, ENNReal.ofReal ((‖∏ i, ζ i ^ a i‖ ^ 2) ^ ε / ‖v516291 a ζ‖ ^ 2)
      ≤ ∫⁻ ζ in Set.univ.pi (fun i => ball (c i) R), ENNReal.ofReal
          (∏ i, ((‖ζ i‖ ^ a i) ^ 2) ^ ε / (if 0 < a i then ‖ζ i‖ ^ 2 else 1)) := by
        simp_rw [w505326]
        exact lintegral_mono_set hsub
    _ < ⊤ := hint.lintegral_lt_top

end w439130.w705092.v746865
