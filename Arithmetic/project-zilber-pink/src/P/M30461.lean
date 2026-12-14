module

public import P.M63315

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology

variable {G : ℝ → ℝ} {L : NNReal} {F : ℂ → ℂ}

theorem w250859 (hG : LipschitzOnWith L G (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    |G t| ≤ |G 0| + L * t := by
  have h := hG.dist_le_mul t ht 0 (Set.mem_Ici.2 le_rfl)
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht] at h
  have := abs_sub_abs_le_abs_sub (G t) (G 0)
  linarith

theorem w653571 (hG : LipschitzOnWith L G (Set.Ici 0)) {s : ℂ}
    (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (G t : ℂ) * Complex.exp (-s * t)) (Set.Ioi 0) := by
  have hb : IntegrableOn (fun t : ℝ => (|G 0| + L * t) * Real.exp (-s.re * t)) (Set.Ioi 0) := by
    have h1 := exp_neg_integrableOn_Ioi 0 hs
    have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num) one_pos hs
    simp only [Real.rpow_one] at h2
    have h3 : IntegrableOn (fun t : ℝ => |G 0| * Real.exp (-s.re * t) +
        (L : ℝ) * (t * Real.exp (-s.re * t))) (Set.Ioi 0) :=
      (h1.const_mul |G 0|).add (h2.const_mul (L : ℝ))
    exact h3.congr_fun (fun t _ => by ring) measurableSet_Ioi
  refine hb.mono' ?_ ?_
  · have hc : ContinuousOn (fun t : ℝ => (G t : ℂ) * Complex.exp (-s * t)) (Set.Ioi 0) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (hG.continuousOn.mono Set.Ioi_subset_Ici_self)).mul (by fun_prop)
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have w795422 : (-s * (t : ℂ)).re = -s.re * t := by simp
    rw [w795422]
    exact mul_le_mul_of_nonneg_right (w250859 hG (le_of_lt ht)) (Real.exp_pos _).le

noncomputable def w505451 (G : ℝ → ℝ) (σ : ℝ) (t : ℝ) : ℂ :=
  Set.indicator (Set.Ioi 0) (fun t : ℝ => (G t : ℂ) * Complex.exp (-(σ : ℂ) * t)) t

theorem w993710 (hG : LipschitzOnWith L G (Set.Ici 0)) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (w505451 G σ) := by
  unfold w505451
  rw [integrable_indicator_iff measurableSet_Ioi]
  exact w653571 hG (s := (σ : ℂ)) (by simpa using hσ)

theorem w738728 (hG : LipschitzOnWith L G (Set.Ici 0))
    (w915532 : ∀ s : ℂ, 0 < s.re →
      F s = ∫ t in Set.Ioi (0 : ℝ), (G t : ℂ) * Complex.exp (-s * t))
    {σ : ℝ} (hσ : 0 < σ) (T : ℝ) :
    ∫ u : ℝ, w505451 G σ (T - u) * w314113 u =
      ∫ ξ : ℝ, w759485 ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
        F (σ + 2 * π * ξ * Complex.I) := by
  have hg := w993710 hG hσ
  simp_rw [w722710, ← integral_const_mul]
  rw [integral_integral_swap]
  · congr 1
    funext ξ
    have h1 : (fun u : ℝ => w505451 G σ (T - u) *
        (Complex.exp (2 * π * (u * ξ) * Complex.I) * w759485 ξ)) =
        fun u => (fun t : ℝ => w505451 G σ t *
          (Complex.exp (2 * π * ((T - t) * ξ) * Complex.I) * w759485 ξ)) (T - u) := by
      funext u
      simp
    rw [h1]
    refine (integral_sub_left_eq_self (fun t : ℝ => w505451 G σ t *
      (Complex.exp (2 * π * ((T - t) * ξ) * Complex.I) * w759485 ξ)) volume T).trans ?_
    have h2 : ∀ t : ℝ, w505451 G σ t *
        (Complex.exp (2 * π * ((T - t) * ξ) * Complex.I) * w759485 ξ) =
        Set.indicator (Set.Ioi 0) (fun t : ℝ =>
          (w759485 ξ * Complex.exp (2 * π * (T * ξ) * Complex.I)) *
            ((G t : ℂ) * Complex.exp (-(σ + 2 * π * ξ * Complex.I) * t))) t := by
      intro t
      simp only [w505451, Set.indicator]
      split_ifs
      · have he : Complex.exp (-(σ : ℂ) * t) * Complex.exp (2 * π * ((T - t) * ξ) * Complex.I) =
            Complex.exp (2 * π * (T * ξ) * Complex.I) *
              Complex.exp (-(σ + 2 * π * ξ * Complex.I) * t) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          ring
        linear_combination ((G t : ℂ) * w759485 ξ) * he
      · simp
    simp_rw [h2]
    rw [integral_indicator measurableSet_Ioi, integral_const_mul, ← w915532 _ (by simp [hσ])]
  · have hb : Integrable (fun z : ℝ × ℝ => ‖w505451 G σ (T - z.1)‖ * ‖w759485 z.2‖)
        (volume.prod volume) :=
      (hg.comp_sub_left T).norm.mul_prod w351008.integrable.norm
    refine hb.mono' ?_ ?_
    · have hc : Continuous (fun z : ℝ × ℝ =>
          Complex.exp (2 * π * ((z.1 : ℂ) * z.2) * Complex.I) * w759485 z.2) :=
        (Complex.continuous_exp.comp ((continuous_const.mul
          ((Complex.continuous_ofReal.comp continuous_fst).mul
            (Complex.continuous_ofReal.comp continuous_snd))).mul continuous_const)).mul
          (w458361.comp continuous_snd)
      exact (hg.comp_sub_left T).aestronglyMeasurable.comp_fst.mul hc.aestronglyMeasurable
    · filter_upwards with z
      simp only [Function.uncurry, norm_mul, Complex.norm_exp]
      simp

end w883580
