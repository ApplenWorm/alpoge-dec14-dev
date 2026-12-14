import P.M61363

noncomputable section

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped Convolution ENNReal

namespace w439130.w772194.w212213

variable {n : ℕ}

private theorem w592568 (x : ℝ≥0∞) : x ^ (2 : ℝ) = x ^ 2 := by
  rw [← ENNReal.rpow_natCast]; norm_num

private theorem w238524 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w h : α → ℝ≥0∞} (hw : AEMeasurable w μ) (hh : AEMeasurable h μ) (h1 : ∫⁻ a, w a ∂μ = 1) :
    (∫⁻ a, w a * h a ∂μ) ^ 2 ≤ ∫⁻ a, w a * h a ^ 2 ∂μ := by
  have w167635 : ∀ a, w a * h a = w a ^ (1 / 2 : ℝ) * (w a * h a ^ 2) ^ (1 / 2 : ℝ) := by
    intro a
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), ← w592568,
      ← ENNReal.rpow_mul]
    norm_num
  have key := ENNReal.lintegral_mul_norm_pow_le hw (hw.mul (hh.pow_const 2)) (p := 1 / 2) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [h1, ENNReal.one_rpow, one_mul] at key
  calc (∫⁻ a, w a * h a ∂μ) ^ 2 = (∫⁻ a, w a ^ (1 / 2 : ℝ) * (w a * h a ^ 2) ^ (1 / 2 : ℝ) ∂μ) ^ 2 := by
        simp_rw [← w167635]
    _ ≤ ((∫⁻ a, w a * h a ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
        simpa only [Pi.mul_apply] using key
    _ = ∫⁻ a, w a * h a ^ 2 ∂μ := by
        rw [← w592568, ← ENNReal.rpow_mul]; norm_num

private theorem w799283 {ρ : v506607 n → ℝ} (w401770 : ∀ t, 0 ≤ ρ t)
    (w550054 : Integrable ρ) (w653026 : ∫ t, ρ t = 1) {f : v506607 n → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ y, ‖(ρ ⋆[lsmul ℝ ℝ, volume] f) y‖ₑ ^ 2 ≤ ∫⁻ y, ‖f y‖ₑ ^ 2 := by
  have hw1 : ∫⁻ t, ENNReal.ofReal (ρ t) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal w550054 (Eventually.of_forall w401770), w653026,
      ENNReal.ofReal_one]
  have w554065 : AEMeasurable (fun t => ENNReal.ofReal (ρ t)) volume := w550054.aemeasurable.ennreal_ofReal
  have w728137 : AEStronglyMeasurable (fun p : v506607 n × v506607 n => (lsmul ℝ ℝ) ((fun _ => (1 : ℝ)) p.2) (f (p.1 - p.2)))
      (volume.prod volume) :=
    aestronglyMeasurable_const.convolution_integrand (lsmul ℝ ℝ) hf
  have hH : AEMeasurable (Function.uncurry fun y t => ENNReal.ofReal (ρ t) * ‖f (y - t)‖ₑ ^ 2)
      (volume.prod volume) := by
    have h1 : AEMeasurable (fun p : v506607 n × v506607 n => ENNReal.ofReal (ρ p.2))
        (volume.prod volume) := w554065.comp_snd
    have h2 : AEMeasurable (fun p : v506607 n × v506607 n => ‖f (p.1 - p.2)‖ₑ ^ 2)
        (volume.prod volume) := by simpa using w728137.enorm.pow_const 2
    exact h1.mul h2
  calc ∫⁻ y, ‖(ρ ⋆[lsmul ℝ ℝ, volume] f) y‖ₑ ^ 2
      ≤ ∫⁻ y, ∫⁻ t, ENNReal.ofReal (ρ t) * ‖f (y - t)‖ₑ ^ 2 := by
        refine lintegral_mono fun y => ?_
        have hb : ‖(ρ ⋆[lsmul ℝ ℝ, volume] f) y‖ₑ ≤ ∫⁻ t, ENNReal.ofReal (ρ t) * ‖f (y - t)‖ₑ := by
          rw [convolution_def]
          refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun t => ?_))
          rw [lsmul_apply, enorm_smul, Real.enorm_eq_ofReal (w401770 t)]
        have hfy : AEMeasurable (fun t => ‖f (y - t)‖ₑ) volume :=
          (hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left_of_right_invariant volume y)).enorm
        exact le_trans (pow_le_pow_left₀ (by positivity) hb 2) (w238524 w554065 hfy hw1)
    _ = ∫⁻ t, ∫⁻ y, ENNReal.ofReal (ρ t) * ‖f (y - t)‖ₑ ^ 2 := lintegral_lintegral_swap hH
    _ = ∫⁻ t, ENNReal.ofReal (ρ t) * ∫⁻ y, ‖f y‖ₑ ^ 2 := by
        refine lintegral_congr fun t => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_sub_right_eq_self (fun y => ‖f y‖ₑ ^ 2) t]
    _ = ∫⁻ y, ‖f y‖ₑ ^ 2 := by rw [lintegral_mul_const'' _ w554065, hw1, one_mul]

private theorem w768386 {g : v506607 n → ℂ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm g 2 volume = (∫⁻ y, ‖g y‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
  simp

private theorem w467491 (φ : ContDiffBump (0 : v506607 n)) {f : v506607 n → ℂ}
    (hf : MemLp f 2) : Continuous (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) :=
  φ.hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ) φ.continuous_normed
    (hf.locallyIntegrable one_le_two)

theorem w333106 (φ : ContDiffBump (0 : v506607 n)) {f : v506607 n → ℂ} (hf : MemLp f 2) :
    eLpNorm (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) 2 volume ≤ eLpNorm f 2 volume := by
  rw [w768386 (w467491 φ hf).aestronglyMeasurable,
    w768386 hf.aestronglyMeasurable]
  exact ENNReal.rpow_le_rpow (w799283 (ρ := φ.normed volume)
    (fun t => φ.nonneg_normed t) φ.integrable_normed φ.integral_normed hf.aestronglyMeasurable)
    (by norm_num)

theorem w375457 (φ : ContDiffBump (0 : v506607 n)) {f : v506607 n → ℂ} (hf : MemLp f 2) :
    MemLp (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) 2 := by
  have hlt : eLpNorm (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) 2 volume < ⊤ :=
    (w333106 φ hf).trans_lt hf.eLpNorm_lt_top
  exact hlt

private theorem w555374 (a b : ℂ) :
    ‖a - b‖ₑ ^ 2 + ‖a + b‖ₑ ^ 2 = 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  have h := parallelogram_law_with_norm ℝ a b
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  nlinarith [h]

theorem w054811 {φ : ℕ → ContDiffBump (0 : v506607 n)} {K : ℝ}
    (hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0)) (h'φ : ∀ k, (φ k).rOut ≤ K * (φ k).rIn)
    {f : v506607 n → ℂ} (hf : MemLp f 2) :
    Tendsto (fun k => eLpNorm ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f - f) 2 volume) atTop
      (𝓝 0) := by
  set a : ℕ → v506607 n → ℂ := fun k => (φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hae : ∀ᵐ y, Tendsto (fun k => a k y) atTop (𝓝 (f y)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ (Eventually.of_forall h'φ)
      (hf.locallyIntegrable one_le_two)
  have w596599 : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  have w994966 : ∀ k, AEStronglyMeasurable (a k) volume := fun k =>
    (w467491 (φ k) hf).aestronglyMeasurable
  set A := ∫⁻ y, ‖f y‖ₑ ^ 2 with w948971
  have hA : A ≠ ⊤ := by
    have h := hf.eLpNorm_lt_top
    rw [w768386 w596599] at h
    have h2 : ∀ x : ℝ≥0∞, x = (x ^ (1 / 2 : ℝ)) ^ 2 := fun x => by
      rw [← w592568, ← ENNReal.rpow_mul]; norm_num
    rw [h2 A]
    exact ENNReal.pow_ne_top h.ne
  have w093010 : ∀ k, ∫⁻ y, ‖a k y‖ₑ ^ 2 ≤ A := fun k =>
    w799283 (ρ := (φ k).normed volume) (fun t => (φ k).nonneg_normed t)
      (φ k).integrable_normed (φ k).integral_normed w596599
  have w484628 : ∀ k, (∫⁻ y, ‖a k y - f y‖ₑ ^ 2) + ∫⁻ y, ‖a k y + f y‖ₑ ^ 2 ≤ 4 * A := by
    intro k
    have hm : AEMeasurable (fun y => ‖a k y - f y‖ₑ ^ 2) volume :=
      ((w994966 k).sub w596599).enorm.pow_const 2
    rw [← lintegral_add_left' hm]
    calc ∫⁻ y, (‖a k y - f y‖ₑ ^ 2 + ‖a k y + f y‖ₑ ^ 2)
        = ∫⁻ y, (2 * ‖a k y‖ₑ ^ 2 + 2 * ‖f y‖ₑ ^ 2) :=
          lintegral_congr fun y => w555374 (a k y) (f y)
      _ = 2 * (∫⁻ y, ‖a k y‖ₑ ^ 2) + 2 * A := by
          rw [lintegral_add_left' (((w994966 k).enorm.pow_const 2).const_mul 2),
            lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ 2 * A + 2 * A := by gcongr; exact w093010 k
      _ = 4 * A := by ring
  have w574495 : 4 * A ≤ liminf (fun k => ∫⁻ y, ‖a k y + f y‖ₑ ^ 2) atTop := by
    calc 4 * A = ∫⁻ y, liminf (fun k => ‖a k y + f y‖ₑ ^ 2) atTop := by
          rw [w948971, ← lintegral_const_mul' _ _ (by norm_num)]
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with y hy
          have ht : Tendsto (fun k => ‖a k y + f y‖ₑ ^ 2) atTop (𝓝 (‖f y + f y‖ₑ ^ 2)) :=
            ((ENNReal.continuous_pow 2).tendsto _).comp
              ((continuous_enorm.tendsto _).comp (hy.add tendsto_const_nhds))
          rw [ht.liminf_eq, ← two_mul, enorm_mul]
          have : ‖(2 : ℂ)‖ₑ = 2 := by rw [← ofReal_norm]; norm_num
          rw [this, mul_pow]; norm_num
      _ ≤ _ := lintegral_liminf_le' fun k => ((w994966 k).add w596599).enorm.pow_const 2
  have hX : Tendsto (fun k => ∫⁻ y, ‖a k y - f y‖ₑ ^ 2) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have h4 : 4 * A ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hA
    rcases eq_or_ne A 0 with w671926 | w671926
    · refine Eventually.of_forall fun k => ?_
      have h := w484628 k
      rw [w671926, mul_zero] at h
      exact (le_self_add.trans h).trans (by positivity)
    have hlt : 4 * A - ε < liminf (fun k => ∫⁻ y, ‖a k y + f y‖ₑ ^ 2) atTop :=
      lt_of_lt_of_le (ENNReal.sub_lt_self h4 (by simp [w671926]) hε.ne') w574495
    filter_upwards [eventually_lt_of_lt_liminf hlt] with k hk
    have hY : ∫⁻ y, ‖a k y + f y‖ₑ ^ 2 ≠ ⊤ := ne_top_of_le_ne_top h4 (le_add_self.trans (w484628 k))
    have h1 : 4 * A ≤ ε + ∫⁻ y, ‖a k y + f y‖ₑ ^ 2 := by
      rw [add_comm]; exact tsub_le_iff_right.mp hk.le
    exact (ENNReal.add_le_add_iff_right hY).mp ((w484628 k).trans h1)
  have heq : ∀ k, eLpNorm (a k - f) 2 volume = (∫⁻ y, ‖a k y - f y‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
    fun k => w768386 ((w994966 k).sub w596599)
  refine (tendsto_congr heq).mpr ?_
  have := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hX
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this

end w439130.w772194.w212213
