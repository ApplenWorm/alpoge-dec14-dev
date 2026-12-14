module

public import Mathlib

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology

theorem w075688 (z : ℂ) (t : ℝ) : ‖Complex.exp (-z * t)‖ = rexp (-(z.re * t)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

theorem w379520 {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => t * rexp (-(σ * t))) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := σ) (by norm_num)
    one_pos hσ
  simpa [rpow_one] using h

theorem w277536 {a : ℝ} {z : ℂ} (ha : 0 ≤ a) (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => ((max (t - a) 0 : ℝ) : ℂ) * Complex.exp (-z * t)) (Set.Ioi 0) := by
  refine Integrable.mono' (w379520 hz) ?_ ?_
  · exact (Continuous.mul (Complex.continuous_ofReal.comp
      ((continuous_id.sub continuous_const).max continuous_const))
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [norm_mul, w075688, Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
    exact mul_le_mul_of_nonneg_right (max_le (by linarith) ht'.le) (exp_pos _).le

theorem w839811 {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun t : ℝ => Complex.exp (-z * t)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => Complex.exp (-z * t) * t) atTop (𝓝 0) := by
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [w075688]
    exact tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hz)
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 z.re hz
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [norm_mul, w075688, Complex.norm_real, Real.norm_of_nonneg ht, rpow_one,
      neg_mul, mul_comm]

theorem w440973 {a : ℝ} {z : ℂ} (ha : 0 ≤ a) (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0 : ℝ), ((max (t - a) 0 : ℝ) : ℂ) * Complex.exp (-z * t) =
      Complex.exp (-z * a) / z ^ 2 := by
  have w333658 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Set.Ioi_subset_Ioi ha)
    fun t ht => by
      have h1 : t ≤ a := not_lt.mp ht.2
      rw [max_eq_right (by linarith), Complex.ofReal_zero, zero_mul]]
  rw [setIntegral_congr_fun measurableSet_Ioi
    (g := fun t : ℝ => ((t : ℂ) - a) * Complex.exp (-z * t)) fun t ht => by
      have h1 : a < t := ht
      simp only
      rw [max_eq_left (by linarith)]
      push_cast
      ring]
  set F : ℝ → ℂ := fun t => -Complex.exp (-z * t) * (((t : ℂ) - a) / z + 1 / z ^ 2) with hF
  have hderiv : ∀ t : ℝ, HasDerivAt F (((t : ℂ) - a) * Complex.exp (-z * t)) t := by
    intro t
    have he : HasDerivAt (fun w : ℂ => Complex.exp (-z * w)) (Complex.exp (-z * t) * (-z))
        (t : ℂ) := by
      have h := ((hasDerivAt_id (t : ℂ)).const_mul (-z)).cexp
      simpa using h
    have hl : HasDerivAt (fun w : ℂ => (w - a) / z + 1 / z ^ 2) (1 / z) (t : ℂ) := by
      have h := (((hasDerivAt_id (t : ℂ)).sub_const (a : ℂ)).div_const z).add_const (1 / z ^ 2)
      simpa using h
    have h := (he.neg.mul hl).comp_ofReal
    convert h using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hint : IntegrableOn (fun t : ℝ => ((t : ℂ) - a) * Complex.exp (-z * t)) (Set.Ioi a) := by
    refine ((w277536 ha hz).mono_set (Set.Ioi_subset_Ioi ha)).congr_fun
      (fun t ht => ?_) measurableSet_Ioi
    have h1 : a < t := ht
    simp only
    rw [max_eq_left (by linarith)]
    push_cast
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    obtain ⟨h1, h2⟩ := w839811 hz
    have h3 := (h2.div_const z).neg.add (h1.mul_const ((a : ℂ) / z - 1 / z ^ 2))
    rw [zero_div, neg_zero, zero_mul, add_zero] at h3
    refine h3.congr fun t => ?_
    simp only [hF]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hderiv a).continuousAt.continuousWithinAt
    (fun t _ => hderiv t) hint hlim]
  simp only [hF, sub_self, zero_div, zero_add]
  ring

theorem w795035 {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    ∫ t in Set.Ioi (0 : ℝ), max (t - a) 0 * rexp (-(σ * t)) = rexp (-(σ * a)) / σ ^ 2 := by
  have h := w440973 (z := (σ : ℂ)) ha (by simpa using hσ)
  have h' : ∫ t in Set.Ioi (0 : ℝ), ((max (t - a) 0 * rexp (-(σ * t)) : ℝ) : ℂ) =
      ((rexp (-(σ * a)) / σ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simpa [neg_mul] using h
  have h3 := integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (f := fun t : ℝ => max (t - a) 0 * rexp (-(σ * t)))
  exact Complex.ofReal_injective (h3.symm.trans h')

theorem w356768 {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ => log n * (n : ℝ) ^ (-σ) := by
  have hε : 0 < (σ - 1) / 2 := by linarith
  have hs : Summable fun n : ℕ => (n : ℝ) ^ ((σ - 1) / 2 - σ) / ((σ - 1) / 2) :=
    (Real.summable_nat_rpow.mpr (by linarith)).div_const _
  refine hs.of_nonneg_of_le
    (fun n => mul_nonneg (log_natCast_nonneg n) (rpow_nonneg (Nat.cast_nonneg n) _)) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, log_zero, zero_mul]
    exact div_nonneg (rpow_nonneg le_rfl _) hε.le
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc log n * (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ ((σ - 1) / 2) / ((σ - 1) / 2) * (n : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right (log_le_rpow_div (Nat.cast_nonneg n) hε)
            (rpow_nonneg hn'.le _)
      _ = (n : ℝ) ^ ((σ - 1) / 2 - σ) / ((σ - 1) / 2) := by
          rw [sub_eq_add_neg ((σ - 1) / 2) σ, rpow_add hn']
          ring

theorem w543496 (f : ℕ → ℂ) :
    ∑' p : Nat.Primes, f p = ∑' n : ℕ, if n.Prime then f n else 0 := by
  rw [show (∑' n : ℕ, if n.Prime then f n else 0) = ∑' n : ℕ, {p : ℕ | p.Prime}.indicator f n from
    tsum_congr fun n => by simp [Set.indicator_apply]]
  exact tsum_subtype {p : ℕ | p.Prime} f

end w883580
