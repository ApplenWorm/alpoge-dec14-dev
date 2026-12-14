module
public import P.M26446

@[expose] public section

namespace w387988.w609742

open Filter Topology

def w067400 (p : PowerSeries ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ᶠ q in 𝓝 (0 : ℂ), Summable (fun n ↦ ‖PowerSeries.coeff n p * q ^ n‖) ∧
    HasSum (fun n ↦ PowerSeries.coeff n p * q ^ n) (f q)

theorem w245178 {p : PowerSeries ℂ} {f : ℂ → ℂ}
    (h : ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n ↦ PowerSeries.coeff n p * q ^ n) (f q)) :
    w067400 p f := by
  have hp : HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n p) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [h] with q hq
    simpa [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm] using hq
  obtain ⟨r, hr⟩ := hp
  filter_upwards [h, Metric.eball_mem_nhds (0 : ℂ) hr.r_pos] with q hq hq'
  refine ⟨?_, hq⟩
  have := FormalMultilinearSeries.summable_norm_apply _ (Metric.eball_subset_eball hr.r_le hq')
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using this

theorem w067400.v329916 {p : PowerSeries ℂ} {f : ℂ → ℂ} (h : w067400 p f) :
    ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n ↦ PowerSeries.coeff n p * q ^ n) (f q) :=
  h.mono fun _ hq ↦ hq.2

theorem w067400.congr {p : PowerSeries ℂ} {f g : ℂ → ℂ} (h : w067400 p f)
    (hfg : f =ᶠ[𝓝 0] g) : w067400 p g := by
  filter_upwards [h, hfg] with q hq hq'
  exact ⟨hq.1, hq' ▸ hq.2⟩

theorem w067400.v959405 {f : ℂ → ℂ} (h : w067400 0 f) :
    ∀ᶠ q in 𝓝 (0 : ℂ), f q = 0 := by
  filter_upwards [h] with q hq
  have h0 : HasSum (fun n ↦ PowerSeries.coeff n (0 : PowerSeries ℂ) * q ^ n) 0 := by
    simp
  exact hq.2.unique h0

theorem w835400 (B : Polynomial ℂ) :
    w067400 (B : PowerSeries ℂ) (fun q ↦ B.eval q) := by
  refine Eventually.of_forall fun q ↦ ?_
  have hz : ∀ n ∉ B.support, PowerSeries.coeff n (B : PowerSeries ℂ) * q ^ n = 0 := by
    intro n hn
    simp [Polynomial.coeff_coe, Polynomial.notMem_support_iff.mp hn]
  refine ⟨summable_of_ne_finset_zero (s := B.support) fun n hn ↦ by rw [hz n hn, norm_zero], ?_⟩
  have hsum : HasSum (fun n ↦ PowerSeries.coeff n (B : PowerSeries ℂ) * q ^ n) _ :=
    hasSum_sum_of_ne_finset_zero hz
  convert hsum using 1
  simp [Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.coeff_coe]

theorem w067400.add {p p' : PowerSeries ℂ} {f g : ℂ → ℂ} (hf : w067400 p f)
    (hg : w067400 p' g) : w067400 (p + p') (fun q ↦ f q + g q) := by
  filter_upwards [hf, hg] with q hq hq'
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hq.1.add hq'.1), ?_⟩
  · simpa [add_mul] using norm_add_le (PowerSeries.coeff n p * q ^ n)
      (PowerSeries.coeff n p' * q ^ n)
  · simpa [add_mul] using hq.2.add hq'.2

theorem w067400.v298397 {p : PowerSeries ℂ} {f : ℂ → ℂ} (hf : w067400 p f) (c : ℤ) :
    w067400 (c • p) (fun q ↦ c * f q) := by
  filter_upwards [hf] with q hq
  refine ⟨?_, ?_⟩
  · simpa [zsmul_eq_mul, mul_assoc] using hq.1.mul_left ‖(c : ℂ)‖
  · simpa [zsmul_eq_mul, mul_assoc] using hq.2.mul_left (c : ℂ)

theorem w067400.mul {p p' : PowerSeries ℂ} {f g : ℂ → ℂ} (hf : w067400 p f)
    (hg : w067400 p' g) : w067400 (p * p') (fun q ↦ f q * g q) := by
  filter_upwards [hf, hg] with q hq hq'
  have w220495 : ∀ n, PowerSeries.coeff n (p * p') * q ^ n =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        (PowerSeries.coeff kl.1 p * q ^ kl.1) * (PowerSeries.coeff kl.2 p' * q ^ kl.2) := by
    intro n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl w794563 ↦ ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp w794563, pow_add]
    ring
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hq.1 hq'.1
  simp_rw [w220495]
  refine ⟨hs, ?_⟩
  rw [← hq.2.tsum_eq, ← hq'.2.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hq.1 hq'.1]
  exact hs.of_norm.hasSum

theorem w658728 : w067400 1 (fun _ ↦ 1) := by
  simpa using w835400 1

theorem w067400.pow {p : PowerSeries ℂ} {f : ℂ → ℂ} (hf : w067400 p f) (k : ℕ) :
    w067400 (p ^ k) (fun q ↦ f q ^ k) := by
  induction k with
  | zero => simpa using w658728
  | succ k ih => simpa [pow_succ] using ih.mul hf

theorem w067400.v078602 {ι : Type*} (s : Finset ι) (p : ι → PowerSeries ℂ) (f : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, w067400 (p i) (f i)) :
    w067400 (∑ i ∈ s, p i) (fun q ↦ ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w835400 0)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem w815955 (ρ : ℝ) (a : ℕ → ℂ) (f : ℂ → ℂ)
    (h : ∀ q : ℂ, ‖q‖ < ρ → HasSum (fun n ↦ a n * q ^ n) (f q)) :
    AnalyticOnNhd ℂ f (Metric.ball 0 ρ) := by
  intro q₀ hq₀
  have hρ : 0 < ρ := lt_of_le_of_lt (norm_nonneg q₀) (mem_ball_zero_iff.mp hq₀)
  set p := FormalMultilinearSeries.ofScalars ℂ a
  have w062432 : ENNReal.ofReal ρ ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun t ht ↦ ?_
    have ht' : (t : ℝ) < ρ := by
      have := (ENNReal.coe_lt_ofReal).mp ht  
      exact_mod_cast this
    have hs := h (t : ℂ) (by simpa using ht')
    refine p.le_radius_of_tendsto (l := 0) ?_
    have := hs.summable.tendsto_atTop_zero.norm
    simpa [p, FormalMultilinearSeries.ofScalars_norm] using this
  have hball : HasFPowerSeriesOnBall f p 0 (ENNReal.ofReal ρ) :=
    { r_le := w062432
      r_pos := ENNReal.ofReal_pos.mpr hρ
      hasSum := fun {y} hy ↦ by
        have hy' : ‖y‖ < ρ := by
          simpa [Metric.eball_ofReal, mem_ball_zero_iff] using hy
        simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
          using h y hy' }
  have := hball.analyticAt_of_mem (y := q₀) (by
    simpa [Metric.eball_ofReal, mem_ball_zero_iff] using hq₀)
  simpa using this

end w387988.w609742
