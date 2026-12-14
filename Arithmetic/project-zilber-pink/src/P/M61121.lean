module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace w357961.w803861

theorem w051478 {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hf : ∀ n, Integrable (f n) μ) (h₀ : ∀ n x, 0 ≤ f n x)
    (lim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hc : ∀ᶠ n in atTop, ∫ x, f n x ∂μ ≤ c) : Integrable g μ ∧ ∫ x, g x ∂μ ≤ c := by
  have hm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).1) (ae_of_all _ lim)
  have hg0 : ∀ x, 0 ≤ g x := fun x => ge_of_tendsto' (lim x) (fun n => h₀ n x)
  have hc0 : 0 ≤ c := let ⟨n, hn⟩ := hc.exists; (integral_nonneg (h₀ n)).trans hn
  have hc' : ∀ᶠ n in atTop, ∫⁻ x, ENNReal.ofReal (f n x) ∂μ ≤ ENNReal.ofReal c :=
    hc.mono fun n hn => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (ae_of_all _ (h₀ n))]
      exact ENNReal.ofReal_le_ofReal hn
  have key : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal c :=
    calc ∫⁻ x, ENNReal.ofReal (g x) ∂μ
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal (f n x)) atTop ∂μ :=
          lintegral_congr fun x => (ENNReal.tendsto_ofReal (lim x)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop :=
          lintegral_liminf_le' fun n => (hf n).1.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal c := liminf_le_of_frequently_le' hc'.frequently
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hg0)).2
    (key.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hm]
  exact ENNReal.toReal_le_of_le_ofReal hc0 key

theorem w219625 {e : ℝ → ℝ} (anti : Antitone e) (h₀ : ∀ x, 0 ≤ e x)
    (int : IntegrableOn e (Ioi 0)) : Tendsto (fun b => b * e b) atTop (𝓝 0) := by
  have hI := intervalIntegral_tendsto_integral_Ioi 0 int tendsto_id
  have hI2 := intervalIntegral_tendsto_integral_Ioi 0 int (tendsto_id.atTop_div_const two_pos)
  have w974735 : Tendsto (fun b => 2 * ((∫ x in (0:ℝ)..b, e x) - ∫ x in (0:ℝ)..b / 2, e x))
      atTop (𝓝 0) := by
    simpa using (hI.sub hI2).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w974735 ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with b hb using mul_nonneg hb (h₀ b)
  · filter_upwards [eventually_ge_atTop 0] with b hb
    rw [intervalIntegral.integral_interval_sub_left anti.intervalIntegrable
      anti.intervalIntegrable]
    have h : ∫ _ in b / 2..b, e b ≤ ∫ x in b / 2..b, e x :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        anti.intervalIntegrable fun x hx => anti hx.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith

theorem w345411 {e : ℝ → ℝ} (anti : Antitone e) (h₀ : ∀ x, 0 ≤ e x)
    (int : IntegrableOn e (Ioi 0)) :
    Tendsto (fun b => (∫ x in (0:ℝ)..b, e x) - b * e b) atTop (𝓝 (∫ x in Ioi 0, e x)) := by
  simpa using (intervalIntegral_tendsto_integral_Ioi 0 int tendsto_id).sub
    (w219625 anti h₀ int)

section w566519
variable {G g : ℝ → ℝ}

private theorem w963491 (hG : ∀ x, HasDerivAt G (g x) x) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ ξ ∈ Icc (x - t) x, G x - G (x - t) = t * g ξ := by
  rcases ht.eq_or_lt with rfl | ht
  · exact ⟨x, ⟨by simp, le_rfl⟩, by simp⟩
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope G g (by linarith : x - t < x)
    (fun y _ => (hG y).continuousAt.continuousWithinAt) (fun y _ => hG y)
  refine ⟨ξ, Ioo_subset_Icc_self hξ, ?_⟩
  rw [h, sub_sub_cancel]
  field_simp

private theorem w729512 (hG : ∀ x, HasDerivAt G (g x) x) (a : ℝ) {δ τ : ℝ} (hδ : 0 < δ)
    (hτ : τ ∈ Icc (0:ℝ) 1) (k : ℕ) :
    ∃ θ ∈ Icc 0 δ, ∃ ξ ∈ Icc a (a + δ), ∃ ζ ∈ Icc (a + k * δ) (a + k * δ + δ),
      ∑ j ∈ Finset.range k, (g (a + θ + (j + 1) * δ) - g (a + θ + (j + 1) * δ - τ * δ)) =
        τ * (g ζ - g ξ) := by
  have h1 : τ * δ ≤ δ := mul_le_of_le_one_left hδ.le hτ.2
  have h0 : 0 ≤ τ * δ := mul_nonneg hτ.1 hδ.le
  let φ : ℕ → ℝ := fun j => G (a + (j + 1) * δ) - G (a + (j + 1) * δ - τ * δ)
  let H : ℝ → ℝ := fun θ =>
    ∑ j ∈ Finset.range k, (G (θ + (a + (j + 1) * δ)) - G (θ + (a + (j + 1) * δ - τ * δ)))
  have w197245 : ∀ θ, HasDerivAt H (∑ j ∈ Finset.range k,
      (g (θ + (a + (j + 1) * δ)) - g (θ + (a + (j + 1) * δ - τ * δ)))) θ := fun θ =>
    HasDerivAt.fun_sum fun j _ => ((hG _).comp_add_const θ _).fun_sub ((hG _).comp_add_const θ _)
  have w274198 : H δ - H 0 = φ k - φ 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_range_sub φ]
    exact Finset.sum_congr rfl fun j _ => by simp only [φ]; push_cast; ring_nf
  obtain ⟨θ, hθ, hS⟩ := exists_hasDerivAt_eq_slope H _ hδ
    (fun x _ => (w197245 x).continuousAt.continuousWithinAt) (fun x _ => w197245 x)
  obtain ⟨ζ, hζ, w664954⟩ := w963491 hG (a + (k + 1) * δ) h0
  obtain ⟨ξ, hξ, w901032⟩ := w963491 hG (a + δ) h0
  simp only [φ, Nat.cast_zero, zero_add, one_mul, w664954, w901032] at w274198
  refine ⟨θ, Ioo_subset_Icc_self hθ, ξ, ⟨by linarith [hξ.1], by linarith [hξ.2]⟩, ζ,
    ⟨by linarith [hζ.1], by linarith [hζ.2]⟩, ?_⟩
  convert hS using 1
  · exact Finset.sum_congr rfl fun j _ => by ring_nf
  · rw [w274198, sub_zero]
    field_simp

theorem w551166 {f : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a b τ ε : ℝ}
    (hab : a < b) (hτ : τ ∈ Icc (0:ℝ) 1) (hε : 0 < ε) :
    ∃ (a' δ : ℝ) (k : ℕ), 0 < δ ∧ δ ≤ ε ∧ a' ≤ a + ε ∧ b ≤ a' + k * δ ∧
      f a' + ∑ j ∈ Finset.range k, (g (a' + (j + 1) * δ) - g (a' + (j + 1) * δ - τ * δ)) ≤
        f a + τ * (g b - g a) + ε := by
  obtain ⟨w992903, w127671, hF⟩ := Metric.continuous_iff.1 hf a (ε / 3) (by positivity)
  obtain ⟨w957340, w538380, hA⟩ := Metric.continuous_iff.1 hg a (ε / 3) (by positivity)
  obtain ⟨w076241, w833284, hB⟩ := Metric.continuous_iff.1 hg b (ε / 3) (by positivity)
  obtain ⟨m, hm0, w225188, hmf, w960052, hmb⟩ : ∃ m > 0, m ≤ ε ∧ m ≤ w992903 ∧ m ≤ w957340 ∧ m ≤ w076241 :=
    ⟨min ε (min w992903 (min w957340 w076241)), by positivity, by simp, by simp, by simp, by simp⟩
  have hδ : 0 < m / 2 := by positivity
  set k := ⌈(b - a) / (m / 2)⌉₊
  have w578897 : b - a ≤ k * (m / 2) := (div_le_iff₀ hδ).1 (Nat.le_ceil _)
  have w053627 : (k:ℝ) < _ + 1 := Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ b - a) hδ.le)
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at w053627
  obtain ⟨θ, ⟨hθ, w425588⟩, ξ, ⟨hξ, w474137⟩, ζ, ⟨hζ, hζ'⟩, hsum⟩ := w729512
    (fun x => (hg.integral_hasStrictDerivAt 0 x).hasDerivAt) a hδ hτ k
  have w160708 := abs_lt.1 (hF (a + θ) (abs_lt.2 ⟨by linarith, by linarith⟩))
  have w986238 := abs_lt.1 (hA ξ (abs_lt.2 ⟨by linarith, by linarith⟩))
  have w779527 := abs_lt.1 (hB ζ (abs_lt.2 ⟨by linarith, by linarith⟩))
  refine ⟨a + θ, m / 2, k, hδ, by linarith, by linarith, by linarith, ?_⟩
  rw [hsum]
  obtain ⟨w551961, hτ1⟩ := hτ
  nlinarith [mul_nonneg w551961 (by linarith : 0 ≤ ε / 3 - (g ζ - g b)),
    mul_nonneg w551961 (by linarith : 0 ≤ ε / 3 - (g a - g ξ)), mul_nonneg (sub_nonneg.2 hτ1) hε.le]
end w566519

theorem w011291 {a δ t : ℝ} {k : ℕ} (hδ : 0 < δ) (h₁ : a ≤ t) (h₂ : t ≤ a + k * δ) :
    ∃ j ≤ k, |t - (a + j * δ)| ≤ δ := by
  have h1 := (le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg (by linarith : 0 ≤ t - a) hδ.le))
  have h2 := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one ((t - a) / δ))
  exact ⟨_, Nat.cast_le.1 (le_of_mul_le_mul_right (by linarith) hδ),
    abs_le.2 ⟨by linarith, by linarith⟩⟩

end w357961.w803861
