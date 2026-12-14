module
public import P.M89238

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace w357961.w083745

theorem w636473 (d : ℝ) : Continuous (w480239 d) := by
  have hi : ∀ ϑ, Integrable (fun z => max (d * z - ϑ) 0) (gaussianReal 0 1) := fun ϑ =>
    ((((memLp_id_gaussianReal 1).integrable le_rfl).const_mul d).sub (integrable_const ϑ)).pos_part
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  have b : ∀ z, ‖max (d * z - x) 0 - max (d * z - y) 0‖ ≤ |x - y| := fun z => by
    simpa [abs_sub_comm] using abs_max_sub_max_le_abs (d * z - x) (d * z - y) 0
  rw [Real.dist_eq, Real.dist_eq, w480239, w480239, ← integral_sub (hi x) (hi y)]
  simpa using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (ae_of_all _ b)

theorem w402488 {c : ℝ} (hc : 0 ≤ c) (d ϑ : ℝ) : w480239 (c * d) (c * ϑ) = c * w480239 d ϑ := by
  simp only [w480239, ← integral_const_mul, mul_max_of_nonneg _ _ hc, mul_zero, mul_sub, mul_assoc]

theorem w810497 (d b : ℝ) :
    Tendsto (fun ε => w228818 d (b - ε)) (𝓝[>] 0) (𝓝 (w228818 d b)) := by
  have lim := tendsto_measure_biInter_gt (μ := gaussianReal 0 1) (s := fun ε => {z : ℝ | b - ε ≤ d * z})
    (a := 0) (fun r _ => (measurableSet_le measurable_const (by fun_prop)).nullMeasurableSet)
    (fun i j _ hij z hz => by simp only [mem_ofPred_eq] at *; linarith) ⟨1, one_pos, measure_ne_top _ _⟩
  have inter : ⋂ r > (0 : ℝ), {z : ℝ | b - r ≤ d * z} = {z | b ≤ d * z} := by
    ext z; simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => le_of_forall_pos_le_add fun ε hε => by linarith [h ε hε], fun h ε hε => by linarith⟩
  rw [inter] at lim
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim

theorem w028362 {g h : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) (hh : IntegrableOn h (Ioi 0))
    (le : ∀ t, g t ≤ h t) (int : ∫ t in Ioi 0, h t ≤ ∫ t in Ioi 0, g t) (anti : Antitone g) (cont : Continuous h)
    {ϑ : ℝ} (w370961 : 0 ≤ ϑ) : g ϑ = h ϑ := by
  have nn : ∀ t, 0 ≤ h t - g t := fun t => sub_nonneg.2 (le t)
  have zero : ∫ t in Ioi 0, (h t - g t) = 0 := le_antisymm (by rw [integral_sub hh hg]; linarith)
    (setIntegral_nonneg measurableSet_Ioi fun t _ => nn t)
  have ae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ nn) (hh.sub hg)).1 zero
  refine le_antisymm (le ϑ) (not_lt.1 fun lt => ?_)
  obtain ⟨η, hη, hb⟩ := Metric.continuous_iff.1 cont ϑ (h ϑ - g ϑ) (by linarith)
  have := ae_restrict_neBot.2 (show volume (Ioo ϑ (ϑ + η)) ≠ 0 by simp [hη])
  have w654989 : ∀ᵐ t ∂volume.restrict (Ioo ϑ (ϑ + η)), (h - g) t = 0 ∧ t ∈ Ioo ϑ (ϑ + η) :=
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi w370961)) ae).and
      (ae_restrict_mem measurableSet_Ioo)
  obtain ⟨t, ht, mem⟩ := w654989.exists
  have w305471 := hb t (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [mem.1, mem.2])
  rw [Real.dist_eq, abs_lt] at w305471
  have := anti mem.1.le
  simp only [Pi.sub_apply] at ht
  linarith [w305471.1]

theorem w803171 {E G : ℝ → ℝ} (hE : Continuous E) (hG : IntegrableOn G (Ioi 0)) (pos : ∀ t, 0 ≤ G t)
    {n ξ : ℝ} (hn : 0 < n) (hξ : 0 ≤ ξ) (h : ∀ t, n * E t - 2 ≤ G (n * t)) :
    n ^ 2 * (∫ t in (0 : ℝ)..ξ, E t) - 2 * n * ξ ≤ ∫ t in Ioi 0, G t := by
  have w498175 : IntervalIntegrable G volume 0 (n * ξ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).2 (hG.mono_set Ioc_subset_Ioi_self)
  have w875819 : IntervalIntegrable (fun t => G (n * t)) volume 0 ξ := by
    simpa [hn.ne'] using w498175.comp_mul_left (c := n)
  calc n ^ 2 * (∫ t in (0 : ℝ)..ξ, E t) - 2 * n * ξ = n * ∫ t in (0 : ℝ)..ξ, (n * E t - 2) := by
        rw [intervalIntegral.integral_sub ((hE.intervalIntegrable _ _).const_mul n) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ n * ∫ t in (0 : ℝ)..ξ, G (n * t) := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hξ
        (((hE.intervalIntegrable _ _).const_mul n).sub intervalIntegrable_const) w875819 fun t _ => h t) hn.le
    _ = ∫ t in (0 : ℝ)..n * ξ, G t := by
        rw [intervalIntegral.integral_comp_mul_left _ hn.ne', mul_zero, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hn.ne', one_mul]
    _ ≤ ∫ t in Ioi 0, G t := by
        rw [intervalIntegral.integral_of_le (by positivity)]
        exact setIntegral_mono_set hG (ae_of_all _ pos) Ioc_subset_Ioi_self.eventuallyLE

theorem w137442 {E : ℝ → ℝ} (hE : IntegrableOn E (Ioi 0)) {A : ℝ}
    (h : ∀ n : ℕ, 0 < n → ∀ ξ, 0 ≤ ξ → (n : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, E t) - 2 * n * ξ ≤ (n : ℝ) ^ 2 * A) :
    ∫ t in Ioi 0, E t ≤ A := by
  have step : ∀ ξ, 0 ≤ ξ → ∫ t in (0 : ℝ)..ξ, E t ≤ A := fun ξ hξ => by
    refine ge_of_tendsto (by simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (2 * ξ)))
      (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := h n hn ξ hξ
    rw [← sub_le_iff_le_add', le_div_iff₀ hn']
    nlinarith
  exact le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hE tendsto_id) (eventually_atTop.2 ⟨0, step⟩)

theorem w677707 {a b C : ℝ} (h : ∀ ξ, 0 < ξ → ξ * a - C ≤ ξ * b) : a ≤ b := by
  by_contra! lt
  have := h ((|C| + 1) / (a - b)) (by have := abs_nonneg C; have := sub_pos.2 lt; positivity)
  have key : (|C| + 1) / (a - b) * (a - b) = |C| + 1 := div_mul_cancel₀ _ (sub_ne_zero.2 lt.ne')
  rw [mul_sub] at key
  linarith [le_abs_self C]

theorem w407606 {f g e : ℝ → ℝ} {m : ℝ} (hf : Antitone f) (hg : Antitone g)
    (w518858 : ∀ δ, Integrable fun t => (if t ≤ δ then m else f t) - e t)
    (w642268 : ∀ δ, Integrable fun t => (if t ≤ δ then m else g t) - e t)
    (h : ∀ δ, ∫ t, ((if t ≤ δ then m else f t) - e t) = ∫ t, ((if t ≤ δ then m else g t) - e t)) {a b : ℝ}
    (hab : a ≤ b) : ∫ t in a..b, f t = ∫ t in a..b, g t := by
  have key : ∀ φ : ℝ → ℝ, Antitone φ → (∀ δ, Integrable fun t => (if t ≤ δ then m else φ t) - e t) →
      (∫ t, ((if t ≤ a then m else φ t) - e t)) - ∫ t, ((if t ≤ b then m else φ t) - e t) =
        (∫ t in a..b, φ t) - (b - a) * m := by
    intro φ hφ hi
    rw [← integral_sub (hi a) (hi b), ← smul_eq_mul, ← intervalIntegral.integral_const,
      ← intervalIntegral.integral_sub hφ.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
    congr 1
    ext t
    by_cases ha : t ≤ a
    · simp [ha, ha.trans hab, indicator, not_lt.2 ha]
    by_cases hb : t ≤ b
    · simp [ha, hb, indicator, not_le.1 ha]
    · simp [ha, hb, indicator]
  linarith [key f hf w518858, key g hg w642268, h a, h b]

theorem w873848 {f g u : ℝ → ℝ} (hf : Antitone f) (hg : Antitone g)
    (h : ∀ {a b}, a ≤ b → ∫ t in a..b, f t = ∫ t in a..b, g t) (hu : Tendsto u (𝓝[>] 0) (𝓝 0))
    (left : ∀ ε, 0 < ε → g (-ε) - g 0 ≤ u ε) : f 0 ≤ g 0 := by
  have key : ∀ ε, 0 < ε → f 0 ≤ g 0 + u ε := fun ε hε => by
    have h1 : ∫ _ in -ε..0, f 0 ≤ ∫ t in -ε..0, f t := intervalIntegral.integral_mono_on (by linarith)
      intervalIntegrable_const hf.intervalIntegrable fun t ht => hf ht.2
    have h2 : ∫ t in -ε..0, g t ≤ ∫ _ in -ε..0, g (-ε) := intervalIntegral.integral_mono_on (by linarith)
      hg.intervalIntegrable intervalIntegrable_const fun t ht => hg ht.1
    rw [h (show -ε ≤ 0 by linarith)] at h1
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, zero_add] at h1 h2
    linarith [le_of_mul_le_mul_left (h1.trans h2) hε, left ε hε]
  exact ge_of_tendsto (by simpa using tendsto_const_nhds.add hu)
    (eventually_nhdsWithin_of_forall fun ε (hε : ε ∈ Ioi 0) => key ε hε)

end w357961.w083745
