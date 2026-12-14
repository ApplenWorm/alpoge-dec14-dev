module

public import P.M89238

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace w357961.w083745

theorem w636473 (d : ℝ) : Continuous (w480239 d) := by
  have int : ∀ ϑ, Integrable (fun z : ℝ => max (d * z - ϑ) 0) (gaussianReal 0 1) := fun ϑ =>
    ((((memLp_id_gaussianReal 1).integrable le_rfl).const_mul d).sub (integrable_const ϑ)).pos_part
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun s t => ?_).continuous
  rw [dist_eq_norm, w480239, w480239, ← integral_sub (int s) (int t)]
  refine (norm_integral_le_of_norm_le_const (C := dist s t) (.of_forall fun z => ?_)).trans (by simp)
  refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm, Real.dist_eq]

theorem w402488 {c : ℝ} (hc : 0 ≤ c) (d ϑ : ℝ) : w480239 (c * d) (c * ϑ) = c * w480239 d ϑ := by
  simp only [w480239, ← integral_const_mul, mul_max_of_nonneg _ _ hc, mul_zero, mul_sub, mul_assoc]

theorem w810497 (d b : ℝ) :
    Tendsto (fun ε => w228818 d (b - ε)) (𝓝[>] 0) (𝓝 (w228818 d b)) := by
  have inter : ⋂ ε > (0 : ℝ), {z | b - ε ≤ d * z} = {z | b ≤ d * z} := by
    ext z
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => le_of_forall_pos_le_add fun ε hε => by linarith [h ε hε], fun h ε hε => by linarith⟩
  have lim := tendsto_measure_biInter_gt (μ := gaussianReal 0 1) (s := fun ε : ℝ => {z | b - ε ≤ d * z}) (a := 0)
    (fun ε _ => (measurableSet_le (by fun_prop) (by fun_prop)).nullMeasurableSet)
    (fun ε ε' _ h z (hz : _ ≤ _) => (sub_le_sub_left h b).trans hz) ⟨1, one_pos, measure_ne_top _ _⟩
  rw [inter] at lim
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim

theorem w028362 {g h : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) (hh : IntegrableOn h (Ioi 0))
    (le : ∀ t, g t ≤ h t) (int : ∫ t in Ioi 0, h t ≤ ∫ t in Ioi 0, g t) (anti : Antitone g) (cont : Continuous h)
    {ϑ : ℝ} (w370961 : 0 ≤ ϑ) : g ϑ = h ϑ := by
  have ae : g =ᵐ[volume.restrict (Ioi 0)] h :=
    (integral_eq_iff_of_ae_le hg hh (.of_forall le)).1 (le_antisymm (integral_mono hg hh le) int)
  have dense : Dense {t | t ∈ Ioi (0 : ℝ) → g t = h t} :=
    Measure.dense_of_ae ((ae_restrict_iff' measurableSet_Ioi).1 ae)
  refine le_antisymm (le ϑ) (not_lt.1 fun lt => ?_)
  obtain ⟨u, hu, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (mem_nhdsWithin_of_mem_nhds (cont.continuousAt.eventually (lt_mem_nhds lt)))
  obtain ⟨t, ht, e⟩ := dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hu)
  exact (lt_of_lt_of_eq (sub e) (ht (w370961.trans_lt e.1)).symm).not_ge (anti e.1.le)

theorem w803171 {E G : ℝ → ℝ} (hE : Continuous E) (hG : IntegrableOn G (Ioi 0)) (pos : ∀ t, 0 ≤ G t)
    {n ξ : ℝ} (hn : 0 < n) (hξ : 0 ≤ ξ) (h : ∀ t, n * E t - 2 ≤ G (n * t)) :
    n ^ 2 * (∫ t in (0 : ℝ)..ξ, E t) - 2 * n * ξ ≤ ∫ t in Ioi 0, G t := by
  have w303335 : 0 ≤ n * ξ := by positivity
  have int : IntervalIntegrable G volume 0 (n * ξ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le w303335).2 (hG.mono_set Ioc_subset_Ioi_self)
  have w318804 : IntervalIntegrable (fun t => G (n * t)) volume 0 ξ := by
    simpa [hn.ne'] using int.comp_mul_left (c := n)
  calc n ^ 2 * (∫ t in (0 : ℝ)..ξ, E t) - 2 * n * ξ = n * ∫ t in (0 : ℝ)..ξ, (n * E t - 2) := by
        rw [intervalIntegral.integral_sub ((hE.intervalIntegrable _ _).const_mul n) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring
    _ ≤ n * ∫ t in (0 : ℝ)..ξ, G (n * t) := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hξ
        (Continuous.intervalIntegrable (by fun_prop) _ _) w318804 fun t _ => h t) hn.le
    _ = ∫ t in Ioc 0 (n * ξ), G t := by
        rw [← intervalIntegral.integral_of_le w303335, intervalIntegral.mul_integral_comp_mul_left, mul_zero]
    _ ≤ ∫ t in Ioi 0, G t := setIntegral_mono_set hG (.of_forall pos) Ioc_subset_Ioi_self.eventuallyLE

theorem w137442 {E : ℝ → ℝ} (hE : IntegrableOn E (Ioi 0)) {A : ℝ}
    (h : ∀ n : ℕ, 0 < n → ∀ ξ, 0 ≤ ξ → (n : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, E t) - 2 * n * ξ ≤ (n : ℝ) ^ 2 * A) :
    ∫ t in Ioi 0, E t ≤ A := by
  refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hE tendsto_id) ?_
  filter_upwards [eventually_ge_atTop 0] with ξ hξ
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (2 * ξ)).const_add A
  rw [add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine le_of_mul_le_mul_left ?_ (pow_pos pos 2)
  have e : (n : ℝ) ^ 2 * (A + 2 * ξ / n) = (n : ℝ) ^ 2 * A + 2 * n * ξ := by field_simp
  rw [e]
  exact sub_le_iff_le_add.1 (h n hn ξ hξ)

theorem w677707 {a b C : ℝ} (h : ∀ ξ, 0 < ξ → ξ * a - C ≤ ξ * b) : a ≤ b := by
  have lim := (tendsto_const_nhds (x := C).div_atTop tendsto_id).const_add b
  rw [add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_gt_atTop 0] with ξ hξ
  rw [id, ← sub_le_iff_le_add', le_div_iff₀' hξ]
  linarith [h ξ hξ]

theorem w407606 {f g e : ℝ → ℝ} {m : ℝ} (hf : Antitone f) (hg : Antitone g)
    (w518858 : ∀ δ, Integrable fun t => (if t ≤ δ then m else f t) - e t)
    (w642268 : ∀ δ, Integrable fun t => (if t ≤ δ then m else g t) - e t)
    (h : ∀ δ, ∫ t, ((if t ≤ δ then m else f t) - e t) = ∫ t, ((if t ≤ δ then m else g t) - e t)) {a b : ℝ}
    (hab : a ≤ b) : ∫ t in a..b, f t = ∫ t in a..b, g t := by
  have diff : ∀ δ t, ((if t ≤ δ then m else f t) - e t) - ((if t ≤ δ then m else g t) - e t) =
      (Ioi δ).indicator (fun t => f t - g t) t := fun δ t => by
    rcases le_or_gt t δ with ht | ht
    · simp [ht]
    · simp [ht, ht.not_ge]
  have int : IntegrableOn (fun t => f t - g t) (Ioi a) :=
    (integrable_indicator_iff measurableSet_Ioi).1 (((w518858 a).sub (w642268 a)).congr (.of_forall (diff a)))
  have zero : ∀ δ, ∫ t in Ioi δ, (f t - g t) = 0 := fun δ => by
    rw [← integral_indicator measurableSet_Ioi, ← sub_eq_zero.2 (h δ), ← integral_sub (w518858 δ) (w642268 δ)]
    simp only [diff]
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub hf.intervalIntegrable hg.intervalIntegrable,
    ← intervalIntegral.integral_Ioi_sub_Ioi int hab, zero, zero, sub_self]

theorem w873848 {f g u : ℝ → ℝ} (hf : Antitone f) (hg : Antitone g)
    (h : ∀ {a b}, a ≤ b → ∫ t in a..b, f t = ∫ t in a..b, g t) (hu : Tendsto u (𝓝[>] 0) (𝓝 0))
    (left : ∀ ε, 0 < ε → g (-ε) - g 0 ≤ u ε) : f 0 ≤ g 0 := by
  have lim := hu.const_add (g 0)
  rw [add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have le : -ε ≤ 0 := neg_nonpos.2 hε.le
  have low := intervalIntegral.integral_mono_on (μ := volume) le intervalIntegrable_const hf.intervalIntegrable
    fun t ht => hf ht.2
  have high := intervalIntegral.integral_mono_on (μ := volume) le hg.intervalIntegrable intervalIntegrable_const
    fun t ht => hg ht.1
  rw [intervalIntegral.integral_const, sub_neg_eq_add, zero_add, smul_eq_mul] at low high
  have := le_of_mul_le_mul_left (low.trans ((h le).le.trans high)) hε
  linarith [left ε hε]

end w357961.w083745
