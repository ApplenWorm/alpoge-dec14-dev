module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace w357961
namespace w496227

private theorem w407099 {μ : Measure ℝ} {g Φ : ℝ → ℝ} (anti : Antitone g) (pos : ∀ t, 0 ≤ g t)
    (tail : ∀ t, μ (Ioi t) = ENNReal.ofReal (g t)) (prim : ∀ a b, ∫ t in a..b, g t = Φ a - Φ b)
    (lim : Tendsto Φ atTop (𝓝 0)) (r : ℝ) :
    Integrable (fun a => max (a - r) 0) μ ∧ ∫ a, max (a - r) 0 ∂μ = Φ r := by
  have part : Tendsto (fun T => ∫ t in (0:ℝ)..T, g (r + t)) atTop (𝓝 (Φ r)) := by
    simp only [intervalIntegral.integral_comp_add_left, prim, add_zero]
    simpa using (lim.comp (tendsto_atTop_add_const_left atTop r tendsto_id)).const_sub (Φ r)
  have w267311 : Antitone fun t => g (r + t) := fun s t h => anti (by linarith)
  have int : IntegrableOn (fun t => g (r + t)) (Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto (Φ r) 0 (fun T => (w267311.intervalIntegrable (b := T)).1)
      tendsto_id (by simpa only [Real.norm_eq_abs, abs_of_nonneg (pos _)] using part)
  have val : ∫ t in Ioi 0, g (r + t) = Φ r :=
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 int tendsto_id) part
  have nonneg : 0 ≤ᵐ[μ] fun a => max (a - r) 0 := .of_forall fun a => le_max_right _ _
  have cont : Continuous fun a : ℝ => max (a - r) 0 := by fun_prop
  have w776518 : ∫⁻ a, ENNReal.ofReal (max (a - r) 0) ∂μ = ENNReal.ofReal (Φ r) := by
    rw [lintegral_eq_lintegral_meas_lt μ nonneg cont.aemeasurable, ← val,
      ofReal_integral_eq_lintegral_ofReal int (.of_forall fun t => pos _)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [← tail]
    congr 1
    ext a
    simp [lt_sub_iff_add_lt', (mem_Ioi.1 ht).not_gt]
  refine ⟨⟨cont.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal nonneg).2 (w776518 ▸ ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae nonneg cont.aestronglyMeasurable, w776518, ENNReal.toReal_ofReal]
  exact val ▸ integral_nonneg fun t => pos _

private theorem w963491 {φ : ℝ → ℝ} (w026007 : ConvexOn ℝ univ φ) : ∃ S : StieltjesFunction ℝ,
    (∀ a b, ∫ t in a..b, S t = φ b - φ a) ∧ ∀ t, φ t - φ (t - 1) ≤ S t ∧ S t ≤ φ (t + 2) - φ (t + 1) := by
  have all : ∀ x : ℝ, x ∈ interior (univ : Set ℝ) := by simp
  have mono : Monotone fun x => derivWithin φ (Ioi x) x := fun x y h =>
    w026007.monotoneOn_rightDeriv (all x) (all y) h
  refine ⟨mono.stieltjesFunction, fun a b => ?_, fun t => ⟨?_, ?_⟩⟩
  · rw [← intervalIntegral.integral_eq_sub_of_hasDeriv_right ((w026007.continuousOn isOpen_univ).mono (subset_univ _))
      (fun x _ => w026007.hasDerivWithinAt_rightDeriv_of_mem_interior (all x)) mono.intervalIntegrable]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [mono.countable_not_continuousAt.ae_notMem volume] with x hx _
    exact (not_not.1 hx).continuousWithinAt.rightLim_eq
  · have h₁ := w026007.slope_le_leftDeriv_of_mem_interior (mem_univ (t - 1)) (all t) (sub_one_lt t)
    rw [slope_def_field, sub_sub_cancel, div_one] at h₁
    exact h₁.trans ((w026007.leftDeriv_le_rightDeriv_of_mem_interior (all t)).trans (mono.le_rightLim le_rfl))
  · have h₁ := w026007.rightDeriv_le_slope_of_mem_interior (all (t + 1)) (mem_univ (t + 2)) (by linarith)
    rw [slope_def_field, show t + 2 - (t + 1) = 1 by ring, div_one] at h₁
    exact (mono.rightLim_le (lt_add_one t)).trans h₁

private theorem w559305 {φ S : ℝ → ℝ} (between : ∀ t, φ t - φ (t - 1) ≤ S t ∧ S t ≤ φ (t + 2) - φ (t + 1))
    {l : Filter ℝ} (move : ∀ s, Tendsto (· + s) l l) {n c : ℝ} (lim : Tendsto (fun r => φ r + r * n) l (𝓝 c)) :
    Tendsto S l (𝓝 (-n)) := by
  have step : ∀ s, Tendsto (fun t => φ (t + (s + 1)) - φ (t + s)) l (𝓝 (-n)) := fun s => by
    have := ((lim.comp (move (s + 1))).sub (lim.comp (move s))).sub_const n
    rw [sub_self, zero_sub] at this
    exact this.congr fun t => by simp only [Function.comp]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (step (-1)) (step 1) (fun t => ?_) (fun t => ?_)
  · simpa [sub_eq_add_neg] using (between t).1
  · simpa [one_add_one_eq_two] using (between t).2

private theorem v463997 {μ : Measure ℝ} [IsFiniteMeasure μ] (int : ∀ r, Integrable (fun a => max (a - r) 0) μ) {c : ℝ}
    (lim : Tendsto (fun r => ∫ a, max (a - r) 0 ∂μ + r * μ.real univ) atBot (𝓝 c)) :
    Integrable (fun a => a) μ ∧ ∫ a, a ∂μ = c := by
  have cut : ∀ r : ℝ, (fun a => max a r) = fun a => max (a - r) 0 + r := fun r => funext fun a => by
    rw [← max_add_add_right, sub_add_cancel, zero_add]
  have w318804 : ∀ r : ℝ, Integrable (fun a => max a r) μ := fun r => cut r ▸ (int r).add (integrable_const r)
  have down : Tendsto (fun k : ℕ => -(k:ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have lim' : Tendsto (fun k : ℕ => ∫ a, max a (-(k:ℝ)) ∂μ) atTop (𝓝 c) := by
    refine (lim.comp down).congr fun k => ?_
    rw [cut, integral_add (int _) (integrable_const _), integral_const, smul_eq_mul, mul_comm (μ.real univ)]
    rfl
  have point : ∀ a : ℝ, Tendsto (fun k : ℕ => max a (-(k:ℝ))) atTop (𝓝 a) := fun a =>
    tendsto_const_nhds.congr' ((down.eventually_le_atBot a).mono fun k hk => (max_eq_left hk).symm)
  have abs : ∀ (k : ℕ) (a : ℝ), ‖max a (-(k:ℝ))‖ = 2 * max a 0 - max a (-(k:ℝ)) := fun k a => by
    have hk : -(k:ℝ) ≤ 0 := neg_nonpos.2 k.cast_nonneg
    rcases le_total a 0 with h | h
    · rw [Real.norm_of_nonpos (max_le h hk), max_eq_right h]; ring
    · rw [max_eq_left (hk.trans h), max_eq_left h, Real.norm_of_nonneg h]; ring
  have w012600 : Integrable (fun a => a) μ := by
    refine integrable_of_tendsto (.of_forall point) (fun k => (w318804 _).1) ?_
    have : Tendsto (fun k : ℕ => ∫⁻ a, ‖max a (-(k:ℝ))‖ₑ ∂μ) atTop
        (𝓝 (ENNReal.ofReal (∫ a, 2 * max a 0 ∂μ - c))) := by
      refine (ENNReal.tendsto_ofReal (lim'.const_sub _)).congr fun k => ?_
      rw [← ofReal_integral_norm_eq_lintegral_enorm (w318804 _), ← integral_sub ((w318804 0).const_mul 2) (w318804 _)]
      simp only [abs]
    rw [this.liminf_eq]
    exact ENNReal.ofReal_ne_top
  refine ⟨w012600, tendsto_nhds_unique (tendsto_integral_of_dominated_convergence _ (fun k => (w318804 _).1) w012600.norm
    (fun k => .of_forall fun a => ?_) (.of_forall point)) lim'⟩
  have hk : -(k:ℝ) ≤ 0 := neg_nonpos.2 k.cast_nonneg
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  exact ⟨(neg_abs_le a).trans (le_max_left _ _), max_le (le_abs_self a) (hk.trans (abs_nonneg a))⟩

theorem w671793 {φ : ℝ → ℝ} (w026007 : ConvexOn ℝ univ φ) {n c : ℝ} (top : Tendsto φ atTop (𝓝 0))
    (bot : Tendsto (fun r => φ r + r * n) atBot (𝓝 c)) : ∃ μ : Measure ℝ, μ univ = ENNReal.ofReal n ∧
      Integrable (fun a => a) μ ∧ ∫ a, a ∂μ = c ∧ ∀ r, ∫ a, max (a - r) 0 ∂μ = φ r := by
  obtain ⟨S, prim, between⟩ := w963491 w026007
  have w363615 : Tendsto S atTop (𝓝 0) := by
    simpa using w559305 between (fun s => tendsto_atTop_add_const_right _ s tendsto_id) (n := 0)
      (by simpa using top)
  have w979023 : Tendsto S atBot (𝓝 (-n)) :=
    w559305 between (fun s => tendsto_atBot_add_const_right _ s tendsto_id) bot
  have hn : 0 ≤ n := neg_nonpos.1 ((S.mono.le_of_tendsto w979023 0).trans (S.mono.ge_of_tendsto w363615 0))
  have mass : S.measure univ = ENNReal.ofReal n := by rw [S.measure_univ w979023 w363615, zero_sub, neg_neg]
  have : IsFiniteMeasure S.measure := ⟨mass ▸ ENNReal.ofReal_lt_top⟩
  have key := w407099 (μ := S.measure) (g := fun t => -S t) (Φ := φ) S.mono.neg
    (fun t => neg_nonneg.2 (S.mono.ge_of_tendsto w363615 t)) (fun t => by rw [S.measure_Ioi w363615, zero_sub])
    (fun a b => by rw [intervalIntegral.integral_neg, prim, neg_sub]) top
  have first := v463997 (μ := S.measure) (c := c) (fun r => (key r).1)
    (by simpa only [(key _).2, Measure.real, mass, ENNReal.toReal_ofReal hn] using bot)
  exact ⟨S.measure, mass, first.1, first.2, fun r => (key r).2⟩

private theorem w314542 {y : ℝ} (hy : 0 ≤ y) : ∫ r in Ioi 0, max (y - r) 0 = y ^ 2 / 2 := by
  have e : (fun r => max (y - r) 0) = (Iic y).indicator fun r => y - r := funext fun r => by
    by_cases h : r ≤ y
    · rw [indicator_of_mem (mem_Iic.2 h), max_eq_left (sub_nonneg.2 h)]
    · rw [indicator_of_notMem (mem_Iic.not.2 h), max_eq_right (sub_nonpos.2 (not_le.1 h).le)]
  rw [e, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, ← intervalIntegral.integral_of_le hy,
    intervalIntegral.integral_sub (by simp) (by simp)]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}

theorem w350915 (int : Integrable X μ) (r : ℝ) : Integrable (fun ω => max (X ω - r) 0) μ :=
  (int.sub (integrable_const r)).pos_part

theorem w691042 (w766448 : Measurable X) (int : Integrable X μ)
    (conv : IntegrableOn (fun r => ∫ ω, max (X ω - r) 0 ∂μ + ∫ ω, max (-X ω - r) 0 ∂μ) (Ioi 0)) :
    Integrable (fun ω => X ω ^ 2) μ ∧
      ∫ ω, X ω ^ 2 ∂μ = 2 * ∫ r in Ioi 0, (∫ ω, max (X ω - r) 0 ∂μ + ∫ ω, max (-X ω - r) 0 ∂μ) := by
  have both : EqOn (fun r => ∫ ω, max (X ω - r) 0 ∂μ + ∫ ω, max (-X ω - r) 0 ∂μ)
      (fun r => ∫ ω, max (|X ω| - r) 0 ∂μ) (Ioi 0) := fun r hr => by
    have hr : 0 < r := hr
    refine (integral_add (w350915 int r) (w350915 int.neg r)).symm.trans
      (integral_congr_ae (.of_forall fun ω => ?_))
    rcases le_total (X ω) 0 with h | h
    · simp only [Pi.neg_apply, abs_of_nonpos h, max_eq_right (show X ω - r ≤ 0 by linarith), zero_add]
    · simp only [Pi.neg_apply, abs_of_nonneg h, max_eq_right (show -X ω - r ≤ 0 by linarith), add_zero]
  have prod : Integrable (fun q : Ω × ℝ => max (|X q.1| - q.2) 0) (μ.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff' (Measurable.aestronglyMeasurable (by fun_prop))).2
      ⟨.of_forall fun r => w350915 int.abs r, ?_⟩
    simp only [Real.norm_of_nonneg (le_max_right _ _)]
    exact conv.congr_fun both measurableSet_Ioi
  have w755921 := prod.integral_prod_left
  have swap := integral_integral_swap (f := fun ω r => max (|X ω| - r) 0) prod
  simp only [w314542 (abs_nonneg _), sq_abs] at w755921 swap
  refine ⟨by simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using w755921.const_mul 2, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi both, ← swap, integral_div]
  ring

theorem w053544 (int : Integrable X μ) (sq : Integrable (fun ω => X ω ^ 2) μ) :
    ∫ ω, |X ω| ∂μ ≤ √(μ.real univ) * √(∫ ω, X ω ^ 2 ∂μ) := by
  have w098123 : ∀ m : ℝ, 0 ≤ μ.real univ * (m * m) + -(2 * ∫ ω, |X ω| ∂μ) * m + ∫ ω, X ω ^ 2 ∂μ := fun m => by
    have h := integral_nonneg (μ := μ) fun ω => sq_nonneg (|X ω| - m)
    have e : (fun ω => (|X ω| - m) ^ 2) = fun ω => (m * m + -(2 * m) * |X ω|) + X ω ^ 2 := funext fun ω => by
      rw [← sq_abs (X ω)]; ring
    have lin : Integrable (fun ω => m * m + -(2 * m) * |X ω|) μ := (integrable_const _).add (int.abs.const_mul _)
    rw [e, integral_add lin sq,
      integral_add (integrable_const _) (int.abs.const_mul _), integral_const, integral_const_mul] at h
    simp only [smul_eq_mul] at h
    linarith
  have w739387 := discrim_le_zero w098123
  rw [← Real.sqrt_mul measureReal_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [discrim] at w739387
  linarith

end w496227
end w357961
