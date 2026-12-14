module

public import P.M79233
public import P.M53332

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w560912.w927665
variable {L : Type*} [w694147 L]

theorem w434915 : w143928 id :=
  ⟨monotone_id, 1, fun a => by simp⟩

theorem w081267 (A : ℝ≥0) : LipschitzWith 1 fun a : ℝ => max (-(A : ℝ)) (min A a) :=
  (LipschitzWith.id.const_min (A : ℝ)).const_max (-(A : ℝ))

theorem w571686 (A : ℝ≥0) : w143928 fun a => max (-A) (min A a) := by
  refine ⟨fun a b h => by gcongr, 1, fun a => ?_⟩
  have := (w081267 A).dist_le_mul a 0
  simp [A.coe_nonneg] at this
  linarith

theorem w429491 (A : ℝ≥0) (a : ℝ) :
    (a - max (-(A : ℝ)) (min A a)) ^ 2 = max (|a| - A) 0 ^ 2 := by
  have := A.coe_nonneg
  grind [abs_of_nonneg, abs_of_nonpos]

theorem w952491 {δ : ℝ} (hδ : 0 < δ) (θ a : ℝ) : a - (θ + δ * ⌊(a - θ) / δ⌋) ∈ Icc 0 δ := by
  have h1 := (le_div_iff₀ hδ).1 (Int.floor_le ((a - θ) / δ))
  have h2 := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one ((a - θ) / δ))
  constructor <;> linarith

theorem w734847 {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : w143928 fun a => θ + δ * ⌊(a - θ) / δ⌋ := by
  refine ⟨fun a b h => ?_, 1 + δ, fun a => ?_⟩
  · have := Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right h θ) hδ.le)
    gcongr
  · have h := w952491 hδ θ a
    rw [abs_le]
    constructor <;> nlinarith [h.1, h.2, le_abs_self a, neg_abs_le a, abs_nonneg a]

theorem w559687 (φ ψ : ℝ → ℝ) (hφ : w143928 φ) (hψ : w143928 ψ) (x : w560912 L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.v008408 := by
  have hm : Measurable fun p : ℝ × ℝ => (φ p.1, ψ p.2) :=
    (hφ.mono.measurable.comp measurable_fst).prodMk (hψ.mono.measurable.comp measurable_snd)
  have hd : Measurable fun a : ℝ => (a, a) := measurable_id.prodMk measurable_id
  rw [w375710, w658064, w494806, Measure.map_map hm hd,
    integral_map (hm.comp hd).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  rfl

theorem w850398 {φ : ℝ → ℝ} (h : w143928 φ) (x : w560912 L) :
    dist x (comp φ h x) ^ 2 = ∫ a, (a - φ a) ^ 2 ∂x.v008408 := by
  simpa [v637671] using w559687 id φ w434915 h x

theorem w996392 {φ : ℝ → ℝ} (h : w143928 φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : w560912 L → w560912 L) := by
  refine .of_dist_le_mul fun x y => le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hm : Measurable fun p : ℝ × ℝ => (φ p.1, φ p.2) :=
    (h.mono.measurable.comp measurable_fst).prodMk (h.mono.measurable.comp measurable_snd)
  rw [w375710, w658064, integral_map hm.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), mul_pow, w375710, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _)
    (((w317781 x y).sub (w039952 x y)).integrable_sq.const_mul _) (ae_of_all _ fun p => ?_)
  simpa [Real.dist_eq, mul_pow] using pow_le_pow_left₀ dist_nonneg (hK.dist_le_mul p.1 p.2) 2

theorem w743507 (A : ℝ≥0) : LipschitzWith 1 (v311397 A : w560912 L → w560912 L) := by
  rw [show (v311397 A : w560912 L → w560912 L) = comp _ (w571686 A) from funext (w789865 A _)]
  exact w996392 _ (w081267 A)

theorem w387374 (A : ℝ≥0) (x : w560912 L) :
    dist x (x.v311397 A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.v008408 := by
  rw [w789865 A (w571686 A) x, w850398]
  exact integral_congr_ae (ae_of_all _ fun a => w429491 A a)

theorem w037161 {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} {d δ : ℝ} (hδ : 0 ≤ δ) (hd : d ^ 2 = ∫ p, f p ^ 2 ∂μ) (hf : ∀ᵐ p ∂μ, |f p| ≤ δ) :
    d ≤ δ * √(μ.real univ) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [hd, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) (integrable_const _)
    (hf.mono fun p hp => ?_)
  simpa using pow_le_pow_left₀ (abs_nonneg _) hp 2

theorem w756577 {δ θ : ℝ} (hδ : 0 < δ) (x : w560912 L) :
    dist x (x.v189190 δ θ hδ) ≤ δ * √(v296260 L) := by
  rw [w137357 hδ (w734847 hδ θ), ← w501527 x]
  exact w037161 hδ.le (w850398 _ x) (ae_of_all _ fun a =>
    abs_le.2 ⟨by linarith [(w952491 hδ θ a).1], (w952491 hδ θ a).2⟩)

theorem w363269 {x y : w560912 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.v933416 δ)
    (h₂ : y ≤ x.v933416 δ) : dist x y ≤ δ * √(v296260 L) := by
  have h : ∀ᵐ p ∂w663959 x y, p.2 ≤ p.1 + δ :=
    ae_of_ae_map measurable_swap.aemeasurable (w240448 x y ▸ w867610 h₂)
  rw [← w650176 x y]
  exact w037161 hδ (w375710 x y) (((w867610 h₁).and h).mono fun p hp =>
    abs_le.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩)

theorem w805022 (x : w560912 L) : Tendsto (fun A : ℝ≥0 => v311397 A x) atTop (𝓝 x) := by
  have hsq : Tendsto (fun A : ℝ≥0 => ∫ a, max (|a| - A) 0 ^ 2 ∂x.v008408) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := x.v008408) (l := atTop)
      (F := fun (A : ℝ≥0) (a : ℝ) => max (|a| - A) 0 ^ 2) (f := fun _ => (0 : ℝ))
      (fun a : ℝ => a ^ 2) (.of_forall fun A => (by fun_prop : Continuous _).aestronglyMeasurable)
      (.of_forall fun A => ae_of_all _ fun a => ?_) (w292617 x).integrable_sq
      (ae_of_all _ fun a => ?_)
    · simpa only [integral_zero] using this
    · rw [Real.norm_of_nonneg (by positivity), ← sq_abs a]
      gcongr
      exact max_le (by linarith [A.coe_nonneg]) (abs_nonneg a)
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop |a|.toNNReal).mono fun A hA => ?_)
      simp [Real.toNNReal_le_iff_le_coe.1 hA]
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_comm x, ← w387374, Function.comp_def] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end w560912.w927665
end w357961
