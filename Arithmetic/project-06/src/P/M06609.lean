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

theorem w434915 : w143928 id := ⟨monotone_id, 1, fun a => by simp⟩

theorem w571686 (A : ℝ≥0) : w143928 fun a => max (-A) (min A a) := by
  refine ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => ?_⟩
  have hA : (0 : ℝ) ≤ A := A.2
  have bound : |max (-(A : ℝ)) (min A a)| ≤ A :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  nlinarith [abs_nonneg a]

theorem w081267 (A : ℝ≥0) : LipschitzWith 1 fun a : ℝ => max (-(A : ℝ)) (min A a) :=
  (LipschitzWith.id.const_min _).const_max _

theorem w429491 (A : ℝ≥0) (a : ℝ) : (a - max (-(A : ℝ)) (min A a)) ^ 2 = max (|a| - A) 0 ^ 2 := by
  have hA : (0 : ℝ) ≤ A := A.2
  rcases le_total a (-A) with h₁ | h₁
  · rw [min_eq_right (by linarith), max_eq_left h₁, abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring
  rcases le_total a A with h₂ | h₂
  · rw [min_eq_right h₂, max_eq_right h₁, max_eq_right (sub_nonpos.2 (abs_le.2 ⟨h₁, h₂⟩)), sub_self]
  · rw [min_eq_left h₂, max_eq_right (by linarith), abs_of_nonneg (by linarith), max_eq_left (by linarith)]

theorem w952491 {δ : ℝ} (hδ : 0 < δ) (θ a : ℝ) : a - (θ + δ * ⌊(a - θ) / δ⌋) ∈ Icc 0 δ := by
  have h₁ := (le_div_iff₀' hδ).1 (Int.floor_le ((a - θ) / δ))
  have h₂ := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one ((a - θ) / δ))
  constructor <;> linarith

theorem w734847 {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : w143928 fun a => θ + δ * ⌊(a - θ) / δ⌋ := by
  refine ⟨fun a b h => ?_, 1 + δ, fun a => ?_⟩
  · have : ⌊(a - θ) / δ⌋ ≤ ⌊(b - θ) / δ⌋ := Int.floor_mono (by gcongr)
    gcongr
  · obtain ⟨h₁, h₂⟩ := w952491 hδ θ a
    have h₃ := mul_nonneg hδ.le (abs_nonneg a)
    exact abs_le.2 ⟨by linarith [neg_abs_le a], by linarith [le_abs_self a]⟩

theorem w559687 (φ ψ : ℝ → ℝ) (hφ : w143928 φ) (hψ : w143928 ψ) (x : w560912 L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.v008408 := by
  have m₁ := hφ.mono.measurable
  have m₂ := hψ.mono.measurable
  rw [w375710, w658064, w494806, Measure.map_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem w850398 {φ : ℝ → ℝ} (h : w143928 φ) (x : w560912 L) :
    dist x (comp φ h x) ^ 2 = ∫ a, (a - φ a) ^ 2 ∂x.v008408 := by
  simpa only [v637671, id_eq] using w559687 id φ w434915 h x

theorem w996392 {φ : ℝ → ℝ} (h : w143928 φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : w560912 L → w560912 L) := by
  have m := h.mono.measurable
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [mul_pow, w375710, w375710, w658064, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _)
    (((w317781 x y).sub (w039952 x y)).integrable_sq.const_mul _) (.of_forall fun p => ?_)
  have := pow_le_pow_left₀ dist_nonneg (hK.dist_le_mul p.1 p.2) 2
  rwa [mul_pow, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at this

theorem w743507 (A : ℝ≥0) : LipschitzWith 1 (v311397 A : w560912 L → w560912 L) := by
  rw [show (v311397 A : w560912 L → w560912 L) = comp _ (w571686 A) from funext (w789865 A _)]
  exact w996392 _ (w081267 A)

theorem w387374 (A : ℝ≥0) (x : w560912 L) : dist x (x.v311397 A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.v008408 := by
  rw [w789865 A (w571686 A), w850398]
  simp only [w429491]

theorem w037161 {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    {d δ : ℝ} (hδ : 0 ≤ δ) (hd : d ^ 2 = ∫ p, f p ^ 2 ∂μ) (hf : ∀ᵐ p ∂μ, |f p| ≤ δ) : d ≤ δ * √(μ.real univ) := by
  refine le_of_sq_le_sq (h := ?_) (by positivity)
  rw [hd, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _) (integrable_const _) ?_
  filter_upwards [hf] with p hp using sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2

theorem w756577 {δ θ : ℝ} (hδ : 0 < δ) (x : w560912 L) : dist x (x.v189190 δ θ hδ) ≤ δ * √(v296260 L) := by
  rw [w137357 hδ (w734847 hδ θ), ← w501527 x]
  refine w037161 hδ.le (w850398 _ x) (.of_forall fun a => ?_)
  obtain ⟨h₁, h₂⟩ := w952491 hδ θ a
  rwa [abs_of_nonneg h₁]

theorem w363269 {x y : w560912 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.v933416 δ) (h₂ : y ≤ x.v933416 δ) :
    dist x y ≤ δ * √(v296260 L) := by
  have up := w867610 h₁
  have down := w867610 h₂
  rw [w240448 x y] at down
  rw [← w650176 x y]
  refine w037161 hδ (w375710 x y) ?_
  filter_upwards [up, ae_of_ae_map measurable_swap.aemeasurable down] with p hp hq
  rw [Prod.fst_swap, Prod.snd_swap] at hq
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem w805022 (x : w560912 L) : Tendsto (fun A : ℝ≥0 => v311397 A x) atTop (𝓝 x) := by
  have lim : Tendsto (fun A : ℝ≥0 => ∫ a, (max (|a| - A) 0) ^ 2 ∂x.v008408) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.v008408)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun a => a ^ 2) (.of_forall fun A => by fun_prop)
      (.of_forall fun A => .of_forall fun a => ?_) (w292617 x).integrable_sq (.of_forall fun a => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ A.2) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖a‖₊] with A hA
      rw [max_eq_right (sub_nonpos.2 (show |a| ≤ A from hA)), zero_pow two_ne_zero]
  simp only [← w387374, integral_zero] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero, dist_comm] using lim.sqrt

end w560912.w927665
end w357961
