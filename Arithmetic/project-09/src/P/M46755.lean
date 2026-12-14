import Mathlib

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Real

namespace w439130.w772194.w257140

def w670971 (g : ℂ → ℝ) (k : ℝ) (z : ℂ) : ℝ :=
  ⨆ ζ : sphere (0 : ℂ) 1, (g ζ - k * ‖z - ζ‖)

variable {g : ℂ → ℝ} {M k : ℝ}

private theorem w267221 (hM : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ M) (hk : 0 ≤ k) (z : ℂ) :
    BddAbove (range fun ζ : sphere (0 : ℂ) 1 => g ζ - k * ‖z - ζ‖) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨ζ, rfl⟩
  have h1 := hM ζ ζ.2
  have h2 := mul_nonneg hk (norm_nonneg (z - ζ))
  simp only
  linarith

private theorem w839377 (hM : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ M) (hk : 0 ≤ k) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) : g ζ ≤ w670971 g k ζ := by
  refine le_ciSup_of_le (w267221 hM hk ζ) ⟨ζ, hζ⟩ ?_
  simp

private theorem w428911 (hM : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ M) (hk : 0 ≤ k) (z : ℂ) :
    w670971 g k z ≤ M := by
  have : Nonempty (sphere (0 : ℂ) 1) := ⟨⟨1, by simp⟩⟩
  refine ciSup_le fun ζ => ?_
  have h1 := hM ζ ζ.2
  have h2 := mul_nonneg hk (norm_nonneg (z - ζ))
  linarith

private theorem w184543 (hM : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ M) (hk : 0 ≤ k) :
    Continuous (w670971 g k) := by
  have : Nonempty (sphere (0 : ℂ) 1) := ⟨⟨1, by simp⟩⟩
  refine (LipschitzWith.of_le_add_mul' k fun z z' => ?_).continuous
  refine ciSup_le fun ζ => ?_
  have h1 : g ζ - k * ‖z' - ζ‖ ≤ w670971 g k z' := le_ciSup (w267221 hM hk z') ζ
  have h2 : ‖z' - ζ‖ ≤ ‖z - ζ‖ + dist z z' := by
    rw [dist_eq_norm, add_comm]
    calc ‖z' - ζ‖ = ‖(z' - z) + (z - ζ)‖ := by ring_nf
      _ ≤ ‖z' - z‖ + ‖z - ζ‖ := norm_add_le _ _
      _ = ‖z - z'‖ + ‖z - ζ‖ := by rw [norm_sub_rev]
  nlinarith [mul_le_mul_of_nonneg_left h2 hk]

private theorem w365897 (hg : UpperSemicontinuousOn g (sphere 0 1))
    (hM : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ M) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    Tendsto (fun n : ℕ => w670971 g n ζ) atTop (𝓝 (g ζ)) := by
  have : Nonempty (sphere (0 : ℂ) 1) := ⟨⟨1, by simp⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hu := hg ζ hζ (g ζ + ε / 2) (by linarith)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hu
  obtain ⟨N, hN⟩ := exists_nat_ge ((M - g ζ) / r)
  refine ⟨N, fun n hn => ?_⟩
  have w800715 := w839377 hM (Nat.cast_nonneg n) hζ
  have w974735 : w670971 g n ζ ≤ g ζ + ε / 2 := by
    refine ciSup_le fun x => ?_
    have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    by_cases hx : dist (x : ℂ) ζ < r
    · have h1 : g x < g ζ + ε / 2 := hball ⟨mem_ball.2 hx, x.2⟩
      have h2 := mul_nonneg w143865 (norm_nonneg (ζ - x))
      linarith
    · push Not at hx
      have h1 : (M - g ζ) / r ≤ n := le_trans hN (by exact_mod_cast hn)
      have h2 : M - g ζ ≤ n * r := by rwa [div_le_iff₀ hr] at h1
      have h3 : ‖ζ - (x : ℂ)‖ = dist (x : ℂ) ζ := by rw [dist_eq_norm, norm_sub_rev]
      have h4 := hM x x.2
      have h5 := mul_le_mul_of_nonneg_left hx w143865
      rw [← h3] at h5
      linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem w711592 {g : ℂ → ℝ} (hg : UpperSemicontinuousOn g (sphere 0 1))
    (hb : ∃ b, ∀ ζ ∈ sphere (0 : ℂ) 1, b ≤ g ζ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℂ → ℝ, Continuous h ∧ (∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ h ζ) ∧
      Real.circleAverage h 0 1 ≤ Real.circleAverage g 0 1 + δ := by
  obtain ⟨b, hb⟩ := hb
  have w713276 : (sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨x₀, -, hmax⟩ := hg.exists_isMaxOn w713276 (isCompact_sphere 0 1)
  have hM : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ g x₀ := fun ζ hζ => hmax hζ
  have hmem : ∀ θ : ℝ, circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 :=
    fun θ => circleMap_mem_sphere 0 zero_le_one θ
  have hconv : Tendsto (fun n : ℕ => ∫ θ in (0 : ℝ)..2 * π, w670971 g n (circleMap 0 1 θ))
      atTop (𝓝 (∫ θ in (0 : ℝ)..2 * π, g (circleMap 0 1 θ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => max |b| |g x₀|) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun n =>
        ((w184543 hM (Nat.cast_nonneg n)).comp
          (continuous_circleMap 0 1)).aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun θ _ => ?_
      have h1 := w839377 hM (Nat.cast_nonneg n) (hmem θ)
      have h2 := w428911 hM (Nat.cast_nonneg n) (circleMap 0 1 θ)
      have h3 := hb _ (hmem θ)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le b, le_max_left |b| |g x₀|],
        by linarith [le_abs_self (g x₀), le_max_right |b| |g x₀|]⟩
    · exact Eventually.of_forall fun θ _ => w365897 hg hM (hmem θ)
  have w130404 : Tendsto (fun n : ℕ => Real.circleAverage (w670971 g n) 0 1) atTop
      (𝓝 (Real.circleAverage g 0 1)) := by
    simp only [Real.circleAverage_def]
    exact hconv.const_smul _
  obtain ⟨n, hn⟩ := (w130404.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))).exists
  exact ⟨w670971 g n, w184543 hM (Nat.cast_nonneg n),
    fun ζ hζ => w839377 hM (Nat.cast_nonneg n) hζ, hn.le⟩

end w439130.w772194.w257140
