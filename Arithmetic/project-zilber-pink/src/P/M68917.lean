module
public import P.M12837
public import P.M82163
public import P.M29024

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w924157
open w357961 w357961.w080701 w357961.w560388 w883580.Cone

variable {p n : ℕ} {A C : ℕ → ℝ → ℝ≥0}

theorem w540897 {u τ t δ μ B P : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (w846707 : 0 ≤ t) (w742455 : t ≤ τ)
    (he : τ - t ≤ δ * μ) (w522544 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hμ : μ ≤ P) (hμ0 : 0 ≤ μ) (w195085 : τ ≤ B) :
    (t - u * t - τ) ^ 2 + (u * t) ^ 2 ≤ 2 * u ^ 2 * τ ^ 2 + δ * (2 * P * B + P ^ 2) := by
  have he0 : 0 ≤ τ - t := by linarith
  have hut : u * t ≤ u * τ := mul_le_mul_of_nonneg_left w742455 hu
  have w543506 : 0 ≤ u * t := mul_nonneg hu w846707
  have w551961 : 0 ≤ τ := by linarith
  have h1 : (t - u * t - τ) ^ 2 ≤ ((τ - t) + u * τ) ^ 2 := by
    have e : (t - u * t - τ) ^ 2 = ((τ - t) + u * t) ^ 2 := by ring
    rw [e]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : (u * t) ^ 2 ≤ (u * τ) ^ 2 := pow_le_pow_left₀ w543506 hut 2
  have hP0 : 0 ≤ P := by linarith
  have w971338 : τ - t ≤ δ * P := he.trans (mul_le_mul_of_nonneg_left hμ w522544)
  have h3 : (τ - t) ^ 2 ≤ δ * P ^ 2 := by
    have h : (τ - t) ^ 2 ≤ (δ * P) ^ 2 := pow_le_pow_left₀ he0 w971338 2
    have h' : δ * δ ≤ δ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg P)]
  have huB : u * τ ≤ B := by nlinarith
  have h4 : (τ - t) * (u * τ) ≤ (δ * P) * B := mul_le_mul w971338 huB (by positivity) (by positivity)
  nlinarith [h1, h2, h3, h4]

theorem w241409 {f : ℝ → ℝ} (hf : w154282.w989057 f) : w154282.w989057 (fun μ => f μ ^ 2) := by
  obtain ⟨hm, B, hB⟩ := hf
  refine ⟨hm.pow_const 2, B ^ 2, fun μ => ?_⟩
  calc |f μ ^ 2| = |f μ| ^ 2 := abs_pow _ _
    _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hB μ) 2

theorem w569302 (hA : w849085 n A) (hC : w849085 n C)
    (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {t : ℕ → ℝ → ℝ≥0} (htm : ∀ m, Measurable (t m))
    (w669565 : ∀ m μ, t m μ ≤ A m μ - C m μ) (w784240 : ∀ m μ, μ ∉ v383305 p → t m μ = 0) (w147913 : ∀ m, n ≤ m → t m = 0)
    {s : ℝ≥0} (hs : s ≤ 1) : w849085 n (fun m μ => C m μ + s * t m μ) := by
  obtain ⟨w906346, ⟨w748115, hBC⟩, w775492, w543904⟩ := hC
  obtain ⟨-, ⟨w418024, hBA⟩, -, -⟩ := hA
  refine ⟨fun m => (w906346 m).add (measurable_const.mul (htm m)), ⟨w748115 + w418024, fun m μ => ?_⟩, fun m μ => ?_,
    fun m hm => ?_⟩
  · exact add_le_add (hBC m μ)
      ((mul_le_of_le_one_left zero_le hs).trans ((w669565 m μ).trans (tsub_le_self.trans (hBA m μ))))
  · by_cases hμ : μ ∈ v383305 p
    · calc C (m + 1) μ + s * t (m + 1) μ ≤ C (m + 1) μ + t (m + 1) μ :=
            add_le_add le_rfl (mul_le_of_le_one_left zero_le hs)
        _ ≤ C (m + 1) μ + (A (m + 1) μ - C (m + 1) μ) := add_le_add le_rfl (w669565 _ _)
        _ = A (m + 1) μ := add_tsub_cancel_of_le (hAC (m + 1) μ hμ).1
        _ ≤ C m μ := (hAC m μ hμ).2
        _ ≤ C m μ + s * t m μ := le_self_add
    · simp only [w784240 _ _ hμ, mul_zero, add_zero]
      exact w775492 m μ
  · funext μ
    simp [w543904 m hm, w147913 m hm]

theorem w447364 {j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {b : ℝ≥0}
    (hb : ∀ μ, γ μ ≤ b) : w849085 n (w398937 j γ) := by
  refine ⟨fun i => ?_, ⟨b, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold w398937
    split_ifs
    · exact hγ
    · exact measurable_const
  · unfold w398937
    split_ifs
    · exact hb μ
    · simp
  · unfold w398937
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · simp
    · simp
  · unfold w398937
    simp [show ¬ i < j by omega]

theorem w945975 [Fact p.Prime] {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (i : ℕ) : w485894 p (w883580.v036057 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator w883580.Cone.w196528, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ v383305 p
  · simp [w883580.v036057, Set.indicator_of_mem hμ, hB i μ]
  · simp [w883580.v036057, Set.indicator_of_notMem hμ]

end w883580.w924157
