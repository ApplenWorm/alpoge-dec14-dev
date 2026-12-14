module
public import P.M35417

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.Field.w993584
open w357961 w357961.w080701 w903466 w904492

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem swap (s w : OnePoint K) (ε : ℝ≥0) {g o₁ o₂ β β' : ℝ} {z₀ n' y y' : M.F} {ζ ω : w250134 p M}
    (w339905 : w560912.w880964 z₀ n') (hk : w560912.w746031 z₀ n' y)
    (w169087 : ε * w225675 y ^ 2 - g ≤ w628217.v748064 s (z₀ ⊞₂ ε • y) ζ - w628217.v748064 s z₀ ζ)
    (hζ : w225675 ζ ^ 2 ≤ w225675 y ^ 2 + o₁) (hω : ω.w106031) (hβ : β ≤ w628217.v748064 s z₀ ω - ω.v201174)
    (w423081 : dist (ω.v892529 w) y' ≤ o₂) (hβ' : -β' ≤ w530770 y' n') :
    ε * w530770 ζ ω ≤ ε * w530770 y' y + β' - β + o₂ * (w225675 z₀ + ε * w225675 y) +
      w225675 ω * √(ε ^ 2 * o₁ + 2 * ε * g) := by
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : M.F, z₁ = z₀ ⊞₂ ε • y := ⟨_, rfl⟩
  rw [← hz₁] at w169087
  have hε : (0 : ℝ) ≤ ε := ε.2
  have hdist : dist z₀ z₁ = ε * w225675 y := by rw [hz₁, w809199, w889675]
  have w815496 := w628217.w457008 (ξ := ε • ζ) (η := ω) (s := s) (z := z₀) (z' := z₁)
  rw [w628217.w148742, w628217.w148742, w889675, w126598, hdist] at w815496
  have hsq : (ε * w225675 y) ^ 2 + (ε * w225675 ζ) ^ 2 - 2 * (ε * w628217.v748064 s z₁ ζ - ε * w628217.v748064 s z₀ ζ) ≤
      ε ^ 2 * o₁ + 2 * ε * g := by
    have h1 := mul_le_mul_of_nonneg_left hζ (sq_nonneg (ε : ℝ))
    have h2 := mul_le_mul_of_nonneg_left w169087 hε
    nlinarith
  have w432456 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq) (w603083 ω)
  have w925635 := w846721 p s w z₁ hω
  have ho₂ : 0 ≤ o₂ := dist_nonneg.trans w423081
  have hfy : w530770 (ω.v892529 w) z₁ - w530770 y' z₁ ≤ w225675 z₁ * o₂ := by
    have h := w000746 z₁ (ω.v892529 w) y'
    rw [w044525 z₁, w044525 z₁] at h
    exact h.trans (mul_le_mul_of_nonneg_left w423081 (w603083 _))
  have hnz : w225675 z₁ ≤ w225675 z₀ + ε * w225675 y := by
    have hs := w909958 z₀ (ε • y)
    have hcs := (abs_le.mp (w248048 z₀ (ε • y))).2
    rw [← hz₁] at hs
    rw [w889675] at hs hcs
    nlinarith [w603083 z₀, w603083 y, w603083 z₁, mul_nonneg hε (w603083 y)]
  have hfo : w225675 z₁ * o₂ ≤ o₂ * (w225675 z₀ + ε * w225675 y) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hnz ho₂
  have w759487 : z₁ ⊞₂ n' = ε • y := by
    rw [hz₁, w661912 z₀, w560912.w880964.w527326 w339905 (w560912.w880964.w426290 w339905 hk ε)]
  have w046396 := w828581 y' z₁ n'
  rw [w759487, w659468] at w046396
  have hc : √(ε ^ 2 * o₁ + 2 * ε * g) * w225675 ω = w225675 ω * √(ε ^ 2 * o₁ + 2 * ε * g) := mul_comm _ _
  linarith

end w883580.Field.w993584
