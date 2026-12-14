module

public import P.M09698
public import P.M63548
public import P.M98279

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem w391926 : ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (w536022 κ m → ℤ)) (w223642 : ℝ),
      (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) →
      (κ : ℝ) * (m + 1) * (1 + Real.log w223642) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], w518834 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * w223642 * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.w514595 sc (Q i) (Cone.w398937 n' (𝒥.indicator 1))) (v : v617641),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (w345773 (𝓔 := 𝓔) (N := N) b) (w117314 (κ := κ) J v) (v211162 m v (w877402 𝓔 N)) (w648824.v670591 sc 5) := by
  exact w355086.w630898

theorem w275414 : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      Le (w137588 (𝓔 := 𝓔) (N₁ := N₁)) (w204465 (w := w) 𝓔 N ϖ R) (w889322.w780036 (5 * m : ℝ≥0))
        (w648824.v670591 sc 6) := by
  exact w065548.w488895

end w920300.Filter
